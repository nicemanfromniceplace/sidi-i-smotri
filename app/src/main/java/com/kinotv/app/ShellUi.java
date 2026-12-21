package com.kinotv.app;

import android.content.Context;
import android.graphics.Bitmap;
import android.graphics.BlurMaskFilter;
import android.graphics.Canvas;
import android.graphics.ColorFilter;
import android.graphics.ColorMatrix;
import android.graphics.LinearGradient;
import android.graphics.Matrix;
import android.graphics.Paint;
import android.graphics.Path;
import android.graphics.PixelFormat;
import android.graphics.RadialGradient;
import android.graphics.Rect;
import android.graphics.RectF;
import android.graphics.Region;
import android.graphics.Shader;
import android.graphics.Typeface;
import android.graphics.drawable.Drawable;
import android.os.Build;
import android.util.LruCache;
import android.widget.ImageView;
import android.widget.TextView;

import java.io.File;
import java.io.FileOutputStream;
import java.io.InputStream;
import java.io.OutputStream;
import java.util.HashMap;
import java.util.Map;

/**
 * Drawing primitives of the «яркий стриминг» shell (home, tab strip, settings, player chrome):
 * glow backdrop, glass/gradient surfaces with CSS-like rings and blurred shadows, fonts.
 */
final class ShellUi {
    static final String INTER = "fonts/inter_variable.ttf";
    static final String MEDEO = "fonts/medeo_sans.ttf";

    private static final Map<String, Typeface> TYPEFACES = new HashMap<>();
    private static final Map<String, File> FONT_FILES = new HashMap<>();
    private static final LruCache<String, Bitmap> GLOWS = new LruCache<String, Bitmap>(6 * 1024 * 1024) {
        @Override
        protected int sizeOf(String key, Bitmap value) {
            return value == null ? 0 : value.getByteCount();
        }
    };

    private ShellUi() {
    }

    static int alpha(int color, float alpha) {
        int a = Math.round(Math.max(0f, Math.min(1f, alpha)) * 255f);
        return (a << 24) | (color & 0x00FFFFFF);
    }

    /**
     * Variable Inter / Medeo Sans instance. {@code cssPx} drives the optical-size axis the way
     * Firefox did when the mockups were rendered (opsz = font-size in CSS px, 14…32).
     */
    static Typeface font(Context context, String asset, int weight, float cssPx) {
        int opsz = Math.round(Math.max(14f, Math.min(32f, cssPx)) / 2f) * 2;
        String key = asset + '|' + weight + '|' + opsz;
        Typeface cached = TYPEFACES.get(key);
        if (cached != null) return cached;
        Typeface typeface = null;
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
            try {
                File file = fontFile(context, asset);
                Typeface.Builder builder = file != null
                        ? new Typeface.Builder(file)
                        : new Typeface.Builder(context.getAssets(), asset);
                builder.setFontVariationSettings("'wght' " + weight + ", 'opsz' " + opsz);
                builder.setWeight(weight);
                typeface = builder.build();
            } catch (Throwable ignored) {
                typeface = null;
            }
        }
        if (typeface == null) {
            typeface = Typeface.create(Typeface.SANS_SERIF, weight >= 600 ? Typeface.BOLD : Typeface.NORMAL);
        }
        TYPEFACES.put(key, typeface);
        return typeface;
    }

    /** Assets are stored compressed; a file copy lets every weight mmap one font instead of inflating it again. */
    private static File fontFile(Context context, String asset) {
        File cached = FONT_FILES.get(asset);
        if (cached != null) return cached;
        try {
            File dir = new File(context.getNoBackupFilesDir(), "shell-fonts");
            if (!dir.isDirectory() && !dir.mkdirs()) return null;
            File out = new File(dir, asset.substring(asset.lastIndexOf('/') + 1));
            long expected;
            try (InputStream probe = context.getAssets().open(asset)) {
                expected = probe.available();
            }
            if (!out.isFile() || out.length() != expected) {
                File tmp = new File(dir, out.getName() + ".tmp");
                try (InputStream in = context.getAssets().open(asset);
                     OutputStream os = new FileOutputStream(tmp)) {
                    byte[] buffer = new byte[64 * 1024];
                    int read;
                    while ((read = in.read(buffer)) > 0) os.write(buffer, 0, read);
                }
                if (!tmp.renameTo(out)) return null;
            }
            FONT_FILES.put(asset, out);
            return out;
        } catch (Throwable ignored) {
            return null;
        }
    }

    /** Paints the glyphs of a single-line TextView with a horizontal CSS-angle gradient. */
    static void gradientText(TextView view, int[] colors) {
        view.addOnLayoutChangeListener((v, l, t, r, b, ol, ot, or, ob) -> {
            float width = view.getPaint().measureText(String.valueOf(view.getText()));
            if (width <= 0f) return;
            float x0 = view.getCompoundPaddingLeft();
            view.getPaint().setShader(new LinearGradient(x0, 0f, x0 + width, 0f, colors, null,
                    Shader.TileMode.CLAMP));
            view.invalidate();
        });
    }

    static ColorMatrix cssFilter(float saturate, float contrast, float hueDegrees) {
        ColorMatrix out = new ColorMatrix();
        out.setSaturation(saturate);
        float t = (1f - contrast) * 0.5f * 255f;
        out.postConcat(new ColorMatrix(new float[]{
                contrast, 0, 0, 0, t,
                0, contrast, 0, 0, t,
                0, 0, contrast, 0, t,
                0, 0, 0, 1, 0}));
        double a = Math.toRadians(hueDegrees);
        float c = (float) Math.cos(a);
        float s = (float) Math.sin(a);
        out.postConcat(new ColorMatrix(new float[]{
                0.213f + c * 0.787f - s * 0.213f, 0.715f - c * 0.715f - s * 0.715f, 0.072f - c * 0.072f + s * 0.928f, 0, 0,
                0.213f - c * 0.213f + s * 0.143f, 0.715f + c * 0.285f + s * 0.140f, 0.072f - c * 0.072f - s * 0.283f, 0, 0,
                0.213f - c * 0.213f - s * 0.787f, 0.715f - c * 0.715f + s * 0.715f, 0.072f + c * 0.928f + s * 0.072f, 0, 0,
                0, 0, 0, 1, 0}));
        return out;
    }

    private static Shader cssLinear(RectF r, float angleDeg, int[] colors, float[] stops) {
        double a = Math.toRadians(angleDeg);
        float dx = (float) Math.sin(a);
        float dy = (float) -Math.cos(a);
        float len = Math.abs(r.width() * dx) + Math.abs(r.height() * dy);
        float cx = r.centerX();
        float cy = r.centerY();
        return new LinearGradient(cx - dx * len / 2f, cy - dy * len / 2f,
                cx + dx * len / 2f, cy + dy * len / 2f, colors, stops, Shader.TileMode.CLAMP);
    }

    private static Path roundRect(RectF r, float radius) {
        Path path = new Path();
        path.addRoundRect(r, radius, radius, Path.Direction.CW);
        return path;
    }

    /**
     * Page background: base colour plus CSS {@code radial-gradient(ellipse rx ry at x% y%, c, transparent 70%)}
     * light spots. Geometry is given for the 1920×1080 mockup stage and scaled to the bounds.
     */
    static final class Backdrop extends Drawable {
        private final int base;
        private final float[] spots;
        private final int[] colors;
        private final Paint basePaint = new Paint();
        private final Paint glowPaint = new Paint(Paint.DITHER_FLAG);
        private Shader[] shaders;

        /** {@code spots}: groups of (x fraction, y fraction, rx px, ry px); one colour per group. */
        Backdrop(int base, float[] spots, int[] colors) {
            this.base = base;
            this.spots = spots;
            this.colors = colors;
            basePaint.setColor(base);
        }

        @Override
        protected void onBoundsChange(Rect bounds) {
            super.onBoundsChange(bounds);
            shaders = null;
        }

        @Override
        public void draw(Canvas canvas) {
            Rect b = getBounds();
            canvas.drawRect(b, basePaint);
            if (b.isEmpty()) return;
            if (shaders == null) {
                float sx = b.width() / 1920f;
                float sy = b.height() / 1080f;
                shaders = new Shader[colors.length];
                for (int i = 0; i < colors.length; i++) {
                    int c = colors[i];
                    RadialGradient g = new RadialGradient(0f, 0f, 1f,
                            new int[]{c, c & 0x00FFFFFF}, new float[]{0f, 0.7f}, Shader.TileMode.CLAMP);
                    Matrix m = new Matrix();
                    m.setScale(spots[i * 4 + 2] * sx, spots[i * 4 + 3] * sy);
                    m.postTranslate(b.left + spots[i * 4] * b.width(), b.top + spots[i * 4 + 1] * b.height());
                    g.setLocalMatrix(m);
                    shaders[i] = g;
                }
            }
            for (Shader shader : shaders) {
                glowPaint.setShader(shader);
                canvas.drawRect(b, glowPaint);
            }
        }

        @Override
        public void setAlpha(int alpha) {
        }

        @Override
        public void setColorFilter(ColorFilter colorFilter) {
        }

        @Override
        public int getOpacity() {
            return (base >>> 24) == 0xFF ? PixelFormat.OPAQUE : PixelFormat.TRANSLUCENT;
        }
    }

    /**
     * Rounded box painted like a CSS element: background colour or linear-gradient, 1px border,
     * spread-only box-shadow rings and one blurred box-shadow. Rings and the blurred shadow are drawn
     * outside the bounds, so the parents of such views must not clip children.
     */
    static final class Surface extends Drawable {
        private float radius = -1f;
        private int fill;
        private int[] gradient;
        private float[] stops;
        private float angle = 180f;
        private int strokeColor;
        private float strokeWidth;
        private float[] ringFrom = new float[0];
        private float[] ringTo = new float[0];
        private int[] ringColors = new int[0];
        private int glowColor;
        private float glowBlur;
        private float glowDy;

        private final Paint fillPaint = new Paint(Paint.ANTI_ALIAS_FLAG | Paint.DITHER_FLAG);
        private final Paint strokePaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final Paint ringPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final Paint bitmapPaint = new Paint(Paint.FILTER_BITMAP_FLAG | Paint.DITHER_FLAG);
        private final RectF rect = new RectF();
        private Shader shader;
        private int alpha = 255;

        /** Negative radius makes a pill (half of the short side). */
        Surface radius(float px) {
            radius = px;
            return this;
        }

        Surface fill(int color) {
            fill = color;
            gradient = null;
            return this;
        }

        Surface gradient(float cssAngle, int... colors) {
            angle = cssAngle;
            gradient = colors;
            stops = null;
            shader = null;
            return this;
        }

        Surface gradient(float cssAngle, int[] colors, float[] positions) {
            angle = cssAngle;
            gradient = colors;
            stops = positions;
            shader = null;
            return this;
        }

        Surface stroke(int color, float widthPx) {
            strokeColor = color;
            strokeWidth = widthPx;
            return this;
        }

        /** CSS {@code 0 0 0 <to>px color} drawn above a {@code <from>px} gap. */
        Surface ring(float fromPx, float toPx, int color) {
            int n = ringColors.length;
            ringFrom = java.util.Arrays.copyOf(ringFrom, n + 1);
            ringTo = java.util.Arrays.copyOf(ringTo, n + 1);
            ringColors = java.util.Arrays.copyOf(ringColors, n + 1);
            ringFrom[n] = fromPx;
            ringTo[n] = toPx;
            ringColors[n] = color;
            return this;
        }

        /** CSS {@code 0 <dy>px <blur>px color}. */
        Surface glow(int color, float blurPx, float dyPx) {
            glowColor = color;
            glowBlur = blurPx;
            glowDy = dyPx;
            return this;
        }

        @Override
        protected void onBoundsChange(Rect bounds) {
            super.onBoundsChange(bounds);
            shader = null;
        }

        private float radiusFor(RectF r) {
            return radius < 0f ? Math.min(r.width(), r.height()) / 2f : radius;
        }

        @Override
        public void draw(Canvas canvas) {
            rect.set(getBounds());
            if (rect.isEmpty()) return;
            float rad = radiusFor(rect);
            if (glowColor != 0 && glowBlur > 0f) drawGlow(canvas, rad);
            for (int i = 0; i < ringColors.length; i++) {
                if (ringColors[i] == 0) continue;
                RectF outer = new RectF(rect);
                outer.inset(-ringTo[i], -ringTo[i]);
                RectF inner = new RectF(rect);
                inner.inset(-ringFrom[i], -ringFrom[i]);
                Path ring = new Path();
                ring.setFillType(Path.FillType.EVEN_ODD);
                ring.addRoundRect(outer, rad + ringTo[i], rad + ringTo[i], Path.Direction.CW);
                ring.addRoundRect(inner, rad + ringFrom[i], rad + ringFrom[i], Path.Direction.CW);
                ringPaint.setColor(ringColors[i]);
                ringPaint.setAlpha(Math.round(alphaOf(ringColors[i]) * alpha / 255f));
                canvas.drawPath(ring, ringPaint);
            }
            if (gradient != null) {
                if (shader == null) shader = cssLinear(rect, angle, gradient, stops);
                fillPaint.setShader(shader);
                fillPaint.setAlpha(alpha);
                canvas.drawRoundRect(rect, rad, rad, fillPaint);
            } else if (fill != 0) {
                fillPaint.setShader(null);
                fillPaint.setColor(fill);
                fillPaint.setAlpha(Math.round(alphaOf(fill) * alpha / 255f));
                canvas.drawRoundRect(rect, rad, rad, fillPaint);
            }
            if (strokeColor != 0 && strokeWidth > 0f) {
                strokePaint.setStyle(Paint.Style.STROKE);
                strokePaint.setStrokeWidth(strokeWidth);
                strokePaint.setColor(strokeColor);
                strokePaint.setAlpha(Math.round(alphaOf(strokeColor) * alpha / 255f));
                RectF s = new RectF(rect);
                s.inset(strokeWidth / 2f, strokeWidth / 2f);
                float sr = Math.max(0f, rad - strokeWidth / 2f);
                canvas.drawRoundRect(s, sr, sr, strokePaint);
            }
        }

        private void drawGlow(Canvas canvas, float rad) {
            float sigma = glowBlur / 2f;
            float margin = sigma * 3f;
            float scale = sigma >= 12f ? 0.25f : 0.5f;
            int w = Math.round(rect.width());
            int h = Math.round(rect.height());
            String key = w + "x" + h + ':' + Math.round(rad) + ':' + Math.round(glowBlur) + ':' + glowColor;
            Bitmap bitmap = GLOWS.get(key);
            if (bitmap == null || bitmap.isRecycled()) {
                int bw = Math.max(1, (int) Math.ceil((w + 2f * margin) * scale));
                int bh = Math.max(1, (int) Math.ceil((h + 2f * margin) * scale));
                try {
                    bitmap = Bitmap.createBitmap(bw, bh, Bitmap.Config.ARGB_8888);
                } catch (Throwable oom) {
                    return;
                }
                Canvas c = new Canvas(bitmap);
                Paint p = new Paint(Paint.ANTI_ALIAS_FLAG);
                p.setColor(glowColor);
                float s = sigma * scale;
                if (s > 0.6f) {
                    // Skia: sigma = 0.57735 * radius + 0.5
                    p.setMaskFilter(new BlurMaskFilter((s - 0.5f) / 0.57735f, BlurMaskFilter.Blur.NORMAL));
                }
                c.drawRoundRect(new RectF(margin * scale, margin * scale,
                        (margin + w) * scale, (margin + h) * scale), rad * scale, rad * scale, p);
                GLOWS.put(key, bitmap);
            }
            int save = canvas.save();
            Path inner = roundRect(rect, rad);
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
                canvas.clipOutPath(inner);
            } else {
                canvas.clipPath(inner, Region.Op.DIFFERENCE);
            }
            bitmapPaint.setAlpha(alpha);
            canvas.drawBitmap(bitmap, null, new RectF(rect.left - margin, rect.top - margin + glowDy,
                    rect.right + margin, rect.bottom + margin + glowDy), bitmapPaint);
            canvas.restoreToCount(save);
        }

        @Override
        public void getOutline(android.graphics.Outline outline) {
            Rect b = getBounds();
            float rad = radius < 0f ? Math.min(b.width(), b.height()) / 2f : radius;
            outline.setRoundRect(b, rad);
            outline.setAlpha(0f);
        }

        @Override
        public void setAlpha(int value) {
            alpha = value;
            invalidateSelf();
        }

        @Override
        public void setColorFilter(ColorFilter colorFilter) {
            fillPaint.setColorFilter(colorFilter);
        }

        @Override
        public int getOpacity() {
            return PixelFormat.TRANSLUCENT;
        }

        private static int alphaOf(int color) {
            return color >>> 24;
        }
    }

    /** CENTER_CROP with a movable focal point; posters keep faces instead of the middle strip. */
    static final class FocalImageView extends ImageView {
        private float focusX = 0.5f;
        private float focusY = 0.5f;

        FocalImageView(Context context) {
            super(context);
            setScaleType(ScaleType.MATRIX);
        }

        void setFocus(float x, float y) {
            focusX = x;
            focusY = y;
            updateMatrix();
        }

        @Override
        protected boolean setFrame(int l, int t, int r, int b) {
            boolean changed = super.setFrame(l, t, r, b);
            updateMatrix();
            return changed;
        }

        @Override
        public void setImageDrawable(Drawable drawable) {
            super.setImageDrawable(drawable);
            updateMatrix();
        }

        private void updateMatrix() {
            Drawable d = getDrawable();
            int vw = getWidth();
            int vh = getHeight();
            if (d == null || vw <= 0 || vh <= 0) return;
            int dw = d.getIntrinsicWidth();
            int dh = d.getIntrinsicHeight();
            if (dw <= 0 || dh <= 0) return;
            float scale = Math.max(vw / (float) dw, vh / (float) dh);
            Matrix m = new Matrix();
            m.setScale(scale, scale);
            m.postTranslate((vw - dw * scale) * focusX, (vh - dh * scale) * focusY);
            setImageMatrix(m);
        }
    }
}
