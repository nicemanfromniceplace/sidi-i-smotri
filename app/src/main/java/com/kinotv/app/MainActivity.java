package com.kinotv.app;

import android.app.Activity;
import android.app.AlertDialog;
import android.content.ClipData;
import android.content.ClipboardManager;
import android.content.Context;
import android.content.Intent;
import android.content.SharedPreferences;
import android.content.pm.ActivityInfo;
import android.content.pm.ApplicationInfo;
import android.content.pm.PackageInfo;
import android.content.pm.PackageManager;
import android.content.res.Configuration;
import android.graphics.Bitmap;
import android.graphics.BitmapFactory;
import android.graphics.Color;
import android.graphics.ColorMatrixColorFilter;
import android.graphics.Paint;
import android.graphics.PorterDuff;
import android.graphics.Typeface;
import android.graphics.drawable.ColorDrawable;
import android.graphics.drawable.Drawable;
import android.graphics.drawable.GradientDrawable;
import android.net.Uri;
import android.os.Build;
import android.os.Bundle;
import android.os.Handler;
import android.os.Looper;
import android.os.SystemClock;
import android.text.Editable;
import android.text.SpannableStringBuilder;
import android.text.Spanned;
import android.text.TextPaint;
import android.text.TextUtils;
import android.text.TextWatcher;
import android.text.style.ForegroundColorSpan;
import android.util.Base64;
import android.util.Log;
import android.util.LruCache;
import android.util.TypedValue;
import android.view.Gravity;
import android.view.KeyEvent;
import android.view.MotionEvent;
import android.view.PointerIcon;
import android.view.View;
import android.view.ViewGroup;
import android.view.ViewTreeObserver;
import android.view.Window;
import android.view.WindowInsets;
import android.view.WindowManager;
import android.view.inputmethod.EditorInfo;
import android.view.inputmethod.InputMethodManager;
import android.webkit.CookieManager;
import android.webkit.ConsoleMessage;
import android.webkit.JavascriptInterface;
import android.webkit.RenderProcessGoneDetail;
import android.webkit.ServiceWorkerClient;
import android.webkit.ServiceWorkerController;
import android.webkit.ValueCallback;
import android.webkit.WebChromeClient;
import android.webkit.WebResourceRequest;
import android.webkit.WebResourceResponse;
import android.webkit.WebSettings;
import android.webkit.WebView;
import android.webkit.WebViewClient;
import android.widget.Button;
import android.widget.EditText;
import android.widget.FrameLayout;
import android.widget.GridLayout;
import android.widget.HorizontalScrollView;
import android.widget.ImageView;
import android.widget.ImageButton;
import android.widget.LinearLayout;
import android.widget.ProgressBar;
import android.widget.ScrollView;
import android.widget.Spinner;
import android.widget.ArrayAdapter;
import android.widget.AdapterView;
import android.widget.TextView;
import android.widget.Toast;

import androidx.core.content.FileProvider;
import androidx.webkit.WebViewCompat;
import androidx.webkit.WebViewFeature;

import org.json.JSONArray;
import org.json.JSONObject;
import org.json.JSONTokener;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.InputStream;
import java.net.HttpURLConnection;
import java.net.URL;
import java.net.URLEncoder;
import java.nio.charset.StandardCharsets;
import java.text.SimpleDateFormat;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Date;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.zip.DeflaterOutputStream;
import java.util.zip.GZIPInputStream;

import com.google.zxing.BarcodeFormat;
import com.google.zxing.EncodeHintType;
import com.google.zxing.WriterException;
import com.google.zxing.common.BitMatrix;
import com.google.zxing.qrcode.QRCodeWriter;
import com.google.zxing.qrcode.decoder.ErrorCorrectionLevel;
import com.google.zxing.integration.android.IntentIntegrator;
import com.google.zxing.integration.android.IntentResult;

public class MainActivity extends Activity {
    private static final int MAX_TABS = 6;
    private static final String UI_PREFS = "sidi_ui_settings";
    private static final String KEY_THEME_MODE = "theme_mode";
    private static final String KEY_TEXT_SCALE = "text_scale";
    private static final String KEY_BUTTON_SCALE = "button_scale";
    private static final String KEY_LIST_DENSITY = "list_density";
    private static final String KEY_REDUCE_MOTION = "reduce_motion";
    private static final String KEY_ACCENT_STRENGTH = "accent_strength";
    private static final String KEY_HOME_FAVORITES = "home_show_favorites";
    private static final String KEY_HOME_HISTORY = "home_show_history";
    private static final String KEY_REMEMBER_VOICE = "remember_voice";
    private static final String SETTINGS_QR_PREFIX = "SIDISET1:";
    private static final String DESKTOP_WINDOWS_UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/153.0.0.0 Safari/537.36";
    private int BG;
    private int PANEL;
    private int PANEL_2;
    private int BORDER;
    private int TEXT;
    private int MUTED;
    private int ACCENT;
    private int ACCENT_DARK;
    private int HEADER_BG;
    private int FOCUS_BG;
    private boolean lightTheme;

    private final Handler handler = new Handler(Looper.getMainLooper());
    private final ExecutorService imagePool = Executors.newFixedThreadPool(3);
    private final ExecutorService ioPool = Executors.newSingleThreadExecutor();
    private final List<BrowserTab> tabs = new ArrayList<>();
    private final Map<Long, String> posterFingerprintOwners = new ConcurrentHashMap<>();
    private final Map<String, byte[]> legacyScriptCache = new ConcurrentHashMap<>();
    private final LruCache<String, Bitmap> imageCache = new LruCache<String, Bitmap>(12 * 1024 * 1024) {
        @Override
        protected int sizeOf(String key, Bitmap value) {
            return value == null ? 0 : value.getByteCount();
        }
    };

    private MovieStore store;
    private AdBlocker adBlocker;
    private PlayerUrlRules playerUrlRules;
    private AdRemovalStore adRemovalStore;
    private boolean adRemovalMode;
    private boolean adPickerPromptOpen;
    /** Next manual ad pick is saved as permanent (неотключаемый). */
    private boolean pendingPermanentAdRule;
    private String pendingSettingsQrImport;
    private LinearLayout continueSectionBlock;
    private float uiTextScale = 1f;
    private float uiButtonScale = 1f;
    private String listDensity = "normal";
    private boolean reduceMotion;
    private int accentStrength = 1;
    /** Always-on: keep sweeping popups/banners even when «Убрать рекламу» is off. */
    private final Runnable alwaysOnAdPollRunnable = new Runnable() {
        @Override public void run() {
            BrowserTab tab = activeTab;
            if (tab != null && tab.webView != null) {
                autoHideKnownAdPopups(tab.webView, "always-poll");
            }
            handler.postDelayed(this, activeTab != null && activeTab.playerReady ? 8000L : 2500L);
        }
    };
    /** True once the ad poll is driving itself. ensureAlwaysOnAdPoll must not reschedule it at 650 ms. */
    private boolean alwaysOnAdPollArmed;
    /** Retired DOM sweep. Built once so source checks keep the markers; never sent to the WebView. */
    private static String retiredDomSweepMarkers;
    /** While «Убрать рекламу» is on: refresh yellow frame + localized hit-catchers over ad iframes. */
    private final Runnable adPickerPollRunnable = new Runnable() {
        @Override public void run() {
            if (!adRemovalMode) return;
            BrowserTab tab = activeTab;
            if (tab != null && tab.webView != null) {
                autoHideKnownAdPopups(tab.webView, "poll");
                activateAdPickerRuntime(tab.webView, "poll");
            }
            handler.postDelayed(this, 700L);
        }
    };
    private final Map<String, Integer> adPickerDecisions = new ConcurrentHashMap<>();
    private boolean compact;
    private int gridColumns;

    private static final String HOME_SECTION_SEARCH = "search";
    private static final String HOME_SECTION_RECENTS = "recents";
    private static final String HOME_SECTION_FAVORITES = "favorites";

    private FrameLayout shellRoot;
    private LinearLayout appRoot;
    private View appHeader;
    private View appSectionNav;
    private View appTabStrip;
    private HorizontalScrollView tabScrollView;
    private View tabOverflowLeft;
    private View tabOverflowRight;
    private LinearLayout tabButtons;
    private LinearLayout homeSectionButtons;
    private FrameLayout content;
    private ScrollView searchScroll;
    private LinearLayout continueList;
    private LinearLayout recentList;
    private LinearLayout favoritesList;
    private LinearLayout resultsList;
    private LinearLayout searchSectionBlock;
    private LinearLayout recentsSectionBlock;
    private LinearLayout favoritesSectionBlock;
    private TextView homeHeroTitle;
    private TextView homeHeroSubtitle;
    private EditText queryInput;
    private TextView statusText;
    private TextView adblockStatus;
    private ProgressBar searchProgress;
    private WebView searchWebView;
    private BrowserTab activeTab;
    private String homeSection = HOME_SECTION_SEARCH;
    private View settingsOverlay;
    private DiagnosticsManager.Result activeDiagnosticsResult;
    private DataTransferManager.Result activeTransferResult;
    private View updateNotificationDot;
    private boolean updateAvailable;

    // 13.32 «яркий стриминг»: дом, вкладки и настройки свёрстаны в пикселях макета 1920×1080.
    private static final String STATE_SETTINGS_OPEN = "sidi_settings_open";
    private static final String STATE_SETTINGS_CATEGORY = "sidi_settings_category";
    private static final String STATE_SETTINGS_FOCUS = "sidi_settings_focus";
    private static final int[] SH_BRAND = {0xFF7A5CFF, 0xFFFF2E83};
    private static final String TELEGRAM_URL = "https://t.me/sidiismotri_app";
    private static final String TELEGRAM_LOG_URL = "https://t.me/sidiismotri_chat";
    private static final String[] SETTINGS_TITLES = {"Оформление", "Плеер", "Экспорт QR", "Система", "История"};
    private static final int[] SETTINGS_ICONS = {R.drawable.ic_v2_palette, R.drawable.ic_v2_tv,
            R.drawable.ic_v2_qr, R.drawable.ic_v2_cpu, R.drawable.ic_v2_history};
    private static final int[] SETTINGS_ICON_BG = {0, 0x4D7A5CFF, 0x3828C8FF, 0x38FFA03C, 0x333CDC8C};
    private static final int[] SETTINGS_ICON_INK = {0xFFFFFFFF, 0xFFB8A8FF, 0xFF7FE3FF, 0xFFFFC27F, 0xFF7FF0B4};
    private static final int[][] ACCENT_SWATCHES = {
            {0xFFB08AA8, 0xFFB79A8C}, {0xFFE0508F, 0xFFE88A5A}, {0xFFFF0A78, 0xFFFF6A1A}};
    private float shellScale = 1f;
    private int screenWidthPx;
    private int screenHeightPx;
    private int phoneBuiltOrientation = Configuration.ORIENTATION_UNDEFINED;
    private boolean phoneUiRebuildPending;
    private boolean shellDay;
    private int SH_BG;
    private int SH_INK;
    private int SH_INK_SOFT;
    private int SH_MUTE;
    private int SH_GLASS;
    private int SH_GLASS_HI;
    private int SH_EDGE;
    private int SH_RING;
    private int SH_ON;
    private int SH_ON_INK;
    private int SH_ON_SUB;
    private int SH_ON_CHIP;
    private int SH_TRACK;
    private int[] SH_HOT = {0xFFFF2E83, 0xFFFF7A3D};
    private View heroFocusTarget;
    private View heroFavoriteButton;
    private TextView recentsAllLabel;
    private TextView favoritesCountLabel;
    private HorizontalScrollView scheduleStrip;
    private LinearLayout scheduleList;
    private int scheduleGeneration;
    private boolean scheduleInFlight;
    private boolean scheduleLoaded;
    private long scheduleRetryAt;
    private String scheduleQueryKey = "";
    private List<MyShowsSchedule.Line> scheduleLines = new ArrayList<>();
    private LinearLayout searchHistoryBlock;
    private boolean searchHistoryClosed;
    private boolean searchHistoryApplying;
    private String searchHistorySignature = "";
    private int settingsCategory;
    private boolean settingsRecreatePending;
    private LinearLayout settingsGrid;
    private int[] settingsNavIds = new int[0];
    private View settingsEntry;
    private final List<Runnable> settingsNavRestyle = new ArrayList<>();
    private View recentsAllButton;
    private View recentsOverlay;

    // Панели раздела «Система»: открываются под карточкой, которая их вызвала.
    private static final int SYSTEM_PANEL_NONE = 0;
    private static final int SYSTEM_PANEL_DIAGNOSTICS = 1;
    private static final int SYSTEM_PANEL_TIMER = 2;
    // Готовый отчёт — это activeDiagnosticsResult (его может создать и отчёт из плеера).
    private static final int DIAGNOSTICS_IDLE = 0;
    private static final int DIAGNOSTICS_COLLECTING = 1;
    private static final int DIAGNOSTICS_FAILED = 2;
    private int settingsSystemPanel = SYSTEM_PANEL_NONE;
    private int diagnosticsState = DIAGNOSTICS_IDLE;
    private int diagnosticsGeneration;
    private String diagnosticsError = "";
    private int sleepTimerSetMinutes;
    private String sleepTimerDraft = "";
    private String addressDraftFrom = "";
    private String addressDraftTo = "";
    private String addressRuleError = "";
    private String updateFeedDraft = "";
    private String updateFeedError = "";
    private String sleepTimerError = "";
    private TextView settingsTimerStatus;
    private TextView settingsTimerCardSub;

    private interface ShellToggle {
        void set(boolean on);
    }

    // 12.4: fullscreen — только штатный Chromium CustomView. Старые iframe/JS/focus
    // хаки больше не участвуют в рабочем player-path.
    private boolean embeddedFullScreen;
    private PlayerHost playerHost;

    // Нормализация аппаратной Play/Pause: Button Mapper/прошивка приставки могут
    // присылать auto-repeat и второй синтетический цикл одной физической кнопки.
    private static final long MEDIA_SYNTHETIC_DUPLICATE_WINDOW_MS = 1200L;
    private static final long MEDIA_HARDWARE_BOUNCE_WINDOW_MS = 250L;
    private static final boolean VERBOSE_INPUT_LOGS = false;
    private long lastAcceptedMediaDownAt = -10_000L;
    private int lastAcceptedMediaSource = 0;
    private long acceptedMediaDownTime = -1L;
    private long suppressedMediaDownTime = -1L;
    private long sleepTimerEndsAt;
    private boolean sleepTimerWarningShown;
    private boolean foreground;
    private boolean windowFocused;
    private boolean foregroundWorkStarted;
    private int searchGeneration;
    private String activeSearchQuery = "";
    private String searchBaselineUrl = "";
    /** Ignore focus bounces that would reopen the search history right after submit. */
    private long searchClosedUntil;

    // 11.7.12-diag: observability only. These listeners never consume input.
    private ViewTreeObserver.OnGlobalFocusChangeListener inputFocusListener;
    private ViewTreeObserver.OnTouchModeChangeListener inputTouchModeListener;
    private long lastInputHoverLogAt;

    private final Runnable playerStateTicker = new Runnable() {
        @Override
        public void run() {
            if (!foreground || !windowFocused) {
                foregroundWorkStarted = false;
                return;
            }
            if (!embeddedFullScreen && activeTab != null) capturePlayerState(activeTab);
            updateAdblockStatus();
            handler.postDelayed(this, 15000L);
        }
    };

    private final Runnable playerControlsTicker = new Runnable() {
        @Override
        public void run() {
            if (!foreground || !windowFocused) {
                foregroundWorkStarted = false;
                return;
            }
            // Панель скрыта в fullscreen, а постоянный DOM-probe там лишь создаёт
            // лишнюю работу на старом WebView и может совпасть с обработкой ввода.
            if (!embeddedFullScreen && activeTab != null) refreshPlayerControls(activeTab, false);
            handler.postDelayed(this, 8000L);
        }
    };

    private final Runnable sleepTimerTicker = new Runnable() {
        @Override
        public void run() {
            if (sleepTimerEndsAt <= 0L) return;
            long remaining = sleepTimerEndsAt - SystemClock.elapsedRealtime();
            if (remaining <= 0L) {
                expireSleepTimer();
                return;
            }
            if (remaining <= 60_000L && !sleepTimerWarningShown) {
                sleepTimerWarningShown = true;
                showSleepTimerWarning();
            }
            handler.postDelayed(this, Math.min(30_000L, Math.max(1000L, remaining)));
        }
    };

    private final Runnable settingsTimerRefresher = new Runnable() {
        @Override
        public void run() {
            if (settingsOverlay == null || settingsCategory != 3) return;
            String status = sleepTimerStatusText();
            if (settingsTimerCardSub != null) settingsTimerCardSub.setText(status);
            if (settingsTimerStatus != null) settingsTimerStatus.setText(status);
            if (sleepTimerEndsAt > 0L) handler.postDelayed(this, 15_000L);
            else if (settingsSystemPanel == SYSTEM_PANEL_TIMER) refreshSettingsGrid(null);
        }
    };

    @Override
    protected void onCreate(Bundle savedInstanceState) {
        setTheme(shouldUseLightTheme() ? R.style.AppThemeLight : R.style.AppTheme);
        super.onCreate(savedInstanceState);
        requestWindowFeature(Window.FEATURE_NO_TITLE);
        // Инспекция WebView открывает cookies и сессии всех вкладок любому с adb.
        // Включаем её только в отладочной сборке, не в release.
        try {
            WebView.setWebContentsDebuggingEnabled(false);
        } catch (Throwable ignored) {}
        applyThemePalette();
        loadUiShellPrefs();
        getWindow().setStatusBarColor(BG);
        getWindow().setNavigationBarColor(BG);
        if (lightTheme && Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
            getWindow().getDecorView().setSystemUiVisibility(
                    View.SYSTEM_UI_FLAG_LIGHT_STATUS_BAR | View.SYSTEM_UI_FLAG_LIGHT_NAVIGATION_BAR);
        }
        getWindow().addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON);
        enableImmersiveMode();

        compact = phonePlayerSurface()
                || getResources().getConfiguration().screenWidthDp < 600;
        int widthDp = getResources().getConfiguration().screenWidthDp;
        gridColumns = compact ? 2 : Math.max(4, Math.min(6, widthDp / 210));
        store = new MovieStore(this);
        adBlocker = new AdBlocker(this);
        playerUrlRules = new PlayerUrlRules(this);
        adRemovalStore = new AdRemovalStore(this);
        buildUi();
        playerHost = new PlayerHost(this, this::onPlayerFullscreenChanged);
        handler.postDelayed(this::checkModernWebView, 700L);
        setUpdateAvailable(UpdateManager.hasAvailableUpdate(this));
        refreshHome();
        try {
            restoreTabs();
            String activeKey = store.loadActiveTabKey();
            BrowserTab restored = findTab(activeKey);
            if (restored != null) showTab(restored); else showSearch();
        } catch (Throwable startupError) {
            for (BrowserTab tab : new ArrayList<>(tabs)) tab.destroy();
            tabs.clear();
            store.saveTabs(new ArrayList<>(), "");
            showSearch();
            Toast.makeText(this, "Открыт безопасный режим", Toast.LENGTH_LONG).show();
        }
        handler.postDelayed(() -> UpdateManager.check(this, false, this::setUpdateAvailable), 4500L);
        if (savedInstanceState != null && savedInstanceState.getBoolean(STATE_SETTINGS_OPEN, false)) {
            showSettingsDialog(savedInstanceState.getInt(STATE_SETTINGS_CATEGORY, 0),
                    savedInstanceState.getString(STATE_SETTINGS_FOCUS));
        }
    }

    @Override
    protected void onSaveInstanceState(Bundle outState) {
        super.onSaveInstanceState(outState);
        if (settingsOverlay == null) return;
        outState.putBoolean(STATE_SETTINGS_OPEN, true);
        outState.putInt(STATE_SETTINGS_CATEGORY, settingsCategory);
        View focused = getCurrentFocus();
        Object tag = focused == null ? null : focused.getTag();
        if (tag instanceof String) outState.putString(STATE_SETTINGS_FOCUS, (String) tag);
    }

    private void setUpdateAvailable(boolean available) {
        updateAvailable = available;
        if (updateNotificationDot != null) {
            updateNotificationDot.setVisibility(available ? View.VISIBLE : View.GONE);
        }
    }

    private void configureServiceWorkerBlocking() {
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.N) return;
        try {
            ServiceWorkerController controller = ServiceWorkerController.getInstance();
            controller.getServiceWorkerWebSettings().setBlockNetworkLoads(false);
            controller.setServiceWorkerClient(new ServiceWorkerClient() {
                @Override
                public WebResourceResponse shouldInterceptRequest(WebResourceRequest request) {
                    adBlocker.observeRequest("service-worker", request);
                    WebResourceResponse neutralized = adBlocker.interceptKnownVideoAd(request);
                    if (neutralized != null) return neutralized;
                    return null;
                }
            });
        } catch (Exception ignored) {
        }
    }

    private void buildUi() {
        applyShellPalette();
        shellRoot = new FrameLayout(this);
        shellRoot.setBackground(shellBackdrop(false));
        setContentView(shellRoot);

        appRoot = new LinearLayout(this);
        appRoot.setOrientation(LinearLayout.VERTICAL);
        shellRoot.addView(appRoot, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));

        LinearLayout main = new LinearLayout(this);
        main.setOrientation(LinearLayout.VERTICAL);
        appRoot.addView(main, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));

        // Шапка макета: ось на y=76 — бренд | пилюли вкладок | настройки. Полоса вкладок выше
        // пилюль на ringRoom с каждой стороны: там рисуется кольцо фокуса, а скролл его не режет.
        int ringRoom = u(8);
        int pill = btn(64);
        LinearLayout header = new LinearLayout(this);
        header.setOrientation(phonePortraitUi() ? LinearLayout.VERTICAL : LinearLayout.HORIZONTAL);
        header.setGravity(Gravity.CENTER_VERTICAL);
        int headerTop = phonePlayerSurface()
                ? u(phonePortraitUi() ? 8 : 6)
                : Math.max(0, u(76) - pill / 2 - ringRoom);
        header.setPadding(shellSide(), headerTop, shellSide(), phonePortraitUi() ? u(6) : 0);
        header.setClipChildren(false);
        header.setClipToPadding(false);
        appHeader = header;
        LinearLayout headerTopRow = header;
        if (phonePortraitUi()) {
            headerTopRow = new LinearLayout(this);
            headerTopRow.setOrientation(LinearLayout.HORIZONTAL);
            headerTopRow.setGravity(Gravity.CENTER_VERTICAL);
            headerTopRow.setClipChildren(false);
            header.addView(headerTopRow, new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));
        }
        headerTopRow.addView(shellBrand(), new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        // Стрелки — отдельные круги по краям полосы, вкладки прокручиваются между ними
        // и гаснут к краям прокрутки, не заходя под стрелки.
        // Полоса режет своих детей по границам — иначе прокрутка рисует вкладки под стрелками.
        // Кольцо фокуса стрелки помещается в её обёртку с запасом ringRoom.
        LinearLayout tabStrip = new LinearLayout(this);
        tabStrip.setOrientation(LinearLayout.HORIZONTAL);
        tabStrip.setGravity(Gravity.CENTER_VERTICAL);
        appTabStrip = tabStrip;
        appSectionNav = tabStrip; // совместимость: секции живут в strip
        homeSectionButtons = null;

        int arrow = phonePlayerSurface() ? btn(40) : btn(56);
        int arrowBox = arrow + 2 * ringRoom;
        tabOverflowLeft = tabArrowBox(createTabOverflowHint(R.drawable.ic_v2_chevron_left, false), arrow);
        LinearLayout.LayoutParams leftArrowLp = new LinearLayout.LayoutParams(arrowBox, arrowBox);
        leftArrowLp.rightMargin = u(4);
        if (!phonePlayerSurface()) tabStrip.addView(tabOverflowLeft, leftArrowLp);
        else tabOverflowLeft.setVisibility(View.GONE);

        HorizontalScrollView tabScroll = new HorizontalScrollView(this);
        tabScrollView = tabScroll;
        tabScroll.setHorizontalScrollBarEnabled(false);
        tabScroll.setOverScrollMode(View.OVER_SCROLL_NEVER);
        tabScroll.setFillViewport(false);
        tabScroll.setHorizontalFadingEdgeEnabled(true);
        tabScroll.setFadingEdgeLength(u(56));
        tabButtons = new LinearLayout(this);
        tabButtons.setOrientation(LinearLayout.HORIZONTAL);
        tabButtons.setGravity(Gravity.CENTER_VERTICAL);
        tabButtons.setClipChildren(false);
        tabButtons.setPadding(ringRoom, 0, ringRoom, 0);
        tabScroll.addView(tabButtons, new HorizontalScrollView.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, pill + 2 * ringRoom));
        tabStrip.addView(tabScroll, new LinearLayout.LayoutParams(0, pill + 2 * ringRoom, 1f));

        tabOverflowRight = tabArrowBox(createTabOverflowHint(R.drawable.ic_v2_chevron_right, true), arrow);
        LinearLayout.LayoutParams rightArrowLp = new LinearLayout.LayoutParams(arrowBox, arrowBox);
        rightArrowLp.leftMargin = u(4);
        if (!phonePlayerSurface()) tabStrip.addView(tabOverflowRight, rightArrowLp);
        else tabOverflowRight.setVisibility(View.GONE);
        tabStrip.setClipChildren(true);
        tabScroll.setClipChildren(true);
        tabScroll.setOnScrollChangeListener((v, scrollX, scrollY, oldScrollX, oldScrollY) ->
                updateTabOverflowHints());
        tabScroll.getViewTreeObserver().addOnGlobalLayoutListener(this::updateTabOverflowHints);

        LinearLayout.LayoutParams tabStripParams = phonePortraitUi()
                ? new LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, pill + 2 * ringRoom)
                : new LinearLayout.LayoutParams(0, pill + 2 * ringRoom, 1f);
        if (!phonePortraitUi()) tabStripParams.setMargins(u(48) - ringRoom, 0, u(14), 0);
        else tabStripParams.topMargin = u(8);
        header.addView(tabStrip, tabStripParams);

        FrameLayout settingsWrap = shCircleButton(R.drawable.ic_v2_settings, pill, u(28));
        settingsEntry = settingsWrap;
        settingsWrap.setContentDescription("Настройки");
        settingsWrap.setOnClickListener(v -> showSettingsDialog());
        updateNotificationDot = new View(this);
        updateNotificationDot.setBackground(new ShellUi.Surface().radius(-1f)
                .fill(SH_HOT[0]).stroke(SH_BG, u(2)));
        FrameLayout.LayoutParams dotParams = new FrameLayout.LayoutParams(u(12), u(12), Gravity.TOP | Gravity.END);
        dotParams.setMargins(0, u(8), u(8), 0);
        settingsWrap.addView(updateNotificationDot, dotParams);
        updateNotificationDot.setVisibility(updateAvailable ? View.VISIBLE : View.GONE);
        if (phonePortraitUi()) {
            View spacer = new View(this);
            headerTopRow.addView(spacer, new LinearLayout.LayoutParams(0, 1, 1f));
        }
        headerTopRow.addView(settingsWrap, new LinearLayout.LayoutParams(pill, pill));

        main.addView(header, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        content = new FrameLayout(this);
        main.addView(content, new LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f));

        buildSearchPanel();
        rebuildTabButtons();
    }

    /** Плитка с существующим логотипом, перекрашенным в белый, и «Сиди и смотри» Medeo ExtraBold. */
    private View shellBrand() {
        LinearLayout brand = new LinearLayout(this);
        brand.setOrientation(LinearLayout.HORIZONTAL);
        brand.setGravity(Gravity.CENTER_VERTICAL);
        brand.setClipChildren(false);
        float brandCss = phonePortraitUi() ? 30f : (phoneLandscapeUi() ? 28f : 34f);
        float brandTileCss = phonePlayerSurface() ? 48f : 64f;
        brand.addView(brandTile(brandTileCss, 20f, true),
                new LinearLayout.LayoutParams(u(brandTileCss), u(brandTileCss)));
        TextView first = shDisplay("Сиди", brandCss, 800, SH_INK);
        TextView middle = shDisplay("и", brandCss, 800, SH_HOT[0]);
        TextView last = shDisplay("смотри", brandCss, 800, SH_INK);
        for (TextView part : new TextView[]{first, middle, last}) part.setLetterSpacing(-0.02f);
        ShellUi.gradientText(middle, SH_HOT);
        int space = Math.round(first.getPaint().measureText(" "));
        LinearLayout.LayoutParams firstLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        firstLp.leftMargin = u(16);
        brand.addView(first, firstLp);
        LinearLayout.LayoutParams middleLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        middleLp.leftMargin = space;
        brand.addView(middle, middleLp);
        LinearLayout.LayoutParams lastLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        lastLp.leftMargin = space;
        brand.addView(last, lastLp);
        return brand;
    }

    private View brandTile(float sizeCss, float radiusCss, boolean glow) {
        FrameLayout tile = new FrameLayout(this);
        ShellUi.Surface bg = new ShellUi.Surface().radius(u(radiusCss)).gradient(135f, SH_BRAND);
        if (glow) bg.glow(ShellUi.alpha(0xFF2E83, 0.45f), u(30), u(10));
        tile.setBackground(bg);
        ImageView mark = new ImageView(this);
        mark.setImageResource(R.drawable.ic_brand_sofa);
        mark.setColorFilter(Color.WHITE, PorterDuff.Mode.SRC_IN);
        mark.setScaleType(ImageView.ScaleType.FIT_CENTER);
        tile.addView(mark, new FrameLayout.LayoutParams(
                u(sizeCss * 0.64f), u(sizeCss * 0.6f), Gravity.CENTER));
        return tile;
    }

    private void buildSearchPanel() {
        searchScroll = new ScrollView(this);
        searchScroll.setFillViewport(true);
        searchScroll.setClipToPadding(false);
        searchScroll.setClipChildren(false);
        searchScroll.setFocusable(false);
        searchScroll.setDescendantFocusability(ViewGroup.FOCUS_AFTER_DESCENDANTS);
        searchScroll.setVerticalScrollBarEnabled(false);
        searchScroll.setOverScrollMode(View.OVER_SCROLL_NEVER);

        LinearLayout panel = new LinearLayout(this);
        panel.setOrientation(LinearLayout.VERTICAL);
        panel.setClipChildren(false);
        panel.setClipToPadding(false);
        int headerBottom = u(76) + btn(64) / 2 + u(8);
        int homeTop = phonePlayerSurface() ? u(10) : Math.max(u(12), u(140) - headerBottom);
        panel.setPadding(shellSide(), homeTop, shellSide(), shellSide());
        searchScroll.addView(panel, new ScrollView.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        // 0) Ближайшие серии своих списков — короткая лента над поиском.
        scheduleStrip = new HorizontalScrollView(this);
        scheduleStrip.setHorizontalScrollBarEnabled(false);
        scheduleStrip.setOverScrollMode(View.OVER_SCROLL_NEVER);
        scheduleStrip.setFocusable(false);
        scheduleStrip.setDescendantFocusability(ViewGroup.FOCUS_BLOCK_DESCENDANTS);
        scheduleStrip.setVisibility(View.GONE);
        scheduleList = new LinearLayout(this);
        scheduleList.setOrientation(LinearLayout.HORIZONTAL);
        scheduleList.setGravity(Gravity.CENTER_VERTICAL);
        scheduleStrip.addView(scheduleList, new HorizontalScrollView.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, u(46)));
        LinearLayout.LayoutParams scheduleLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, u(46));
        scheduleLp.bottomMargin = u(18);
        panel.addView(scheduleStrip, scheduleLp);

        // 1) Поиск-пилюля на всю ширину (top 140, высота 84).
        searchSectionBlock = new LinearLayout(this);
        searchSectionBlock.setOrientation(LinearLayout.VERTICAL);
        searchSectionBlock.setClipChildren(false);
        panel.addView(searchSectionBlock, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        final LinearLayout searchRow = new LinearLayout(this);
        searchRow.setOrientation(LinearLayout.HORIZONTAL);
        searchRow.setGravity(Gravity.CENTER_VERTICAL);
        searchRow.setPadding(phonePlayerSurface() ? u(14) : u(34), 0,
                phonePlayerSurface() ? u(8) : u(10), 0);
        searchRow.setClipChildren(false);

        ImageView searchIcon = shIcon(R.drawable.ic_v2_search, ShellUi.alpha(SH_INK, 0.55f));
        searchRow.addView(searchIcon, new LinearLayout.LayoutParams(u(30), u(30)));

        queryInput = new EditText(this, null, 0, R.style.SidiSearchEdit);
        queryInput.setSingleLine(true);
        queryInput.setTextColor(SH_INK);
        queryInput.setHintTextColor(ShellUi.alpha(SH_INK, 0.55f));
        queryInput.setHint("Фильм, сериал или ссылка");
        queryInput.setTextSize(TypedValue.COMPLEX_UNIT_PX, textPx(phonePlayerSurface() ? 22 : 30));
        queryInput.setTypeface(ShellUi.font(this, ShellUi.INTER, 400, 30));
        queryInput.setIncludeFontPadding(false);
        queryInput.setPadding(u(18), 0, u(18), 0);
        queryInput.setHighlightColor(ShellUi.alpha(SH_HOT[0], 0.35f));
        queryInput.setImeOptions(EditorInfo.IME_ACTION_SEARCH);
        queryInput.setInputType(android.text.InputType.TYPE_CLASS_TEXT);
        styleQueryField();
        searchRow.addView(queryInput, new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.MATCH_PARENT, 1f));

        FrameLayout go = new FrameLayout(this);
        shFocusable(go);
        go.setContentDescription("Найти");
        go.addView(shIcon(R.drawable.ic_v2_search, Color.WHITE),
                new FrameLayout.LayoutParams(u(28), u(28), Gravity.CENTER));
        Runnable restyleGo = () -> {
            ShellUi.Surface bg = shHot(-1f);
            if (go.isFocused()) {
                bg.ring(0f, u(5), ShellUi.alpha(0xFFFFFF, 0.9f))
                        .glow(ShellUi.alpha(SH_HOT[0], 0.55f), u(40), u(12));
            }
            go.setBackground(bg);
        };
        restyleGo.run();
        shOnFocus(go, restyleGo, 1f);
        go.setOnClickListener(v -> startSearch());
        int goSize = phonePlayerSurface() ? u(48) : u(64);
        searchRow.addView(go, new LinearLayout.LayoutParams(goSize, goSize));

        final int fieldFill = shellDay ? SH_GLASS : ShellUi.alpha(0xFFFFFF, 0.07f);
        Runnable restyleSearch = () -> {
            boolean focused = queryInput.hasFocus();
            searchRow.setBackground(new ShellUi.Surface().radius(-1f)
                    .fill(focused ? SH_GLASS_HI : fieldFill)
                    .stroke(focused ? ShellUi.alpha(SH_INK, 0.45f) : SH_EDGE, focused ? u(2) : hair()));
            searchIcon.setColorFilter(focused ? SH_INK : ShellUi.alpha(SH_INK, 0.55f), PorterDuff.Mode.SRC_IN);
            invalidateShell();
        };
        restyleSearch.run();
        queryInput.setOnFocusChangeListener((v, focused) -> {
            restyleSearch.run();
            if (focused && SystemClock.elapsedRealtime() > searchClosedUntil) searchHistoryClosed = false;
            v.post(this::syncSearchHistory);
        });
        queryInput.setOnEditorActionListener((v, actionId, event) -> {
            if (actionId == EditorInfo.IME_ACTION_SEARCH
                    || (event != null && event.getKeyCode() == KeyEvent.KEYCODE_ENTER)) {
                startSearch();
                return true;
            }
            return false;
        });
        queryInput.setId(View.generateViewId());
        queryInput.setOnKeyListener((v, keyCode, event) -> {
            if (event.getAction() != KeyEvent.ACTION_DOWN || keyCode != KeyEvent.KEYCODE_DPAD_DOWN) {
                return false;
            }
            if (searchHistoryBlock == null || searchHistoryBlock.getVisibility() != View.VISIBLE) return false;
            if (searchHistoryBlock.getChildCount() == 0) return false;
            View first = searchHistoryBlock.getChildAt(0);
            first.setFocusableInTouchMode(true);
            first.requestFocus();
            return true;
        });
        queryInput.addTextChangedListener(new TextWatcher() {
            @Override public void beforeTextChanged(CharSequence s, int start, int count, int after) { }
            @Override public void onTextChanged(CharSequence s, int start, int before, int count) { }
            @Override public void afterTextChanged(Editable s) {
                if (queryInput.hasFocus() && !searchHistoryApplying
                        && SystemClock.elapsedRealtime() > searchClosedUntil) searchHistoryClosed = false;
                queryInput.post(() -> syncSearchHistory());
            }
        });
        queryInput.post(this::styleQueryField);
        searchSectionBlock.addView(searchRow, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, phonePlayerSurface() ? u(56) : u(84)));

        searchHistoryBlock = new LinearLayout(this);
        searchHistoryBlock.setOrientation(LinearLayout.VERTICAL);
        searchHistoryBlock.setClipChildren(false);
        searchHistoryBlock.setVisibility(View.GONE);
        LinearLayout.LayoutParams historyLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        historyLp.topMargin = u(10);
        searchSectionBlock.addView(searchHistoryBlock, historyLp);

        final LinearLayout statusRow = new LinearLayout(this);
        statusRow.setOrientation(LinearLayout.HORIZONTAL);
        statusRow.setGravity(Gravity.CENTER_VERTICAL);
        statusRow.setPadding(u(34), u(14), 0, 0);
        statusRow.setVisibility(View.GONE);
        searchProgress = new ProgressBar(this);
        searchProgress.setVisibility(View.GONE);
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.LOLLIPOP) {
            searchProgress.setIndeterminateTintList(android.content.res.ColorStateList.valueOf(SH_HOT[0]));
        }
        statusRow.addView(searchProgress, new LinearLayout.LayoutParams(u(28), u(28)));
        statusText = shText("", 21, 500, SH_MUTE);
        statusText.setPadding(u(12), 0, 0, 0);
        statusText.addTextChangedListener(new TextWatcher() {
            @Override public void beforeTextChanged(CharSequence s, int start, int count, int after) { }
            @Override public void onTextChanged(CharSequence s, int start, int before, int count) { }
            @Override public void afterTextChanged(Editable s) {
                statusRow.setVisibility(s.length() > 0 ? View.VISIBLE : View.GONE);
            }
        });
        statusRow.addView(statusText, new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        searchSectionBlock.addView(statusRow);

        resultsList = new LinearLayout(this);
        resultsList.setOrientation(LinearLayout.VERTICAL);
        resultsList.setClipChildren(false);
        searchSectionBlock.addView(resultsList, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        // 2) Ряд: hero 1110×514 + колонка «Недавние» (top 256).
        LinearLayout homeMainRow = new LinearLayout(this);
        homeMainRow.setOrientation(phonePortraitUi() ? LinearLayout.VERTICAL : LinearLayout.HORIZONTAL);
        homeMainRow.setGravity(Gravity.TOP);
        homeMainRow.setClipChildren(false);
        LinearLayout.LayoutParams homeRowParams = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        homeRowParams.topMargin = phonePlayerSurface() ? u(16) : u(32);
        panel.addView(homeMainRow, homeRowParams);

        continueSectionBlock = new LinearLayout(this);
        continueSectionBlock.setOrientation(LinearLayout.VERTICAL);
        continueSectionBlock.setClipChildren(false);
        homeHeroTitle = shText("", 22, 600, SH_INK); // заголовок секции в макете не показывается
        continueList = new LinearLayout(this);
        continueList.setOrientation(LinearLayout.VERTICAL);
        continueList.setClipChildren(false);
        continueSectionBlock.addView(continueList, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        if (phonePortraitUi()) {
            homeMainRow.addView(continueSectionBlock, new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, phoneHeroHeight()));
        } else if (phoneLandscapeUi()) {
            homeMainRow.addView(continueSectionBlock, new LinearLayout.LayoutParams(
                    0, phoneHeroHeight(), 1.35f));
        } else {
            homeMainRow.addView(continueSectionBlock, new LinearLayout.LayoutParams(u(1110), u(514)));
        }

        recentsSectionBlock = new LinearLayout(this);
        recentsSectionBlock.setOrientation(LinearLayout.VERTICAL);
        LinearLayout recentHead = new LinearLayout(this);
        recentHead.setOrientation(LinearLayout.HORIZONTAL);
        recentHead.setGravity(Gravity.CENTER_VERTICAL);
        TextView recentTitle = shDisplay("Недавние", 36, 700, SH_INK);
        recentTitle.setLetterSpacing(-0.02f);
        recentHead.addView(recentTitle, new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        recentHead.setClipChildren(false);
        recentsSectionBlock.setClipChildren(false);
        // Пилюля выше строки заголовка и с полями: отрицательные поля держат подпись на месте макета.
        LinearLayout.LayoutParams allLp = new LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, u(46));
        allLp.topMargin = -u(4);
        allLp.bottomMargin = -u(4);
        allLp.rightMargin = -u(12);
        recentHead.addView(recentsAllPill(), allLp);
        recentsSectionBlock.addView(recentHead, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));
        recentList = new LinearLayout(this);
        recentList.setOrientation(LinearLayout.VERTICAL);
        ScrollView recentScroll = new ScrollView(this);
        recentScroll.setVerticalScrollBarEnabled(false);
        recentScroll.setOverScrollMode(View.OVER_SCROLL_NEVER);
        recentScroll.setFocusable(false);
        recentScroll.setDescendantFocusability(ViewGroup.FOCUS_AFTER_DESCENDANTS);
        recentScroll.addView(recentList, new ScrollView.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));
        recentsSectionBlock.addView(recentScroll, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, 4 * (u(108) + u(12 * densityScale()))));
        LinearLayout.LayoutParams recentParams = phonePortraitUi()
                ? new LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.WRAP_CONTENT)
                : new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f);
        recentParams.leftMargin = phonePortraitUi() ? 0 : (phoneLandscapeUi() ? u(16) : u(32));
        if (phonePortraitUi()) recentParams.topMargin = u(16);
        homeMainRow.addView(recentsSectionBlock, recentParams);

        // 3) Избранное — полка постеров 200×300 до правого края экрана (top 806).
        favoritesSectionBlock = new LinearLayout(this);
        favoritesSectionBlock.setOrientation(LinearLayout.VERTICAL);
        favoritesSectionBlock.setClipChildren(false);
        LinearLayout favHead = new LinearLayout(this);
        favHead.setOrientation(LinearLayout.HORIZONTAL);
        favHead.setGravity(Gravity.CENTER_VERTICAL);
        TextView favTitle = shDisplay("Хочу посмотреть", 36, 700, SH_INK);
        favTitle.setLetterSpacing(-0.02f);
        favHead.addView(favTitle);
        favoritesCountLabel = shText("0", 20, 700, SH_INK);
        favoritesCountLabel.setGravity(Gravity.CENTER);
        favoritesCountLabel.setPadding(u(12), 0, u(12), 0);
        favoritesCountLabel.setBackground(new ShellUi.Surface().radius(u(15))
                .fill(ShellUi.alpha(SH_INK, 0.14f)));
        LinearLayout.LayoutParams countLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, u(34));
        countLp.leftMargin = u(14);
        favHead.addView(favoritesCountLabel, countLp);
        favoritesSectionBlock.addView(favHead, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));
        HorizontalScrollView favScroll = new HorizontalScrollView(this);
        favScroll.setHorizontalScrollBarEnabled(false);
        favScroll.setOverScrollMode(View.OVER_SCROLL_NEVER);
        favScroll.setClipToPadding(false);
        favScroll.setClipChildren(false);
        favScroll.setPadding(shellSide(), u(20), shellSide(), shellSide());
        favoritesList = new LinearLayout(this);
        favoritesList.setOrientation(LinearLayout.HORIZONTAL);
        favoritesList.setClipChildren(false);
        favScroll.addView(favoritesList, new HorizontalScrollView.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT));
        LinearLayout.LayoutParams favScrollLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        favScrollLp.leftMargin = -shellSide();
        favScrollLp.rightMargin = -shellSide();
        favoritesSectionBlock.addView(favScroll, favScrollLp);
        LinearLayout.LayoutParams favParams = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        favParams.topMargin = u(36);
        panel.addView(favoritesSectionBlock, favParams);

        homeHeroSubtitle = shText("", 12, 400, SH_MUTE); // retained for API compat; not shown as page hero
        applyHomeSectionVisibility();
    }

    private void styleQueryField() {
        if (queryInput == null) return;
        clearFieldChrome(queryInput);
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
            GradientDrawable cursor = new GradientDrawable();
            cursor.setColor(SH_HOT[0]);
            cursor.setSize(Math.max(2, u(3)), u(34));
            queryInput.setTextCursorDrawable(cursor);
        }
    }

    private void syncSearchHistory() {
        if (searchHistoryBlock == null || queryInput == null || store == null) return;
        View focus = getCurrentFocus();
        boolean inList = focus != null && isInside(focus, searchHistoryBlock);
        String typed = queryInput.getText() == null ? "" : queryInput.getText().toString().trim();
        boolean show = !searchHistoryClosed && (queryInput.hasFocus() || inList);
        List<String> shown = new ArrayList<>();
        if (show) {
            String prefix = typed.toLowerCase(Locale.ROOT);
            for (String query : store.searchHistory()) {
                if (query.equalsIgnoreCase(typed)) continue;
                if (prefix.isEmpty() || query.toLowerCase(Locale.ROOT).startsWith(prefix)) shown.add(query);
            }
        }
        if (!show || shown.isEmpty()) {
            if (inList) return;
            searchHistorySignature = "";
            searchHistoryBlock.removeAllViews();
            searchHistoryBlock.setVisibility(View.GONE);
            queryInput.setNextFocusDownId(View.NO_ID);
            return;
        }
        String signature = TextUtils.join("\n", shown);
        if (!signature.equals(searchHistorySignature) || searchHistoryBlock.getChildCount() != shown.size()) {
            searchHistorySignature = signature;
            searchHistoryBlock.removeAllViews();
            View previous = queryInput;
            for (int i = 0; i < shown.size(); i++) {
                View row = searchHistoryRow(shown.get(i));
                row.setNextFocusUpId(previous.getId());
                if (previous != queryInput) previous.setNextFocusDownId(row.getId());
                searchHistoryBlock.addView(row);
                previous = row;
            }
        }
        searchHistoryBlock.setVisibility(View.VISIBLE);
        if (searchHistoryBlock.getChildCount() > 0) {
            queryInput.setNextFocusDownId(searchHistoryBlock.getChildAt(0).getId());
        }
    }

    private View searchHistoryRow(String query) {
        LinearLayout row = new LinearLayout(this);
        row.setId(View.generateViewId());
        row.setOrientation(LinearLayout.HORIZONTAL);
        row.setGravity(Gravity.CENTER_VERTICAL);
        row.setPadding(u(22), 0, u(22), 0);
        shFocusable(row);
        row.setFocusableInTouchMode(true);
        row.setContentDescription("История поиска: " + query);
        row.setOnClickListener(v -> {
            searchHistoryApplying = true;
            searchHistoryClosed = true;
            queryInput.setText(query);
            searchHistoryApplying = false;
            startSearch();
        });
        row.setOnKeyListener((v, keyCode, event) -> {
            if (event.getAction() != KeyEvent.ACTION_DOWN || keyCode != KeyEvent.KEYCODE_DPAD_UP) return false;
            if (searchHistoryBlock == null || searchHistoryBlock.getChildAt(0) != row) return false;
            queryInput.requestFocus();
            return true;
        });
        ImageView icon = shIcon(R.drawable.ic_v2_history, SH_MUTE);
        row.addView(icon, new LinearLayout.LayoutParams(u(22), u(22)));
        TextView label = shText(query, 24, 500, SH_INK);
        LinearLayout.LayoutParams labelLp = new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f);
        labelLp.leftMargin = u(14);
        row.addView(label, labelLp);
        Runnable restyle = () -> {
            boolean focused = row.isFocused();
            row.setBackground(focused
                    ? new ShellUi.Surface().radius(u(22)).fill(SH_ON).ring(0f, u(5), SH_RING)
                    : shGlass(u(22)));
            label.setTextColor(focused ? SH_ON_INK : SH_INK);
            icon.setColorFilter(focused ? SH_ON_INK : SH_MUTE, PorterDuff.Mode.SRC_IN);
        };
        restyle.run();
        shOnFocus(row, () -> {
            restyle.run();
            row.post(this::syncSearchHistory);
        }, 1f);
        LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, u(58));
        lp.topMargin = searchHistoryBlock.getChildCount() == 0 ? 0 : u(8);
        row.setLayoutParams(lp);
        return row;
    }

    private void refreshSchedule() {
        if (scheduleStrip == null || store == null) return;
        String queryKey = scheduleQueryKey();
        if (!queryKey.equals(scheduleQueryKey)) {
            scheduleQueryKey = queryKey;
            scheduleLoaded = false;
            scheduleLines = new ArrayList<>();
        }
        renderScheduleStrip();
        if (queryKey.isEmpty() || scheduleLoaded || scheduleInFlight) return;
        if (SystemClock.elapsedRealtime() < scheduleRetryAt) return;
        List<MyShowsSchedule.Query> queries = scheduleQueries();
        if (queries.isEmpty()) return;
        scheduleInFlight = true;
        int generation = ++scheduleGeneration;
        ioPool.execute(() -> {
            MyShowsSchedule.Result result = MyShowsSchedule.load(queries);
            handler.post(() -> {
                if (generation != scheduleGeneration) return;
                scheduleInFlight = false;
                if (!queryKey.equals(scheduleQueryKey)) return;
                if (!result.reachedApi) {
                    scheduleRetryAt = SystemClock.elapsedRealtime() + 60_000L;
                    return;
                }
                scheduleLines = result.lines;
                scheduleLoaded = true;
                StringBuilder shown = new StringBuilder();
                for (MyShowsSchedule.Line line : result.lines) {
                    if (shown.length() > 0) shown.append(" | ");
                    shown.append(line.text);
                }
                Log.i("SidiSchedule", "shows=" + queries.size()
                        + " reached=" + result.reachedApi
                        + " lines=" + result.lines.size()
                        + " text=" + shown);
                renderScheduleStrip();
            });
        });
    }

    private String scheduleQueryKey() {
        StringBuilder out = new StringBuilder();
        for (MovieRecord record : scheduleShows()) out.append(record.key).append('\n');
        return out.toString();
    }

    /** Сериалы из «сейчас смотрю» и «Хочу посмотреть», без общего каталога. */
    private List<MovieRecord> scheduleShows() {
        LinkedHashMap<String, MovieRecord> shows = new LinkedHashMap<>();
        if (store == null) return new ArrayList<>();
        for (MovieRecord record : store.favorites()) {
            if (isSeries(record) && record.key != null && !record.key.isEmpty()) shows.put(record.key, record);
        }
        for (MovieRecord record : store.recents()) {
            if (!isWatchingSeries(record) || record.key == null || record.key.isEmpty()) continue;
            shows.put(record.key, record);
        }
        return new ArrayList<>(shows.values());
    }

    private boolean isWatchingSeries(MovieRecord record) {
        return isSeries(record) && hasWatchProgress(record);
    }

    private List<MyShowsSchedule.Query> scheduleQueries() {
        List<MyShowsSchedule.Query> queries = new ArrayList<>();
        for (MovieRecord record : scheduleShows()) {
            queries.add(new MyShowsSchedule.Query(
                    displayTitle(record), record.year, MyShowsSchedule.kinopoiskIdOf(record.key)));
        }
        return queries;
    }

    private void renderScheduleStrip() {
        if (scheduleStrip == null || scheduleList == null) return;
        scheduleList.removeAllViews();
        if (scheduleLines == null || scheduleLines.isEmpty()) {
            scheduleStrip.setVisibility(View.GONE);
            return;
        }
        for (MyShowsSchedule.Line line : scheduleLines) {
            TextView pill = shText(line.text, 22, 600, SH_INK);
            pill.setGravity(Gravity.CENTER_VERTICAL);
            pill.setPadding(u(18), 0, u(18), 0);
            pill.setMaxWidth(u(720));
            pill.setBackground(shGlass(u(23)));
            pill.setFocusable(false);
            pill.setContentDescription(line.text);
            LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.WRAP_CONTENT, u(46));
            lp.rightMargin = u(12);
            scheduleList.addView(pill, lp);
        }
        scheduleStrip.setVisibility(View.VISIBLE);
    }

    private void applyShellPalette() {
        // App metrics exclude the hidden TV nav bar (1920×984); the shell is drawn edge to edge.
        android.util.DisplayMetrics dm = new android.util.DisplayMetrics();
        getWindowManager().getDefaultDisplay().getRealMetrics(dm);
        if (dm.widthPixels <= 0 || dm.heightPixels <= 0) dm = getResources().getDisplayMetrics();
        screenWidthPx = dm.widthPixels;
        screenHeightPx = dm.heightPixels;
        float scale;
        if (phonePlayerSurface()) {
            float density = dm.density > 0f ? dm.density : getResources().getDisplayMetrics().density;
            float widthDp = dm.widthPixels / density;
            float heightDp = dm.heightPixels / density;
            boolean landscape = widthDp > heightDp;
            float shortDp = Math.min(widthDp, heightDp);
            // PHONE_SHELL_ADAPTIVE: 64 px макета → доля короткой стороны, а не 64 dp.
            float pillDp = landscape
                    ? clampFloat(heightDp * 0.108f, 34f, 42f)
                    : clampFloat(shortDp * 0.102f, 36f, 44f);
            if (shortDp >= 600f) pillDp = clampFloat(shortDp * 0.072f, 40f, 48f);
            scale = density * (pillDp / 64f);
        } else {
            scale = Math.min(dm.widthPixels / 1920f, dm.heightPixels / 1080f);
        }
        shellScale = scale > 0f ? scale : 1f;
        phoneBuiltOrientation = getResources().getConfiguration().orientation;
        shellDay = lightTheme;
        if (shellDay) {
            SH_BG = 0xFFF4F1FF;
            SH_INK = 0xFF140F2E;
            SH_INK_SOFT = ShellUi.alpha(SH_INK, 0.88f);
            SH_MUTE = ShellUi.alpha(SH_INK, 0.62f);
            SH_GLASS = ShellUi.alpha(0xFFFFFF, 0.62f);
            SH_GLASS_HI = ShellUi.alpha(0xFFFFFF, 0.86f);
            SH_EDGE = ShellUi.alpha(SH_INK, 0.10f);
            SH_RING = ShellUi.alpha(0xFF2E83, 0.30f);
            SH_ON = 0xFF140F2E;
            SH_ON_INK = Color.WHITE;
            SH_ON_SUB = ShellUi.alpha(0xFFFFFF, 0.70f);
            SH_ON_CHIP = ShellUi.alpha(0xFFFFFF, 0.16f);
            SH_TRACK = ShellUi.alpha(SH_INK, 0.14f);
        } else {
            SH_BG = 0xFF0B0820;
            SH_INK = Color.WHITE;
            SH_INK_SOFT = ShellUi.alpha(0xFFFFFF, 0.88f);
            SH_MUTE = ShellUi.alpha(0xFFFFFF, 0.66f);
            SH_GLASS = ShellUi.alpha(0xFFFFFF, 0.08f);
            SH_GLASS_HI = ShellUi.alpha(0xFFFFFF, 0.16f);
            SH_EDGE = ShellUi.alpha(0xFFFFFF, 0.12f);
            SH_RING = ShellUi.alpha(0xFFFFFF, 0.22f);
            SH_ON = Color.WHITE;
            SH_ON_INK = 0xFF140F2E;
            SH_ON_SUB = 0xFF6E66A0;
            SH_ON_CHIP = 0xFFEFEAFF;
            SH_TRACK = ShellUi.alpha(0xFFFFFF, 0.18f);
        }
        if (accentStrength <= 0) SH_HOT = new int[]{0xFFD0609A, 0xFFD8936C};
        else if (accentStrength >= 2) SH_HOT = new int[]{0xFFFF0A78, 0xFFFF6A1A};
        else SH_HOT = new int[]{0xFFFF2E83, 0xFFFF7A3D};
    }

    private Drawable shellBackdrop(boolean settings) {
        float k = shellDay ? 0.5f : 1f;
        if (settings) {
            return new ShellUi.Backdrop(SH_BG,
                    new float[]{0.08f, 0.40f, 800f, 700f, 0.70f, 0f, 800f, 560f, 1f, 1f, 900f, 600f},
                    new int[]{ShellUi.alpha(0x7A5CFF, 0.42f * k), ShellUi.alpha(0xFF2E83, 0.24f * k),
                            ShellUi.alpha(0x28C8FF, 0.20f * k)});
        }
        return new ShellUi.Backdrop(SH_BG,
                new float[]{0.18f, 0.52f, 900f, 620f, 0.62f, 0.30f, 700f, 520f,
                        0.96f, 0.70f, 820f, 600f, 0.40f, 1.12f, 900f, 400f},
                new int[]{ShellUi.alpha(0x7A5CFF, 0.45f * k), ShellUi.alpha(0xFF2E83, 0.28f * k),
                        ShellUi.alpha(0x28C8FF, 0.22f * k), ShellUi.alpha(0xFF7A3D, 0.22f * k)});
    }

    /** CSS px макета 1920×1080 → px экрана. */
    private int u(float css) {
        return Math.round(css * shellScale);
    }

    private boolean phonePortraitUi() {
        return phonePlayerSurface()
                && getResources().getConfiguration().orientation
                == Configuration.ORIENTATION_PORTRAIT;
    }

    private boolean phoneLandscapeUi() {
        return phonePlayerSurface() && !phonePortraitUi();
    }

    /** Боковые поля оболочки: на ТВ как в макете, на телефоне узкие. */
    private int shellSide() {
        if (!phonePlayerSurface()) return u(72);
        return u(phonePortraitUi() ? 16 : 20);
    }

    private int phoneHeroHeight() {
        int basis = screenHeightPx > 0 ? screenHeightPx : getResources().getDisplayMetrics().heightPixels;
        if (phoneLandscapeUi()) return Math.max(u(168), Math.round(basis * 0.56f));
        return Math.max(u(210), Math.round(basis * 0.32f));
    }

    private float hair() {
        return Math.max(1f, shellScale);
    }

    private float textPx(float css) {
        return css * shellScale * uiTextScale;
    }

    private int btn(float css) {
        return Math.round(css * shellScale * uiButtonScale);
    }

    private float densityScale() {
        if ("dense".equals(listDensity)) return 0.7f;
        if ("comfortable".equals(listDensity)) return 1.45f;
        return 1f;
    }

    private TextView shText(String value, float css, int weight, int color) {
        return shText(value, css, weight, color, ShellUi.INTER);
    }

    private TextView shDisplay(String value, float css, int weight, int color) {
        return shText(value, css, weight, color, ShellUi.MEDEO);
    }

    private TextView shText(String value, float css, int weight, int color, String font) {
        TextView t = new TextView(this);
        t.setText(value);
        t.setTextColor(color);
        t.setTextSize(TypedValue.COMPLEX_UNIT_PX, textPx(css));
        t.setTypeface(ShellUi.font(this, font, weight, css));
        t.setIncludeFontPadding(false);
        t.setSingleLine(true);
        t.setEllipsize(TextUtils.TruncateAt.END);
        return t;
    }

    private ShellUi.Surface shGlass(float radiusPx) {
        return new ShellUi.Surface().radius(radiusPx).fill(SH_GLASS).stroke(SH_EDGE, hair());
    }

    private ShellUi.Surface shHot(float radiusPx) {
        return new ShellUi.Surface().radius(radiusPx).gradient(100f, SH_HOT);
    }

    private ImageView shIcon(int res, int color) {
        ImageView icon = new ImageView(this);
        icon.setImageResource(res);
        icon.setColorFilter(color, PorterDuff.Mode.SRC_IN);
        icon.setScaleType(ImageView.ScaleType.FIT_CENTER);
        icon.setFocusable(false);
        icon.setImportantForAccessibility(View.IMPORTANT_FOR_ACCESSIBILITY_NO);
        return icon;
    }

    private void shFocusable(View view) {
        view.setFocusable(true);
        view.setClickable(true);
        ensureNoSystemFocus(view);
    }

    /** Кольца и свечение рисуются за границами view: после смены фокуса перерисовываем весь экран. */
    private void shOnFocus(View view, Runnable restyle, float scale) {
        view.setOnFocusChangeListener((v, focused) -> {
            restyle.run();
            if (scale != 1f) {
                float to = focused ? scale : 1f;
                v.animate().cancel();
                v.animate().scaleX(to).scaleY(to).setDuration(animMs(160))
                        .setUpdateListener(a -> invalidateShell()).start();
            }
            invalidateShell();
        });
    }

    private void invalidateShell() {
        if (shellRoot == null) return;
        // Full-root invalidation also redraws the player WebView and stutters video.
        if (activeTab != null && activeTab.webView != null) {
            if (appHeader != null) appHeader.invalidate();
            return;
        }
        shellRoot.invalidate();
    }

    private static boolean isInside(View view, View ancestor) {
        View v = view;
        while (v != null) {
            if (v == ancestor) return true;
            android.view.ViewParent parent = v.getParent();
            v = parent instanceof View ? (View) parent : null;
        }
        return false;
    }

    /** Круглая glass-кнопка шапки и настроек; в фокусе — белая с кольцом. */
    private FrameLayout shCircleButton(int iconRes, int size, int iconSize) {
        FrameLayout button = new FrameLayout(this);
        shFocusable(button);
        button.setClipChildren(false);
        ImageView icon = shIcon(iconRes, SH_INK);
        button.addView(icon, new FrameLayout.LayoutParams(iconSize, iconSize, Gravity.CENTER));
        Runnable restyle = () -> {
            boolean focused = button.isFocused();
            button.setBackground(focused
                    ? new ShellUi.Surface().radius(-1f).fill(SH_ON).ring(0f, u(6), SH_RING)
                    : shGlass(-1f));
            icon.setColorFilter(focused ? SH_ON_INK : SH_INK, PorterDuff.Mode.SRC_IN);
        };
        restyle.run();
        shOnFocus(button, restyle, 1f);
        return button;
    }

    private static boolean isSeries(MovieRecord record) {
        if (record == null) return false;
        if ("series".equals(record.type) || record.shownSeason() > 0 || record.shownEpisode() > 0) return true;
        String title = record.title == null ? "" : record.title.toLowerCase(Locale.ROOT);
        return title.contains("сериал");
    }

    private static String displayTitle(MovieRecord record) {
        String title = record == null || record.title == null ? "" : record.title.trim();
        title = title.replaceAll("\\s*\\((мини-)?сериал[^)]*\\)", "").trim();
        return title.isEmpty() ? "Без названия" : title;
    }

    private static String formatDuration(long seconds) {
        long minutes = Math.max(0L, Math.round(seconds / 60.0));
        long h = minutes / 60;
        long m = minutes % 60;
        if (h > 0 && m > 0) return h + " ч " + m + " мин";
        if (h > 0) return h + " ч";
        return m + " мин";
    }

    private static float watchFraction(MovieRecord record) {
        if (record == null || record.durationSeconds <= 0 || record.positionSeconds <= 0) return 0f;
        return Math.max(0f, Math.min(1f, record.positionSeconds / (float) record.durationSeconds));
    }

    private View shProgress(float fraction, int width, int height, int track) {
        FrameLayout bar = new FrameLayout(this);
        bar.setBackground(new ShellUi.Surface().radius(height / 2f).fill(track));
        View fill = new View(this);
        fill.setBackground(shHot(height / 2f));
        bar.addView(fill, new FrameLayout.LayoutParams(
                Math.max(height, Math.round(width * fraction)), height));
        return bar;
    }

    /** Пилюля-бейдж: 40px в hero, 34px на постерах. */
    private TextView shBadge(String value, float heightCss, float textCss, int weight, float spacing,
                             Drawable background, int color) {
        TextView badge = shText(value, textCss, weight, color);
        badge.setLetterSpacing(spacing);
        badge.setGravity(Gravity.CENTER);
        badge.setPadding(u(heightCss * 0.45f), 0, u(heightCss * 0.45f), 0);
        badge.setBackground(background);
        badge.setHeight(u(heightCss));
        return badge;
    }

    private void rebuildHomeSectionNav() {
        // Главная теперь первая вкладка в единой полосе (rebuildTabButtons).
    }

    private LinearLayout.LayoutParams homeSectionChipParams() {
        LinearLayout.LayoutParams p = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        p.setMargins(0, 0, dp(8), 0);
        return p;
    }

    private View createHomeSectionChip(String label, String section) {
        ImageView homeIcon = shIcon(R.drawable.ic_v2_home, SH_INK);
        return shTabPill(label, activeTab == null, homeIcon, false,
                v -> selectHomeSection(section), null);
    }

    /**
     * Пилюля шапки макета: glass 64px, выбранная — белая; фокус добавляет кольцо 6px.
     * Крестик сессии виден только у выбранной пилюли или в фокусе, чтобы ряд совпадал с макетом.
     */
    private LinearLayout shTabPill(String title, boolean selected, ImageView lead, boolean avatar,
                                   View.OnClickListener click, View.OnClickListener closeClick) {
        int leadSize = avatar ? btn(42) : btn(24);
        LinearLayout pill = new LinearLayout(this);
        pill.setOrientation(LinearLayout.HORIZONTAL);
        pill.setGravity(Gravity.CENTER_VERTICAL);
        pill.setClipChildren(false);
        shFocusable(pill);
        pill.setContentDescription(title);
        pill.setOnClickListener(click);
        pill.setPadding(avatar ? btn(12) : btn(22), 0, closeClick == null ? btn(28) : btn(12), 0);
        pill.addView(lead, new LinearLayout.LayoutParams(leadSize, leadSize));

        TextView label = shText(title, phonePlayerSurface() ? 20 : 24, 600, SH_INK_SOFT);
        LinearLayout.LayoutParams labelLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        labelLp.leftMargin = btn(12);
        pill.addView(label, labelLp);

        final FrameLayout close;
        final ImageView closeIcon;
        if (closeClick != null) {
            close = new FrameLayout(this);
            shFocusable(close);
            close.setContentDescription("Закрыть " + title);
            close.setOnClickListener(closeClick);
            closeIcon = shIcon(R.drawable.ic_v2_x, SH_INK);
            close.addView(closeIcon, new FrameLayout.LayoutParams(btn(26), btn(26), Gravity.CENTER));
            int closeSize = phonePlayerSurface() ? btn(40) : btn(64);
            LinearLayout.LayoutParams closeLp = new LinearLayout.LayoutParams(closeSize, closeSize);
            closeLp.leftMargin = btn(8);
            pill.addView(close, closeLp);
        } else {
            close = null;
            closeIcon = null;
        }

        Runnable restyle = () -> {
            boolean focused = pill.hasFocus();
            boolean lit = selected || focused;
            ShellUi.Surface bg = lit ? new ShellUi.Surface().radius(-1f).fill(SH_ON) : shGlass(-1f);
            if (focused) bg.ring(0f, u(6), SH_RING);
            pill.setBackground(bg);
            label.setTextColor(lit ? SH_ON_INK : SH_INK_SOFT);
            if (!avatar) lead.setColorFilter(lit ? SH_ON_INK : SH_INK, PorterDuff.Mode.SRC_IN);
            if (close != null) {
                close.setVisibility(lit ? View.VISIBLE : View.GONE);
                boolean closeFocused = close.isFocused();
                close.setBackground(new ShellUi.Surface().radius(-1f).fill(closeFocused
                        ? SH_HOT[0] : ShellUi.alpha(lit ? SH_ON_INK : SH_INK, 0.10f)));
                closeIcon.setColorFilter(closeFocused ? Color.WHITE : (lit ? SH_ON_INK : SH_INK),
                        PorterDuff.Mode.SRC_IN);
            }
            invalidateShell();
        };
        restyle.run();
        // hasFocus() у пилюли обновляется уже после колбэка ребёнка — стилизуем следующим кадром.
        pill.setOnFocusChangeListener((v, focused) -> pill.post(restyle));
        if (close != null) close.setOnFocusChangeListener((v, focused) -> pill.post(restyle));
        if (close != null) {
            // The pill is focusable, so DPAD search never enters the child. Right from the
            // tab lands on the close control; left returns to the tab.
            pill.setOnKeyListener((v, keyCode, event) -> {
                if (event.getAction() != KeyEvent.ACTION_DOWN || keyCode != KeyEvent.KEYCODE_DPAD_RIGHT) {
                    return false;
                }
                close.setVisibility(View.VISIBLE);
                close.requestFocus();
                return true;
            });
            close.setOnKeyListener((v, keyCode, event) -> {
                if (event.getAction() != KeyEvent.ACTION_DOWN || keyCode != KeyEvent.KEYCODE_DPAD_LEFT) {
                    return false;
                }
                pill.requestFocus();
                return true;
            });
        }
        return pill;
    }

    private ImageView shAvatar(MovieRecord record) {
        ShellUi.FocalImageView image = new ShellUi.FocalImageView(this);
        image.setFocus(0.5f, 0.28f);
        image.setBackground(new ShellUi.Surface().radius(-1f).fill(ShellUi.alpha(SH_INK, 0.14f)));
        image.setClipToOutline(true);
        image.setImportantForAccessibility(View.IMPORTANT_FOR_ACCESSIBILITY_NO);
        loadImage(record.posterUrl, record.sourceUrl, image);
        return image;
    }

    private void selectHomeSection(String section) {
        if (section == null || section.isEmpty()) section = HOME_SECTION_SEARCH;
        homeSection = section;
        if (activeTab != null) {
            showSearch();
            return;
        }
        applyHomeSectionVisibility();
        rebuildHomeSectionNav();
        if (HOME_SECTION_SEARCH.equals(homeSection) && queryInput != null) {
            queryInput.requestFocus();
        }
    }

    private void applyHomeSectionVisibility() {
        if (searchSectionBlock != null) searchSectionBlock.setVisibility(View.VISIBLE);
        boolean showHistory = isHomeHistoryEnabled();
        boolean showFavorites = isHomeFavoritesEnabled();
        boolean hasContinue = hasContinueMovies();
        if (continueSectionBlock != null) {
            continueSectionBlock.setVisibility(View.VISIBLE);
        }
        if (recentsSectionBlock != null) {
            recentsSectionBlock.setVisibility(showHistory ? View.VISIBLE : View.GONE);
        }
        if (favoritesSectionBlock != null) {
            favoritesSectionBlock.setVisibility(showFavorites ? View.VISIBLE : View.GONE);
        }
        if (homeHeroTitle != null) {
            homeHeroTitle.setText(hasContinue ? "Продолжить просмотр" : "Начать просмотр");
        }
    }

    private boolean hasContinueMovies() {
        if (store == null) return false;
        for (MovieRecord record : store.recents()) {
            if (hasWatchProgress(record)) return true;
        }
        return false;
    }

    private static boolean hasWatchProgress(MovieRecord record) {
        if (record == null) return false;
        if (record.positionSeconds > 0 || record.shownSeason() > 0 || record.shownEpisode() > 0) return true;
        return !record.shownTranslation().isEmpty();
    }

    private void refreshHome() {
        View focus = getCurrentFocus();
        boolean refocusHero = focus == null || (continueList != null && isInside(focus, continueList))
                || (recentList != null && isInside(focus, recentList))
                || (favoritesList != null && isInside(focus, favoritesList));
        renderContinue();
        renderRecents();
        renderFavorites();
        applyHomeSectionVisibility();
        refreshSchedule();
        if (refocusHero && activeTab == null && !shellOverlayOpen() && heroFocusTarget != null) {
            heroFocusTarget.requestFocus();
        }
    }

    private MovieRecord continueRecord() {
        for (MovieRecord record : store.recents()) {
            if (hasWatchProgress(record)) return record;
        }
        return null;
    }

    private void renderContinue() {
        if (continueList == null) return;
        continueList.removeAllViews();
        heroFocusTarget = null;
        heroFavoriteButton = null;
        MovieRecord hero = continueRecord();
        continueList.addView(hero == null ? emptyHero() : continueHeroCard(hero), new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
    }

    private void renderFavorites() {
        if (favoritesList == null) return;
        favoritesList.removeAllViews();
        List<MovieRecord> favorites = store.favorites();
        if (favoritesCountLabel != null) favoritesCountLabel.setText(String.valueOf(favorites.size()));
        if (favorites.isEmpty()) {
            favoritesList.addView(emptyState("Отметь фильм сердечком — он появится на этой полке."),
                    new LinearLayout.LayoutParams(u(640), ViewGroup.LayoutParams.WRAP_CONTENT));
            return;
        }
        for (MovieRecord record : favorites) favoritesList.addView(favoritePosterCard(record));
    }

    /** Колонка «Недавние» без фильма из hero — как в макете («Все 5», показаны 4 других). */
    private void renderRecents() {
        if (recentList == null) return;
        recentList.removeAllViews();
        List<MovieRecord> recents = store.recents();
        if (recentsAllLabel != null) recentsAllLabel.setText("Все " + recents.size());
        MovieRecord hero = continueRecord();
        int n = 0;
        for (MovieRecord record : recents) {
            if (hero != null && hero.key != null && hero.key.equals(record.key)) continue;
            recentList.addView(recentRow(record, n == 0));
            if (++n >= 12) break;
        }
        if (n == 0) {
            View empty = emptyState(recents.isEmpty() ? "История пуста." : "Других фильмов пока нет.");
            LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
            lp.topMargin = u(16);
            recentList.addView(empty, lp);
        }
    }

    /** «Все N ›» над колонкой «Недавних»: в покое — подпись макета, в фокусе — белая пилюля. */
    private View recentsAllPill() {
        LinearLayout pill = new LinearLayout(this);
        pill.setOrientation(LinearLayout.HORIZONTAL);
        pill.setGravity(Gravity.CENTER_VERTICAL);
        pill.setPadding(u(16), 0, u(12), 0);
        pill.setClipChildren(false);
        shFocusable(pill);
        pill.setContentDescription("Все недавние");
        TextView label = shText("Все", 22, 600, SH_MUTE);
        recentsAllLabel = label;
        pill.addView(label);
        ImageView chevron = shIcon(R.drawable.ic_v2_chevron_right, SH_MUTE);
        LinearLayout.LayoutParams chevronLp = new LinearLayout.LayoutParams(u(20), u(20));
        chevronLp.leftMargin = u(4);
        pill.addView(chevron, chevronLp);
        Runnable restyle = () -> {
            boolean focused = pill.isFocused();
            pill.setBackground(focused
                    ? new ShellUi.Surface().radius(-1f).fill(SH_ON).ring(0f, u(5), SH_RING)
                    : null);
            int ink = focused ? SH_ON_INK : SH_MUTE;
            label.setTextColor(ink);
            chevron.setColorFilter(ink, PorterDuff.Mode.SRC_IN);
        };
        restyle.run();
        shOnFocus(pill, restyle, 1f);
        pill.setOnClickListener(v -> showRecentsPage());
        recentsAllButton = pill;
        return pill;
    }

    private boolean shellOverlayOpen() {
        return settingsOverlay != null || recentsOverlay != null;
    }

    /** Все недавние — страница оболочки поверх главной: шапка как у настроек и сетка карточек в 3 колонки. */
    private void showRecentsPage() {
        dismissRecentsPage();
        List<MovieRecord> recents = store.recents();
        FrameLayout root = new FrameLayout(this);
        root.setBackground(shellBackdrop(false));
        root.setClickable(true);
        root.setClipChildren(false);

        LinearLayout top = new LinearLayout(this);
        top.setOrientation(LinearLayout.HORIZONTAL);
        top.setGravity(Gravity.CENTER_VERTICAL);
        top.setClipChildren(false);
        FrameLayout back = shCircleButton(R.drawable.ic_v2_arrow_left, btn(64), btn(28));
        back.setContentDescription("Назад на главную");
        back.setOnClickListener(v -> closeRecentsPage(true));
        top.addView(back, new LinearLayout.LayoutParams(btn(64), btn(64)));
        TextView title = shDisplay("Недавние", phonePlayerSurface() ? 30 : 58, 800, SH_INK);
        title.setLetterSpacing(-0.03f);
        LinearLayout.LayoutParams titleLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        titleLp.leftMargin = u(24);
        top.addView(title, titleLp);
        TextView count = shText(String.valueOf(recents.size()), 24, 700, SH_INK);
        count.setGravity(Gravity.CENTER);
        count.setPadding(u(14), 0, u(14), 0);
        count.setBackground(new ShellUi.Surface().radius(-1f).fill(ShellUi.alpha(SH_INK, 0.14f)));
        LinearLayout.LayoutParams countLp = new LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, u(40));
        countLp.leftMargin = u(18);
        top.addView(count, countLp);
        FrameLayout.LayoutParams topLp = new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, phonePlayerSurface() ? u(56) : u(84));
        topLp.leftMargin = shellSide();
        topLp.rightMargin = shellSide();
        topLp.topMargin = phonePlayerSurface() ? u(12) : u(44);
        root.addView(top, topLp);

        ScrollView scroll = new ScrollView(this);
        scroll.setVerticalScrollBarEnabled(false);
        scroll.setOverScrollMode(View.OVER_SCROLL_NEVER);
        scroll.setClipToPadding(false);
        scroll.setFocusable(false);
        scroll.setDescendantFocusability(ViewGroup.FOCUS_AFTER_DESCENDANTS);
        scroll.setPadding(shellSide(), phonePlayerSurface() ? u(8) : u(8),
                shellSide(), phonePlayerSurface() ? u(24) : u(72));
        LinearLayout list = new LinearLayout(this);
        list.setOrientation(LinearLayout.VERTICAL);
        scroll.addView(list, new ScrollView.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));
        int columns = phonePortraitUi() ? 1 : (phoneLandscapeUi() ? 2 : 3);
        View first = null;
        LinearLayout row = null;
        for (int i = 0; i < recents.size(); i++) {
            if (i % columns == 0) {
                row = new LinearLayout(this);
                row.setOrientation(LinearLayout.HORIZONTAL);
                LinearLayout.LayoutParams rowLp = new LinearLayout.LayoutParams(
                        ViewGroup.LayoutParams.MATCH_PARENT, u(108));
                if (i > 0) rowLp.topMargin = u(16 * densityScale());
                list.addView(row, rowLp);
            }
            MovieRecord record = recents.get(i);
            View card = recentRow(record, false);
            card.setOnClickListener(v -> {
                closeRecentsPage(false);
                openRecord(record);
            });
            LinearLayout.LayoutParams cardLp = new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.MATCH_PARENT, 1f);
            if (i % columns > 0) cardLp.leftMargin = u(24);
            row.addView(card, cardLp);
            if (first == null) first = card;
        }
        int rest = recents.size() % columns;
        if (row != null && rest > 0) {
            for (int i = rest; i < columns; i++) {
                LinearLayout.LayoutParams spacerLp = new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.MATCH_PARENT, 1f);
                spacerLp.leftMargin = u(24);
                row.addView(new View(this), spacerLp);
            }
        }
        if (recents.isEmpty()) {
            list.addView(emptyState("История пуста. Открой фильм — он появится здесь."),
                    new LinearLayout.LayoutParams(
                            phonePlayerSurface() ? ViewGroup.LayoutParams.MATCH_PARENT : u(640),
                            ViewGroup.LayoutParams.WRAP_CONTENT));
        }
        FrameLayout.LayoutParams scrollLp = new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT);
        scrollLp.topMargin = phonePlayerSurface() ? u(80) : u(160);
        root.addView(scroll, scrollLp);

        recentsOverlay = root;
        ViewGroup host = shellRoot != null ? shellRoot : appRoot;
        if (appRoot != null && host != appRoot) appRoot.setDescendantFocusability(ViewGroup.FOCUS_BLOCK_DESCENDANTS);
        host.addView(root, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        View current = getCurrentFocus();
        if (current != null) current.clearFocus();
        focusShell(first != null ? first : back);
    }

    private void dismissRecentsPage() {
        if (recentsOverlay == null) return;
        ViewGroup parent = (ViewGroup) recentsOverlay.getParent();
        if (parent != null) parent.removeView(recentsOverlay);
        recentsOverlay = null;
        if (appRoot != null && settingsOverlay == null) {
            appRoot.setDescendantFocusability(ViewGroup.FOCUS_BEFORE_DESCENDANTS);
        }
    }

    private void closeRecentsPage(boolean refocusAll) {
        dismissRecentsPage();
        if (refocusAll) focusShell(recentsAllButton);
    }

    /** Фокус с пульта и после касания: иначе requestFocus молча не срабатывает в touch mode. */
    private void focusShell(View view) {
        if (view == null) return;
        view.setFocusableInTouchMode(true);
        view.post(view::requestFocus);
    }

    private View emptyState(String message) {
        LinearLayout card = new LinearLayout(this);
        card.setOrientation(LinearLayout.VERTICAL);
        card.setGravity(Gravity.CENTER_VERTICAL);
        card.setPadding(u(28), u(22), u(28), u(22));
        card.setBackground(shGlass(u(26)));
        card.addView(shText("Пока пусто", 25, 700, SH_INK));
        TextView body = shText(message, 21, 400, SH_MUTE);
        body.setSingleLine(false);
        body.setMaxLines(3);
        body.setPadding(0, u(6), 0, 0);
        card.addView(body);
        return card;
    }

    private String watchTimeLabel(MovieRecord record) {
        if (record == null || record.positionSeconds <= 0) return "";
        if (record.durationSeconds > 0) {
            return MovieRecord.formatTime(record.positionSeconds) + " / "
                    + MovieRecord.formatTime(record.durationSeconds);
        }
        return MovieRecord.formatTime(record.positionSeconds);
    }


    /** Hero «Продолжить» 1110×514: кадр с CSS-фильтром, два оверлея, бейджи, Medeo 92, прогресс, действия. */
    private View continueHeroCard(MovieRecord record) {
        FrameLayout card = heroShell();
        FrameLayout art = (FrameLayout) card.getChildAt(0);

        ShellUi.FocalImageView image = new ShellUi.FocalImageView(this);
        image.setFocus(0.5f, 0.28f);
        image.setColorFilter(new ColorMatrixColorFilter(ShellUi.cssFilter(1.35f, 1.05f, -8f)));
        image.setImportantForAccessibility(View.IMPORTANT_FOR_ACCESSIBILITY_NO);
        art.addView(image, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        loadImage(heroImageUrl(record.posterUrl), record.sourceUrl, image);

        View sideShade = new View(this);
        sideShade.setBackground(new ShellUi.Surface().radius(0f).gradient(90f,
                new int[]{0xF21A0A3C, 0xC7280E50, 0x263C145A, 0x003C145A},
                new float[]{0f, 0.34f, 0.62f, 0.80f}));
        art.addView(sideShade, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        View bottomShade = new View(this);
        bottomShade.setBackground(new ShellUi.Surface().radius(0f).gradient(0f,
                new int[]{0xD9140830, 0x00140830}, new float[]{0f, 0.45f}));
        art.addView(bottomShade, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));

        LinearLayout in = heroContent(card);
        boolean series = isSeries(record);
        LinearLayout badges = new LinearLayout(this);
        badges.setOrientation(LinearLayout.HORIZONTAL);
        badges.addView(shBadge(series ? "Сериал" : "Фильм", 40, 19, 600, 0.02f,
                new ShellUi.Surface().radius(-1f).fill(ShellUi.alpha(0xFFFFFF, 0.16f)), Color.WHITE));
        in.addView(badges);
        addHeroTitle(in, displayTitle(record));
        Log.i("SidiHome", "hero title=" + displayTitle(record)
                + " badge=" + (series ? "Сериал" : "Фильм")
                + " orangeContinue=false"
                + " season=" + record.shownSeasonEpisode());

        List<String> meta = new ArrayList<>();
        if (record.year != null && !record.year.trim().isEmpty()) meta.add(record.year.trim());
        if (series) {
            String episode = record.shownSeasonEpisode();
            meta.add(episode.isEmpty() ? "Сериал" : episode);
        } else if (record.durationSeconds > 0) {
            meta.add(formatDuration(record.durationSeconds));
        }
        String voice = record.shownTranslation();
        if (!voice.isEmpty()) meta.add(voice);
        if (!meta.isEmpty()) {
            TextView metaLine = shText("", phonePlayerSurface() ? 15 : 26, 400, ShellUi.alpha(0xFFFFFF, 0.8f));
            metaLine.setText(bulletLine(meta, ShellUi.alpha(0xFFFFFF, 0.4f), metaLine.getPaint()));
            if (phonePlayerSurface()) {
                metaLine.setSingleLine(false);
                metaLine.setMaxLines(2);
                metaLine.setEllipsize(TextUtils.TruncateAt.END);
            }
            LinearLayout.LayoutParams metaLp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
            metaLp.topMargin = phonePlayerSurface() ? u(8) : u(18);
            in.addView(metaLine, metaLp);
        }

        String left = remainingLabel(record);
        float fraction = watchFraction(record);
        if (left.isEmpty() && record.positionSeconds > 0) {
            left = "Остановились на " + MovieRecord.formatTime(record.positionSeconds);
        }
        if (left != null) {
            LinearLayout progress = new LinearLayout(this);
            progress.setOrientation(LinearLayout.HORIZONTAL);
            progress.setGravity(Gravity.CENTER_VERTICAL);
            if (fraction > 0f) {
                int barW = phonePlayerSurface() ? u(phoneLandscapeUi() ? 140 : 160) : u(380);
                progress.addView(shProgress(fraction, barW, phonePlayerSurface() ? u(6) : u(8),
                                ShellUi.alpha(0xFFFFFF, 0.18f)),
                        new LinearLayout.LayoutParams(barW, phonePlayerSurface() ? u(6) : u(8)));
            }
            TextView leftLabel = shText(left, phonePlayerSurface() ? 16 : 23, 600, ShellUi.alpha(0xFFFFFF, 0.85f));
            if (phonePlayerSurface()) {
                leftLabel.setSingleLine(false);
                leftLabel.setMaxLines(2);
            }
            LinearLayout.LayoutParams leftLp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
            if (fraction > 0f) leftLp.leftMargin = u(18);
            progress.addView(leftLabel, leftLp);
            LinearLayout.LayoutParams progressLp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
            progressLp.topMargin = phonePlayerSurface() ? u(10) : u(28);
            in.addView(progress, progressLp);
        }

        LinearLayout actions = heroActions(in);
        View cta = heroCta(R.drawable.ic_v2_play, "Продолжить", v -> openRecord(record));
        actions.addView(cta, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, phonePlayerSurface() ? btn(52) : btn(78)));
        heroFocusTarget = cta;

        FrameLayout heart = heroRoundButton(R.drawable.ic_v2_heart,
                record.favorite ? 0xFFFF4B91 : ShellUi.alpha(0xFFFFFF, 0.72f), 30,
                record.favorite ? "Убрать из «Хочу посмотреть»" : "Хочу посмотреть");
        heart.setOnClickListener(v -> {
            record.favorite = !record.favorite;
            store.update(record);
            refreshHome();
            refreshPlayerToolbars();
            if (heroFavoriteButton != null) heroFavoriteButton.requestFocus();
        });
        heroFavoriteButton = heart;
        int heroRound = phonePlayerSurface() ? btn(52) : btn(76);
        LinearLayout.LayoutParams heartLp = new LinearLayout.LayoutParams(heroRound, heroRound);
        heartLp.leftMargin = phonePlayerSurface() ? u(8) : u(16);
        actions.addView(heart, heartLp);

        FrameLayout restart = heroRoundButton(R.drawable.ic_v2_restart, Color.WHITE, 28, "Смотреть сначала");
        restart.setOnClickListener(v -> restartRecord(record));
        LinearLayout.LayoutParams restartLp = new LinearLayout.LayoutParams(heroRound, heroRound);
        restartLp.leftMargin = phonePlayerSurface() ? u(8) : u(16);
        actions.addView(restart, restartLp);
        return card;
    }

    /** Пустой hero: тот же блок макета, вместо кадра — фирменный градиент и путь к поиску. */
    private View emptyHero() {
        FrameLayout card = heroShell();
        FrameLayout art = (FrameLayout) card.getChildAt(0);
        art.setBackground(new ShellUi.Surface().radius(u(36)).gradient(135f,
                shellDay ? 0xFF6A4CF0 : 0xFF3A2380, shellDay ? 0xFFE0307A : 0xFF7A1F63));
        LinearLayout in = heroContent(card);
        in.addView(shBadge("Начать".toUpperCase(Locale.ROOT), 40, 19, 700, 0.06f, shHot(-1f), Color.WHITE));
        addHeroTitle(in, "Что посмотрим?");
        TextView hint = shText("Найди фильм или вставь ссылку — продолжение появится здесь.",
                26, 400, ShellUi.alpha(0xFFFFFF, 0.8f));
        hint.setSingleLine(false);
        hint.setMaxLines(2);
        LinearLayout.LayoutParams hintLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        hintLp.topMargin = u(18);
        in.addView(hint, hintLp);
        LinearLayout actions = heroActions(in);
        View cta = heroCta(R.drawable.ic_v2_search, "Найти фильм", v -> {
            if (queryInput != null) queryInput.requestFocus();
        });
        actions.addView(cta, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, phonePlayerSurface() ? btn(52) : btn(78)));
        heroFocusTarget = cta;
        return card;
    }

    /** Внешняя рамка hero: свечение 0 40 100 фиолетовым и внутренний слой с обрезкой по радиусу 36. */
    private FrameLayout heroShell() {
        FrameLayout card = new FrameLayout(this);
        card.setClipChildren(false);
        card.setBackground(new ShellUi.Surface().radius(u(36)).fill(0xFF1A1240)
                .glow(ShellUi.alpha(0x7A5CFF, 0.38f), u(100), u(40)));
        FrameLayout art = new FrameLayout(this);
        art.setBackground(new ShellUi.Surface().radius(u(36)).fill(0xFF1A1240));
        art.setClipToOutline(true);
        art.setForeground(new ShellUi.Surface().radius(u(36)).stroke(ShellUi.alpha(0xFFFFFF, 0.12f), hair()));
        card.addView(art, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        return card;
    }

    private LinearLayout heroContent(FrameLayout card) {
        LinearLayout in = new LinearLayout(this);
        in.setOrientation(LinearLayout.VERTICAL);
        in.setClipChildren(false);
        int heroInner = phonePlayerSurface()
                ? Math.max(u(180), (screenWidthPx > 0 ? screenWidthPx
                : getResources().getDisplayMetrics().widthPixels) - shellSide() * 2 - u(28))
                : u(720);
        FrameLayout.LayoutParams lp = new FrameLayout.LayoutParams(
                phonePlayerSurface() ? ViewGroup.LayoutParams.MATCH_PARENT : heroInner,
                ViewGroup.LayoutParams.WRAP_CONTENT);
        lp.leftMargin = phonePlayerSurface() ? u(14) : u(56);
        lp.topMargin = phonePlayerSurface() ? u(12) : u(56);
        if (phonePlayerSurface()) lp.rightMargin = u(14);
        card.addView(in, lp);
        return in;
    }

    private LinearLayout heroActions(LinearLayout in) {
        LinearLayout actions = new LinearLayout(this);
        actions.setOrientation(LinearLayout.HORIZONTAL);
        actions.setGravity(Gravity.CENTER_VERTICAL);
        actions.setClipChildren(false);
        LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        lp.topMargin = phonePlayerSurface() ? u(12) : u(34);
        in.addView(actions, lp);
        return actions;
    }

    /**
     * Medeo 800, line-height .98: 92px в одну строку, длинные названия — меньше или в две строки.
     * Строка CSS ниже глифов шрифта, поэтому разницу отдаём отрицательными полями, а не обрезкой.
     */
    private void addHeroTitle(LinearLayout in, String value) {
        float titleCss = phonePlayerSurface() ? 32f : 92f;
        TextView title = shDisplay(value, titleCss, 800, Color.WHITE);
        title.setLetterSpacing(-0.035f);
        float maxWidth = phonePlayerSurface()
                ? Math.max(u(140), (phoneLandscapeUi()
                ? Math.round((screenWidthPx > 0 ? screenWidthPx
                : getResources().getDisplayMetrics().widthPixels) * 0.52f)
                : (screenWidthPx > 0 ? screenWidthPx
                : getResources().getDisplayMetrics().widthPixels)) - shellSide() * 2 - u(36))
                : u(700);
        float css = titleCss;
        float minCss = phonePlayerSurface() ? 22f : 64f;
        TextPaint probe = new TextPaint(title.getPaint());
        for (; css > minCss; css -= 2f) {
            probe.setTextSize(textPx(css));
            if (probe.measureText(value) <= maxWidth) break;
        }
        probe.setTextSize(textPx(css));
        boolean twoLines = probe.measureText(value) > maxWidth;
        if (twoLines) css = phonePlayerSurface() ? 24f : 60f;
        title.setTypeface(ShellUi.font(this, ShellUi.MEDEO, 800, css));
        title.setTextSize(TypedValue.COMPLEX_UNIT_PX, textPx(css));
        Paint.FontMetrics fm = title.getPaint().getFontMetrics();
        float glyphs = fm.descent - fm.ascent;
        float line = textPx(css) * 0.98f;
        if (twoLines) {
            title.setSingleLine(false);
            title.setMaxLines(2);
            title.setLineSpacing(line - glyphs, 1f);
        }
        int half = Math.round((line - glyphs) / 2f);
        LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        lp.topMargin = u(26) + half;
        lp.bottomMargin = half;
        in.addView(title, lp);
    }

    private CharSequence bulletLine(List<String> parts, int bulletColor, Paint paint) {
        float space = Math.max(1f, paint.measureText(" "));
        int pad = Math.max(1, Math.round(u(12) / space));
        StringBuilder gap = new StringBuilder();
        for (int i = 0; i < pad; i++) gap.append(' ');
        SpannableStringBuilder out = new SpannableStringBuilder();
        for (int i = 0; i < parts.size(); i++) {
            if (i > 0) {
                out.append(gap);
                int start = out.length();
                out.append('•');
                out.setSpan(new ForegroundColorSpan(bulletColor), start, out.length(), Spanned.SPAN_EXCLUSIVE_EXCLUSIVE);
                out.append(gap);
            }
            out.append(parts.get(i));
        }
        return out;
    }

    private View heroCta(int iconRes, String label, View.OnClickListener click) {
        LinearLayout cta = new LinearLayout(this);
        cta.setOrientation(LinearLayout.HORIZONTAL);
        cta.setGravity(Gravity.CENTER_VERTICAL);
        cta.setClipChildren(false);
        shFocusable(cta);
        cta.setContentDescription(label);
        cta.setPadding(phonePlayerSurface() ? btn(16) : btn(36), 0,
                phonePlayerSurface() ? btn(18) : btn(44), 0);
        cta.addView(shIcon(iconRes, 0xFF140F2E), new LinearLayout.LayoutParams(btn(26), btn(26)));
        TextView text = shText(label, phonePlayerSurface() ? 18 : 27, 700, 0xFF140F2E);
        LinearLayout.LayoutParams textLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        textLp.leftMargin = btn(14);
        cta.addView(text, textLp);
        Runnable restyle = () -> {
            ShellUi.Surface bg = new ShellUi.Surface().radius(-1f);
            if (cta.isFocused()) {
                bg.fill(Color.WHITE).ring(0f, u(6), ShellUi.alpha(0xFFFFFF, 0.22f))
                        .glow(ShellUi.alpha(SH_HOT[0], 0.55f), u(50), u(18));
            } else {
                bg.fill(ShellUi.alpha(0xFFFFFF, 0.9f));
            }
            cta.setBackground(bg);
        };
        restyle.run();
        shOnFocus(cta, restyle, 1f);
        cta.setOnClickListener(click);
        // The window starts in touch mode after launch, so requestFocus() is ignored; the first
        // remote key then lands on the default-focus view instead of the first header pill.
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) cta.setFocusedByDefault(true);
        return cta;
    }

    private FrameLayout heroRoundButton(int iconRes, int iconColor, float iconCss, String description) {
        FrameLayout button = new FrameLayout(this);
        shFocusable(button);
        button.setClipChildren(false);
        button.setContentDescription(description);
        ImageView icon = shIcon(iconRes, iconColor);
        button.addView(icon, new FrameLayout.LayoutParams(btn(iconCss), btn(iconCss), Gravity.CENTER));
        Runnable restyle = () -> {
            boolean focused = button.isFocused();
            ShellUi.Surface bg = new ShellUi.Surface().radius(-1f)
                    .fill(focused ? Color.WHITE : ShellUi.alpha(0xFFFFFF, 0.16f));
            if (focused) {
                bg.ring(0f, u(6), ShellUi.alpha(0xFFFFFF, 0.22f))
                        .glow(ShellUi.alpha(SH_HOT[0], 0.55f), u(50), u(18));
            }
            button.setBackground(bg);
            boolean plain = (iconColor & 0x00FFFFFF) == 0x00FFFFFF;
            icon.setColorFilter(focused && plain ? 0xFF140F2E : iconColor, PorterDuff.Mode.SRC_IN);
        };
        restyle.run();
        shOnFocus(button, restyle, 1f);
        return button;
    }

    /** «Смотреть сначала»: сбрасываем позицию и перезапускаем открытую вкладку плеера. */
    private void restartRecord(MovieRecord record) {
        record.positionSeconds = 0;
        store.update(record);
        BrowserTab tab = findTab(record.key);
        openRecord(record);
        if (tab != null && tab.webView != null) {
            tab.playerIsolated = false;
            tab.playerReady = false;
            tab.playbackResourceSeen = false;
            showPlayerShield(tab, "Загружаем плеер…");
            showPlayerLoading(tab);
            tab.webView.reload();
        }
    }

    /** Для hero берём крупную версию постера: 600×900 у avatars.mds, film_big у старых ссылок. */
    private String heroImageUrl(String posterUrl) {
        if (posterUrl == null) return "";
        String value = posterUrl.trim();
        if (value.contains("avatars.mds.yandex.net")) {
            return value.replaceFirst("/(\\d+x\\d*|x\\d+|orig|small|big)/?$", "/600x900");
        }
        java.util.regex.Matcher iphone = java.util.regex.Pattern.compile("iphone\\d+_(\\d+)\\.jpg").matcher(value);
        if (iphone.find()) return "https://st.kp.yandex.net/images/film_big/" + iphone.group(1) + ".jpg";
        return value;
    }

    /** Карточка «Недавних» 108px: glass, постер 56×84, название, мета, прогресс, тег «Сериал». */
    private View recentRow(MovieRecord record, boolean first) {
        LinearLayout row = new LinearLayout(this);
        row.setOrientation(LinearLayout.HORIZONTAL);
        row.setGravity(Gravity.CENTER_VERTICAL);
        row.setPadding(u(14), 0, u(20), 0);
        shFocusable(row);
        row.setFocusableInTouchMode(true);
        row.setDescendantFocusability(ViewGroup.FOCUS_BLOCK_DESCENDANTS);
        row.setContentDescription(displayTitle(record));
        row.setOnClickListener(v -> openRecord(record));
        row.setOnKeyListener((v, keyCode, event) -> {
            if (keyCode != KeyEvent.KEYCODE_DPAD_CENTER && keyCode != KeyEvent.KEYCODE_ENTER
                    && keyCode != KeyEvent.KEYCODE_NUMPAD_ENTER && keyCode != KeyEvent.KEYCODE_BUTTON_A) {
                return false;
            }
            if (event.getAction() == KeyEvent.ACTION_DOWN) return true;
            if (event.getAction() != KeyEvent.ACTION_UP) return false;
            v.performClick();
            return true;
        });

        row.addView(posterBox(record, u(12)), new LinearLayout.LayoutParams(u(56), u(84)));

        LinearLayout info = new LinearLayout(this);
        info.setOrientation(LinearLayout.VERTICAL);
        TextView name = shText(displayTitle(record), 27, 700, SH_INK);
        info.addView(name);
        TextView meta = shText(recentMeta(record), 21, 400, SH_MUTE);
        LinearLayout.LayoutParams metaLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        metaLp.topMargin = u(3);
        info.addView(meta, metaLp);
        float fraction = watchFraction(record);
        if (fraction > 0f) {
            LinearLayout.LayoutParams barLp = new LinearLayout.LayoutParams(u(250), u(5));
            barLp.topMargin = u(9);
            info.addView(shProgress(fraction, u(250), u(5), ShellUi.alpha(SH_INK, 0.14f)), barLp);
        }
        LinearLayout.LayoutParams infoLp = new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f);
        infoLp.leftMargin = u(20);
        row.addView(info, infoLp);

        TextView tag = shText(isSeries(record) ? "Сериал" : "Фильм", 18, 700, 0xFF7FE3FF);
        Log.i("SidiHome", "recent title=" + displayTitle(record)
                + " badge=" + tag.getText()
                + " meta=" + recentMeta(record));
        tag.setGravity(Gravity.CENTER);
        tag.setPadding(u(14), 0, u(14), 0);
        LinearLayout.LayoutParams tagLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, u(36));
        tagLp.leftMargin = u(12);
        row.addView(tag, tagLp);
        final TextView seriesTag = tag;
        Runnable restyle = () -> {
            boolean focused = row.isFocused();
            // Колонка в ScrollView режет всё за краем карточки, поэтому фокус — только заливка.
            row.setBackground(focused
                    ? new ShellUi.Surface().radius(u(26)).fill(SH_ON)
                    : shGlass(u(26)));
            name.setTextColor(focused ? SH_ON_INK : SH_INK);
            meta.setTextColor(focused ? SH_ON_SUB : SH_MUTE);
            if (seriesTag != null) {
                boolean darkTag = focused == shellDay;
                seriesTag.setTextColor(darkTag ? 0xFF7FE3FF : 0xFF0A7FA8);
                seriesTag.setBackground(new ShellUi.Surface().radius(-1f)
                        .fill(ShellUi.alpha(0x28C8FF, darkTag ? 0.18f : 0.22f)));
            }
        };
        restyle.run();
        shOnFocus(row, restyle, 1f);

        LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, u(108));
        lp.topMargin = first ? u(16) : u(12 * densityScale());
        row.setLayoutParams(lp);
        return row;
    }

    private String remainingLabel(MovieRecord record) {
        if (record == null || record.positionSeconds <= 0 || record.durationSeconds <= record.positionSeconds) {
            return "";
        }
        return "Осталось " + formatDuration(Math.max(60L, record.durationSeconds - record.positionSeconds));
    }

    private String recentMeta(MovieRecord record) {
        String base;
        if (isSeries(record)) {
            StringBuilder out = new StringBuilder();
            int season = record.shownSeason();
            int episode = record.shownEpisode();
            if (season > 0) out.append("С").append(season);
            if (episode > 0) {
                if (out.length() > 0) out.append(" · ");
                out.append("Серия ").append(episode);
            }
            if (out.length() > 0) {
                if (record.year != null && !record.year.trim().isEmpty()) {
                    base = record.year.trim() + " · " + record.shownSeasonEpisode();
                } else {
                    base = out.toString();
                }
            } else {
                base = record.year == null || record.year.trim().isEmpty() ? "Сериал" : "Сериал · " + record.year.trim();
            }
        } else {
            base = record.year == null || record.year.trim().isEmpty() ? "Фильм" : "Фильм · " + record.year.trim();
        }
        String left = remainingLabel(record);
        return left.isEmpty() ? base : base + " · " + left;
    }

    /** Постер полки 200×300, радиус 24, тень 0 18 40; фокус — 1.06, белое кольцо и розовое свечение. */
    private View favoritePosterCard(MovieRecord record) {
        FrameLayout card = new FrameLayout(this);
        shFocusable(card);
        card.setClipChildren(false);
        card.setContentDescription(displayTitle(record));
        card.setOnClickListener(v -> openRecord(record));
        card.addView(posterBox(record, u(24)), new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        TextView badge = shBadge(isSeries(record) ? "Сериал" : "Фильм", 34, 16, 600, 0.02f,
                new ShellUi.Surface().radius(-1f).fill(ShellUi.alpha(0x0C0820, 0.62f)), Color.WHITE);
        FrameLayout.LayoutParams badgeLp = new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, u(34), Gravity.TOP | Gravity.START);
        badgeLp.leftMargin = u(12);
        badgeLp.topMargin = u(12);
        card.addView(badge, badgeLp);
        Runnable restyle = () -> {
            ShellUi.Surface bg = new ShellUi.Surface().radius(u(24)).fill(0xFF1A1240);
            if (card.isFocused()) {
                bg.ring(0f, u(5), Color.WHITE).glow(ShellUi.alpha(SH_HOT[0], 0.5f), u(50), u(18));
            } else {
                bg.glow(ShellUi.alpha(0x000000, shellDay ? 0.22f : 0.45f), u(40), u(18));
            }
            card.setBackground(bg);
        };
        restyle.run();
        shOnFocus(card, restyle, 1.06f);
        LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(u(200), u(300));
        lp.rightMargin = u(28 * densityScale());
        card.setLayoutParams(lp);
        return card;
    }

    /** Постер с обрезкой по радиусу: пока картинка грузится — фиолетовый градиент и буква. */
    private FrameLayout posterBox(MovieRecord record, float radius) {
        FrameLayout frame = new FrameLayout(this);
        frame.setBackground(new ShellUi.Surface().radius(radius).gradient(160f, 0xFF2C2266, 0xFF140F33));
        frame.setClipToOutline(true);
        String title = displayTitle(record);
        String initial = title.substring(0, 1).toUpperCase(Locale.ROOT);
        TextView placeholder = shDisplay(initial, 34, 800, ShellUi.alpha(0xFFFFFF, 0.35f));
        placeholder.setGravity(Gravity.CENTER);
        frame.addView(placeholder, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        ShellUi.FocalImageView image = new ShellUi.FocalImageView(this);
        image.setImportantForAccessibility(View.IMPORTANT_FOR_ACCESSIBILITY_NO);
        frame.addView(image, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        loadImage(record.posterUrl, record.sourceUrl, image);
        return frame;
    }

    private void startSearch() {
        if (!HOME_SECTION_SEARCH.equals(homeSection)) {
            homeSection = HOME_SECTION_SEARCH;
            applyHomeSectionVisibility();
            rebuildHomeSectionNav();
        }
        String query = queryInput.getText().toString().trim();
        if (query.isEmpty()) {
            statusText.setText("Введи название или ссылку.");
            queryInput.requestFocus();
            return;
        }
        searchHistoryClosed = true;
        searchClosedUntil = SystemClock.elapsedRealtime() + 1500L;
        activeSearchQuery = query;
        syncSearchHistory();
        store.rememberSearch(query);
        dismissKeyboard();
        if (looksLikeKinopoiskUrl(query)) {
            try {
                String canonical = canonicalKinopoiskUrl(query);
                MovieRecord record = store.getOrCreateFromUrl(extractFallbackTitle(canonical), canonical);
                openRecord(record);
            } catch (IllegalArgumentException e) {
                statusText.setText(e.getMessage());
            }
            return;
        }

        int generation = ++searchGeneration;
        searchProgress.setVisibility(View.VISIBLE);
        statusText.setText("Ищу…");
        resultsList.removeAllViews();
        ensureSearchWebView();

        String encoded;
        try {
            encoded = URLEncoder.encode(query, StandardCharsets.UTF_8.name()).replace("+", "%20");
        } catch (Exception e) {
            encoded = Uri.encode(query);
        }
        searchBaselineUrl = searchWebView.getUrl() == null ? "" : searchWebView.getUrl();
        searchWebView.loadUrl("https://www.kinopoisk.ru/index.php?kp_query=" + encoded);
        handler.postDelayed(() -> extractSearchResults(generation, 1), 1800);
        handler.postDelayed(() -> extractSearchResults(generation, 2), 3800);
        handler.postDelayed(() -> extractSearchResults(generation, 3), 7000);
    }

    private void ensureSearchWebView() {
        if (searchWebView != null) return;
        searchWebView = new WebView(this);
        configureWebSettings(searchWebView, true);
        // INVISIBLE WebView не формирует нормальный viewport, из-за чего lazy-load постеры
        // Кинопоиска остаются пустыми. Держим WebView видимым, но почти прозрачным и вне экрана.
        searchWebView.setVisibility(View.VISIBLE);
        searchWebView.setAlpha(0.01f);
        searchWebView.setFocusable(false);
        searchWebView.setFocusableInTouchMode(false);
        searchWebView.setClickable(false);
        searchWebView.setWebViewClient(new WebViewClient() {
            @Override
            public WebResourceResponse shouldInterceptRequest(WebView view, WebResourceRequest request) {
                adBlocker.observeRequest("search", request);
                return super.shouldInterceptRequest(view, request);
            }

            @Override
            public void onPageFinished(WebView view, String url) {
                super.onPageFinished(view, url);
                final int generation = searchGeneration;
                view.evaluateJavascript("(function(){var y=0;var t=setInterval(function(){y+=500;window.scrollTo(0,y);if(y>=document.body.scrollHeight){clearInterval(t);window.scrollTo(0,0);}},90);})()", null);
                handler.postDelayed(() -> extractSearchResults(generation, 0), 500);
                handler.postDelayed(() -> extractSearchResults(generation, 0), 1200);
            }
        });
        attachHiddenSearchWebView();
    }

    private void attachHiddenSearchWebView() {
        if (searchWebView == null) return;
        ViewGroup parent = (ViewGroup) searchWebView.getParent();
        if (parent != null) parent.removeView(searchWebView);
        FrameLayout.LayoutParams lp = new FrameLayout.LayoutParams(dp(390), dp(720));
        lp.leftMargin = -dp(430);
        lp.topMargin = -dp(760);
        content.addView(searchWebView, 0, lp);
    }

    private void extractSearchResults(int generation, int attempt) {
        if (generation != searchGeneration || searchWebView == null) return;
        String expected = JSONObject.quote(activeSearchQuery == null ? "" : activeSearchQuery);
        String baseline = JSONObject.quote(searchBaselineUrl == null ? "" : searchBaselineUrl);
        String js = "(function(){" +
                "var expected=" + expected + ",baseline=" + baseline + ";" +
                "function norm(v){return String(v||'').replace(/\\s+/g,' ').trim().toLowerCase();}" +
                "function param(name){try{var m=String(location.href||'').match(new RegExp('[?&]'+name+'=([^&]*)'));" +
                "if(!m)return '';return decodeURIComponent(m[1].replace(/\\+/g,' '));}catch(e){return '';}}" +
                "var href=String(location.href||'');" +
                "if(!href||!/^https?:/i.test(href))return '[]';" +
                "var got=param('kp_query')||param('text')||param('query')||param('find');" +
                "if(got){if(norm(got)!==norm(expected))return '[]';}" +
                "else if(href===baseline)return '[]';" +
                "function abs(v){if(!v)return '';v=String(v).replace(/&amp;/g,'&').trim();" +
                "if(v.indexOf(',')>=0){var ps=v.split(','),best='';for(var z=0;z<ps.length;z++){var q=ps[z].trim().split(/\\s+/)[0];if(q)best=q;}v=best;}else v=v.split(/\\s+/)[0];" +
                "if(v.indexOf('//')===0)v='https:'+v;if(v.indexOf('/')===0)v=location.origin+v;" +
                "if(!/^https?:/i.test(v)||/^(data|blob):/i.test(v))return '';return v;}" +
                "function canon(h){var m=String(h||'').match(/kinopoisk\\.ru\\/(film|series)\\/(\\d+)/);return m?m[1]+':'+m[2]:'';}" +
                "function urls(im){var out=[],vals=[im.currentSrc,im.src,im.getAttribute&&im.getAttribute('src'),im.getAttribute&&im.getAttribute('data-src')," +
                "im.getAttribute&&im.getAttribute('data-original'),im.getAttribute&&im.getAttribute('data-lazy-src'),im.getAttribute&&im.getAttribute('data-srcset'),im.getAttribute&&im.getAttribute('srcset')];" +
                "for(var i=0;i<vals.length;i++){var u=abs(vals[i]);if(u&&out.indexOf(u)<0)out.push(u);}return out;}" +
                "function score(im,u,id,a){var sc=0,low=u.toLowerCase();if(/logo|avatar|sprite|icon|blank|transparent|placeholder|pixel|stub/.test(low))sc-=120;" +
                "if(new RegExp('(?:_|/|=)'+id+'(?:[_.?&/]|$)').test(u))sc+=100;if(a.contains&&a.contains(im))sc+=55;" +
                "var link=im.closest&&im.closest('a[href*=\"/film/\"],a[href*=\"/series/\"]');if(link){sc+=canon(link.href)==canon(a.href)?80:-160;}" +
                "var w=im.naturalWidth||im.width||parseInt(im.getAttribute&&im.getAttribute('width'))||0,h=im.naturalHeight||im.height||parseInt(im.getAttribute&&im.getAttribute('height'))||0;" +
                "if(h>w&&h>80)sc+=24;if(w>90&&h>120)sc+=14;if(/kinopoisk-image|avatars\\.mds|kp\\.yandex/.test(low))sc+=20;return sc;}" +
                "function poster(a,id){var nodes=[],box=a;try{nodes=nodes.concat([].slice.call(a.querySelectorAll('img,picture source')));}catch(e){}" +
                "for(var up=0;up<5&&box;up++,box=box.parentElement){try{var links=box.querySelectorAll('a[href*=\"/film/\"],a[href*=\"/series/\"]');" +
                "var same=0,other=0;for(var j=0;j<links.length;j++){if(canon(links[j].href)==canon(a.href))same++;else other++;}" +
                "if(same>0&&other<=1)nodes=nodes.concat([].slice.call(box.querySelectorAll('img,picture source')));if(other>2)break;}catch(e){}}" +
                "var best='',bestScore=-999;for(var n=0;n<nodes.length;n++){var us=urls(nodes[n]);for(var k=0;k<us.length;k++){var sc=score(nodes[n],us[k],id,a);if(sc>bestScore){bestScore=sc;best=us[k];}}}" +
                "return bestScore>0?best:'';}" +
                "var seen={},usedPosters={},out=[],as=document.querySelectorAll('a[href*=\"/film/\"],a[href*=\"/series/\"]');" +
                "for(var i=0;i<as.length&&out.length<24;i++){var a=as[i],h=(a.href||'').split('?')[0],m=h.match(/^https?:\\/\\/(?:www\\.)?kinopoisk\\.ru\\/(film|series)\\/(\\d+)\\/?/);" +
                "if(!m)continue;h='https://www.kinopoisk.ru/'+m[1]+'/'+m[2]+'/';if(seen[h])continue;" +
                "var c=a;for(var up=0;up<5&&c;up++){var txt=(c.innerText||'').trim(),links=c.querySelectorAll?c.querySelectorAll('a[href*=\"/film/\"],a[href*=\"/series/\"]'):[];if(txt.length>2&&links.length<=3)break;c=c.parentElement;}c=c||a.parentElement||a;" +
                "var t=(a.getAttribute('aria-label')||a.getAttribute('title')||a.innerText||'').trim();if(!t&&c){var nn=c.querySelector('h1,h2,h3,[data-tid*=name],[class*=name],[class*=title]');t=nn?(nn.innerText||''):'';}" +
                "t=t.trim().split('\\n')[0].trim();if(t.length<2||t.length>140)t=(m[1]=='series'?'Сериал ':'Фильм ')+m[2];" +
                "var txt=(c&&c.innerText)||'',ym=txt.match(/(?:19|20)\\d{2}/),p=poster(a,m[2]);" +
                "if(p&&usedPosters[p]&&p.indexOf(m[2])<0)p='';if(p)usedPosters[p]=1;seen[h]=1;out.push({title:t,year:ym?ym[0]:'',url:h,poster:p,type:m[1]});}" +
                "return JSON.stringify(out);})()";

        searchWebView.evaluateJavascript(js, value -> {
            if (generation != searchGeneration) return;
            List<SearchItem> items = parseSearchResults(value);
            if (!items.isEmpty()) {
                searchProgress.setVisibility(View.GONE);
                statusText.setText("Найдено: " + items.size());
                renderSearchResults(items);
            } else if (attempt == 3) {
                searchProgress.setVisibility(View.GONE);
                statusText.setText("Не удалось прочитать выдачу. Вставь прямую ссылку.");
            }
        });
    }

    private List<SearchItem> parseSearchResults(String value) {
        List<SearchItem> result = new ArrayList<>();
        if (value == null || "null".equals(value)) return result;
        try {
            Object decoded = new JSONTokener(value).nextValue();
            String json = decoded instanceof String ? (String) decoded : value;
            JSONArray array = new JSONArray(json);
            Map<String, SearchItem> unique = new LinkedHashMap<>();
            for (int i = 0; i < array.length(); i++) {
                JSONObject o = array.getJSONObject(i);
                SearchItem item = new SearchItem(
                        o.optString("title", "Без названия"), o.optString("year", ""),
                        o.optString("url", ""), o.optString("poster", ""),
                        o.optString("type", "film"));
                if (looksLikeKinopoiskUrl(item.url)) unique.put(item.url, item);
            }
            result.addAll(unique.values());
        } catch (Exception ignored) {
        }
        return result;
    }

    private void renderSearchResults(List<SearchItem> items) {
        resultsList.removeAllViews();
        int max = compact ? Math.min(items.size(), 8) : Math.min(items.size(), 10);
        int columns = compact ? 1 : 2;
        LinearLayout line = null;
        View firstCard = null;
        for (int i = 0; i < max; i++) {
            SearchItem item = items.get(i);
            MovieRecord record = MovieRecord.fromSearch(item.title, item.year, item.type, item.url, item.poster);
            MovieRecord saved = store.get(record.key);
            if (saved != null) {
                record.favorite = saved.favorite;
                record.note = saved.note;
                record.translation = saved.translation;
                record.translationManual = saved.translationManual;
                record.episodeManual = saved.episodeManual;
                record.playerManual = saved.playerManual;
                record.season = saved.season;
                record.episode = saved.episode;
                record.positionSeconds = saved.positionSeconds;
                record.durationSeconds = saved.durationSeconds;
                record.playerIndex = saved.playerIndex;
                record.playerLabel = saved.playerLabel;
                record.notesPlayerIndex = saved.notesPlayerIndex;
                record.notesPlayerLabel = saved.notesPlayerLabel;
                record.notesPlayerAt = saved.notesPlayerAt;
                record.notesTranslationAt = saved.notesTranslationAt;
                record.notesEpisodeAt = saved.notesEpisodeAt;
                record.autoPlayerIndex = saved.autoPlayerIndex;
                record.autoPlayerLabel = saved.autoPlayerLabel;
                record.autoTranslation = saved.autoTranslation;
                record.autoSeason = saved.autoSeason;
                record.autoEpisode = saved.autoEpisode;
                record.autoPlayerAt = saved.autoPlayerAt;
                record.autoTranslationAt = saved.autoTranslationAt;
                record.autoEpisodeAt = saved.autoEpisodeAt;
                if (record.posterUrl.isEmpty()) record.posterUrl = saved.posterUrl;
            }

            if (i % columns == 0) {
                line = new LinearLayout(this);
                line.setOrientation(LinearLayout.HORIZONTAL);
                line.setClipChildren(false);
                LinearLayout.LayoutParams lineLp = new LinearLayout.LayoutParams(
                        ViewGroup.LayoutParams.MATCH_PARENT, u(132));
                lineLp.topMargin = u(i == 0 ? 20 : 16 * densityScale());
                resultsList.addView(line, lineLp);
            }
            LinearLayout.LayoutParams cardLp = new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.MATCH_PARENT, 1f);
            if (i % columns > 0) cardLp.leftMargin = u(24);
            View card = searchResultCard(record);
            if (firstCard == null) firstCard = card;
            line.addView(card, cardLp);
        }
        if (line != null && max % columns != 0) {
            LinearLayout.LayoutParams spacer = new LinearLayout.LayoutParams(0, 1, 1f);
            spacer.leftMargin = u(24);
            line.addView(new View(this), spacer);
        }
        if (firstCard != null) {
            View focus = firstCard;
            focus.post(() -> {
                if (searchHistoryClosed) focus.requestFocus();
            });
        }
    }

    private View searchResultCard(MovieRecord record) {
        LinearLayout row = new LinearLayout(this);
        row.setOrientation(LinearLayout.HORIZONTAL);
        row.setGravity(Gravity.CENTER_VERTICAL);
        row.setPadding(u(14), 0, u(24), 0);
        shFocusable(row);
        row.setContentDescription(displayTitle(record));
        row.setOnClickListener(v -> { dismissKeyboard(); openRecord(store.merge(record)); });
        row.addView(posterBox(record, u(14)), new LinearLayout.LayoutParams(u(68), u(102)));

        LinearLayout info = new LinearLayout(this);
        info.setOrientation(LinearLayout.VERTICAL);
        TextView name = shText(displayTitle(record), 27, 700, SH_INK);
        info.addView(name);
        String meta = recentMeta(record);
        String progress = record.progressLabel();
        if (progress != null && !progress.isEmpty()) meta += " · " + progress;
        TextView details = shText(meta, 21, 400, SH_MUTE);
        LinearLayout.LayoutParams detailsLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        detailsLp.topMargin = u(4);
        info.addView(details, detailsLp);
        TextView note = null;
        if (record.note != null && !record.note.trim().isEmpty()) {
            note = shText(record.note.trim(), 19, 400, SH_MUTE);
            LinearLayout.LayoutParams noteLp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
            noteLp.topMargin = u(4);
            info.addView(note, noteLp);
        }
        LinearLayout.LayoutParams infoLp = new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f);
        infoLp.leftMargin = u(20);
        row.addView(info, infoLp);
        TextView typeTag = shText(isSeries(record) ? "Сериал" : "Фильм", 18, 700, 0xFF7FE3FF);
        typeTag.setGravity(Gravity.CENTER);
        typeTag.setPadding(u(14), 0, u(14), 0);
        LinearLayout.LayoutParams typeLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, u(36));
        typeLp.leftMargin = u(12);
        row.addView(typeTag, typeLp);
        if (record.favorite) {
            LinearLayout.LayoutParams heartLp = new LinearLayout.LayoutParams(u(26), u(26));
            heartLp.leftMargin = u(12);
            row.addView(shIcon(R.drawable.ic_v2_heart, 0xFFFF4B91), heartLp);
        }
        final TextView noteView = note;
        Runnable restyle = () -> {
            boolean focused = row.isFocused();
            row.setBackground(focused
                    ? new ShellUi.Surface().radius(u(28)).fill(SH_ON).ring(0f, u(6), SH_RING)
                    : shGlass(u(28)));
            name.setTextColor(focused ? SH_ON_INK : SH_INK);
            details.setTextColor(focused ? SH_ON_SUB : SH_MUTE);
            if (noteView != null) noteView.setTextColor(focused ? SH_ON_SUB : SH_MUTE);
            boolean darkTag = focused == shellDay;
            typeTag.setTextColor(darkTag ? 0xFF7FE3FF : 0xFF0A7FA8);
            typeTag.setBackground(new ShellUi.Surface().radius(-1f)
                    .fill(ShellUi.alpha(0x28C8FF, darkTag ? 0.18f : 0.22f)));
        };
        restyle.run();
        shOnFocus(row, restyle, 1f);
        return row;
    }

    private void openRecord(MovieRecord record) {
        if (record == null || record.key == null || record.key.isEmpty()) return;
        // Rebuild of the home here detached the focused row before the remote click finished
        // and redrew every poster while the player was starting. Order updates on the way back.
        searchHistoryClosed = true;
        searchClosedUntil = SystemClock.elapsedRealtime() + 1500L;
        dismissKeyboard();
        syncSearchHistory();
        store.touchRecent(record);

        for (BrowserTab tab : tabs) {
            if (record.key.equals(tab.key)) {
                showTab(tab);
                return;
            }
        }
        if (tabs.size() >= MAX_TABS) {
            BrowserTab old = tabs.remove(0);
            old.destroy();
        }
        BrowserTab tab = new BrowserTab(record.key);
        tabs.add(tab);
        saveTabs();
        showTab(tab);
    }


    private void restoreTabs() {
        for (String key : store.loadTabKeys()) {
            if (store.get(key) != null && tabs.size() < MAX_TABS) tabs.add(new BrowserTab(key));
        }
        rebuildTabButtons();
    }

    private BrowserTab findTab(String key) {
        if (key == null || key.isEmpty()) return null;
        for (BrowserTab tab : tabs) if (key.equals(tab.key)) return tab;
        return null;
    }

    private void showSearch() {
        if (embeddedFullScreen) exitEmbeddedFullScreen();
        if (activeTab != null) {
            capturePlayerState(activeTab);
            commitLastWatched(activeTab);
            pauseTabWebView(activeTab);
        }
        activeTab = null;
        content.removeAllViews();
        ViewGroup parent = (ViewGroup) searchScroll.getParent();
        if (parent != null) parent.removeView(searchScroll);
        content.addView(searchScroll, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        attachHiddenSearchWebView();
        refreshHome();
        applyHomeSectionVisibility();
        rebuildHomeSectionNav();
        rebuildTabButtons();
        saveTabs();
        View focus = getCurrentFocus();
        if (!shellOverlayOpen() && heroFocusTarget != null
                && (focus == null || isInside(focus, content))) {
            heroFocusTarget.requestFocus();
        }
    }

    private void showTab(BrowserTab tab) {
        dismissRecentsPage();
        if (embeddedFullScreen && activeTab != tab) exitEmbeddedFullScreen();
        if (activeTab != null && activeTab != tab) {
            capturePlayerState(activeTab);
            commitLastWatched(activeTab);
            pauseTabWebView(activeTab);
        }
        activeTab = tab;
        content.removeAllViews();
        View player = tab.getOrCreateView();
        ViewGroup parent = (ViewGroup) player.getParent();
        if (parent != null) parent.removeView(player);
        content.addView(player, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        rebuildTabButtons();
        saveTabs();
        if (tab.webView != null) {
            resumeTabWebView(tab);
            handler.post(this::focusPlayerInput);
            handler.postDelayed(() -> refreshPlayerControls(tab, false), 180L);
        }
    }

    private void pauseTabWebView(BrowserTab tab) {
        if (tab == null || tab.webView == null) return;
        try { tab.webView.onPause(); } catch (Throwable ignored) { }
        handler.postDelayed(() -> {
            if (activeTab != tab) tab.hibernate();
        }, 250L);
    }

    private void resumeTabWebView(BrowserTab tab) {
        if (tab == null || tab.webView == null || !foreground) return;
        try { tab.webView.onResume(); } catch (Throwable ignored) { }
    }

    private void closeTab(BrowserTab tab) {
        capturePlayerState(tab);
        commitLastWatched(tab);
        int index = tabs.indexOf(tab);
        boolean wasActive = activeTab == tab;
        if (index >= 0) tabs.remove(index);
        tab.destroy();
        if (wasActive) {
            if (tabs.isEmpty()) showSearch();
            else showTab(tabs.get(Math.max(0, index - 1)));
        } else {
            rebuildTabButtons();
            saveTabs();
        }
    }

    private void rebuildTabButtons() {
        if (tabButtons == null) return;
        View focused = getCurrentFocus();
        int focusIndex = -1;
        if (focused != null && isInside(focused, tabButtons)) {
            for (int i = 0; i < tabButtons.getChildCount(); i++) {
                if (isInside(focused, tabButtons.getChildAt(i))) focusIndex = i;
            }
        }
        tabButtons.removeAllViews();
        // Единая полоса: Главная + сессии + +.
        View homeChip = createHomeSectionChip("Главная", HOME_SECTION_SEARCH);
        tabButtons.addView(homeChip, tabParams());
        for (BrowserTab tab : tabs) {
            MovieRecord record = store.get(tab.key);
            if (record == null) continue;
            View chip = createTabChip(shortTitle(displayTitle(record)), activeTab == tab, record,
                    v -> showTab(tab), v -> closeTab(tab));
            tabButtons.addView(chip, tabParams());
        }

        FrameLayout add = shCircleButton(R.drawable.ic_v2_plus, btn(64), btn(26));
        add.setContentDescription("Новая вкладка / поиск");
        add.setOnClickListener(v -> {
            homeSection = HOME_SECTION_SEARCH;
            showSearch();
            if (queryInput != null) queryInput.requestFocus();
        });
        tabButtons.addView(add, new LinearLayout.LayoutParams(btn(64), btn(64)));
        updateHeaderChrome();
        if (focusIndex >= 0) {
            tabButtons.getChildAt(Math.min(focusIndex, tabButtons.getChildCount() - 1)).requestFocus();
        }
        if (tabScrollView != null) {
            tabScrollView.post(() -> {
                updateTabOverflowHints();
                scrollActiveTabIntoView();
            });
        }
    }

    /** Шапка и на главной, и над плеером лежит на свете оболочки. */
    private void updateHeaderChrome() {
        if (appHeader == null) return;
        appHeader.setBackgroundColor(Color.TRANSPARENT);
    }

    private View createTabChip(String title, boolean selected, MovieRecord record,
                               View.OnClickListener click, View.OnClickListener closeClick) {
        return shTabPill(title, selected, shAvatar(record), true, click, closeClick);
    }

    private View createTabOverflowHint(int iconRes, boolean right) {
        FrameLayout hint = shCircleButton(iconRes, btn(56), btn(26));
        hint.setContentDescription(right ? "Показать следующие вкладки" : "Показать предыдущие вкладки");
        hint.setOnClickListener(v -> {
            if (tabScrollView == null) return;
            int step = Math.max(u(320), Math.round(tabScrollView.getWidth() * 0.68f));
            tabScrollView.smoothScrollBy(right ? step : -step, 0);
        });
        return hint;
    }

    private FrameLayout tabArrowBox(View arrowButton, int size) {
        FrameLayout box = new FrameLayout(this);
        box.setClipChildren(false);
        box.addView(arrowButton, new FrameLayout.LayoutParams(size, size, Gravity.CENTER));
        return box;
    }

    /**
     * Стрелки всегда стоят по краям полосы, вкладки кончаются между ними.
     * Листать можно только в ту сторону, где вкладки не влезли: другая стрелка тускнеет.
     */
    private void updateTabOverflowHints() {
        if (tabScrollView == null || tabButtons == null) return;
        int viewport = tabScrollView.getWidth();
        boolean overflow = viewport > 0 && tabButtons.getWidth() > viewport + u(2);
        styleTabArrow(tabOverflowLeft, overflow && tabScrollView.canScrollHorizontally(-1));
        styleTabArrow(tabOverflowRight, overflow && tabScrollView.canScrollHorizontally(1));
    }

    private static void styleTabArrow(View box, boolean enabled) {
        if (box == null) return;
        if (box.getVisibility() != View.VISIBLE) box.setVisibility(View.VISIBLE);
        float alpha = enabled ? 1f : 0.35f;
        if (box.getAlpha() != alpha) box.setAlpha(alpha);
        View button = box instanceof ViewGroup && ((ViewGroup) box).getChildCount() > 0
                ? ((ViewGroup) box).getChildAt(0) : box;
        if (button.isFocusable() != enabled) button.setFocusable(enabled);
        button.setClickable(enabled);
    }

    private void scrollActiveTabIntoView() {
        if (tabScrollView == null || tabButtons == null || tabButtons.getChildCount() == 0) return;
        if (activeTab == null) {
            tabScrollView.smoothScrollTo(0, 0);
            tabScrollView.postDelayed(this::updateTabOverflowHints, 220L);
            return;
        }
        // child 0 = Главная; сессии с 1.
        int selectedIndex = -1;
        int logical = 0;
        for (BrowserTab tab : tabs) {
            MovieRecord record = store.get(tab.key);
            if (record == null) continue;
            if (tab == activeTab) { selectedIndex = logical + 1; break; }
            logical++;
        }
        if (selectedIndex < 0 || selectedIndex >= tabButtons.getChildCount()) return;
        View selected = tabButtons.getChildAt(selectedIndex);
        int target = Math.max(0, selected.getLeft() - u(64));
        tabScrollView.smoothScrollTo(target, 0);
        tabScrollView.postDelayed(this::updateTabOverflowHints, 220L);
    }

    private LinearLayout.LayoutParams tabParams() {
        LinearLayout.LayoutParams p = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, btn(64));
        p.setMargins(0, 0, u(14), 0);
        p.gravity = Gravity.CENTER_VERTICAL;
        return p;
    }

    private View createPlayerView(BrowserTab tab) {
        MovieRecord record = store.get(tab.key);
        LinearLayout root = new LinearLayout(this);
        root.setOrientation(LinearLayout.VERTICAL);
        root.setBackgroundColor(Color.TRANSPARENT);
        root.setClipChildren(false);

        // Оболочка вокруг WebView: те же стекло и акцент, что у главной. Страницу не трогаем.
        LinearLayout toolbar = new LinearLayout(this);
        toolbar.setOrientation(phonePlayerSurface() ? LinearLayout.VERTICAL : LinearLayout.HORIZONTAL);
        toolbar.setGravity(Gravity.CENTER_VERTICAL);
        toolbar.setClipChildren(false);
        toolbar.setPadding(shellSide(), phonePlayerSurface() ? u(8) : u(18),
                shellSide(), phonePlayerSurface() ? u(8) : u(12));
        toolbar.setBackgroundColor(Color.TRANSPARENT);
        tab.toolbar = toolbar;
        LinearLayout toolbarMain = toolbar;
        LinearLayout toolbarActions = toolbar;
        if (phonePlayerSurface()) {
            toolbarMain = new LinearLayout(this);
            toolbarMain.setOrientation(LinearLayout.HORIZONTAL);
            toolbarMain.setGravity(Gravity.CENTER_VERTICAL);
            toolbarMain.setClipChildren(false);
            toolbar.addView(toolbarMain, new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));
            toolbarActions = new LinearLayout(this);
            toolbarActions.setOrientation(LinearLayout.HORIZONTAL);
            toolbarActions.setGravity(Gravity.CENTER_VERTICAL);
            toolbarActions.setClipChildren(false);
            LinearLayout.LayoutParams actionsLp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
            actionsLp.topMargin = u(6);
            toolbar.addView(toolbarActions, actionsLp);
        }

        ImageButton back = chromeIconButton(R.drawable.ic_v2_arrow_left);
        back.setContentDescription("Назад на главную");
        back.setOnClickListener(v -> {
            if (homeSection == null || homeSection.isEmpty()) homeSection = HOME_SECTION_SEARCH;
            showSearch();
        });
        toolbarMain.addView(back, chromeIconParams(0));

        LinearLayout titleCol = new LinearLayout(this);
        titleCol.setOrientation(LinearLayout.VERTICAL);
        titleCol.setPadding(phonePlayerSurface() ? u(10) : u(18), 0,
                phonePlayerSurface() ? u(8) : u(18), 0);
        TextView title = shDisplay(record == null ? "Видео" : displayTitle(record),
                phonePlayerSurface() ? 24 : 34, 700, SH_INK);
        title.setLetterSpacing(-0.02f);
        if (!phonePlayerSurface()) title.setMaxWidth(u(560));
        tab.toolbarTitle = title;
        titleCol.addView(title);
        TextView meta = shText(playerMetaLine(record), phonePlayerSurface() ? 16 : 20, 400, SH_MUTE);
        if (!phonePlayerSurface()) meta.setMaxWidth(u(560));
        LinearLayout.LayoutParams metaLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        metaLp.topMargin = u(2);
        tab.toolbarMeta = meta;
        titleCol.addView(meta, metaLp);
        toolbarMain.addView(titleCol, new LinearLayout.LayoutParams(
                phonePlayerSurface() ? 0 : ViewGroup.LayoutParams.WRAP_CONTENT,
                ViewGroup.LayoutParams.WRAP_CONTENT,
                phonePlayerSurface() ? 1f : 0f));

        TextView choice = shText(record == null ? "" : record.lastChoiceLine(),
                phonePlayerSurface() ? 16 : 20, 400, SH_MUTE);
        choice.setGravity(Gravity.CENTER_VERTICAL | Gravity.START);
        choice.setPadding(phonePlayerSurface() ? u(8) : u(18), 0,
                phonePlayerSurface() ? u(8) : u(18), 0);
        choice.setContentDescription(record == null ? "" : record.lastChoiceLine());
        tab.toolbarChoice = choice;
        LinearLayout.LayoutParams choiceLp = new LinearLayout.LayoutParams(
                0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f);
        choiceLp.gravity = Gravity.CENTER_VERTICAL;
        (phonePlayerSurface() ? toolbarActions : toolbar).addView(choice, choiceLp);

        // Скрытая группа озвучка/сезон/серия — функционал без «фейковых» play/seek.
        LinearLayout playerControls = new LinearLayout(this);
        playerControls.setOrientation(LinearLayout.HORIZONTAL);
        playerControls.setGravity(Gravity.CENTER_VERTICAL);
        playerControls.setClipChildren(false);
        playerControls.setVisibility(View.GONE);
        tab.controlsGroup = playerControls;

        Button translationControl = playerControlButton("Озвучка");
        translationControl.setContentDescription("Выбрать перевод или озвучку");
        translationControl.setOnClickListener(v -> showPlayerControlDialog(tab,
                PlayerControlsBridge.KIND_TRANSLATION));
        tab.translationControl = translationControl;
        playerControls.addView(translationControl, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, btn(56)));

        Button seasonControl = playerControlButton("Плеер №");
        seasonControl.setContentDescription("Выбрать плеер");
        seasonControl.setVisibility(View.GONE);
        seasonControl.setOnClickListener(v -> {
            Object kind = v.getTag();
            showPlayerControlDialog(tab, kind instanceof String
                    ? (String) kind : PlayerControlsBridge.KIND_SEASON);
        });
        tab.seasonControl = seasonControl;

        Button episodeControl = playerControlButton("Серия");
        episodeControl.setContentDescription("Выбрать серию");
        episodeControl.setOnClickListener(v -> showPlayerControlDialog(tab,
                PlayerControlsBridge.KIND_EPISODE));
        tab.episodeControl = episodeControl;
        LinearLayout.LayoutParams episodeControlParams = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, btn(56));
        episodeControlParams.setMargins(u(12), 0, 0, 0);
        playerControls.addView(episodeControl, episodeControlParams);

        LinearLayout.LayoutParams seasonControlParams = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, btn(56));
        seasonControlParams.setMargins(u(12), 0, 0, 0);
        toolbarMain.addView(seasonControl, seasonControlParams);

        ImageButton fav = chromeIconButton(R.drawable.ic_v2_heart);
        setShellChromeTint(fav, record != null && record.favorite ? SH_HOT[0] : SH_INK);
        fav.setContentDescription(record != null && record.favorite
                ? "Убрать из «Хочу посмотреть»" : "Хочу посмотреть");
        fav.setOnClickListener(v -> {
            MovieRecord current = store.get(tab.key);
            if (current == null) return;
            current.favorite = !current.favorite;
            store.update(current);
            refreshHome();
            refreshPlayerToolbars();
        });
        tab.favoriteButton = fav;
        toolbarActions.addView(fav, chromeIconParams(phonePlayerSurface() ? u(6) : u(12)));

        ImageButton note = chromeIconButton(R.drawable.ic_note);
        note.setContentDescription("Заметка");
        note.setOnClickListener(v -> {
            MovieRecord current = store.get(tab.key);
            if (current != null) showEditDialog(current);
        });
        toolbarActions.addView(note, chromeIconParams(phonePlayerSurface() ? u(6) : u(12)));

        ImageButton sleepTimerBtn = chromeIconButton(R.drawable.ic_timer);
        sleepTimerBtn.setContentDescription("Таймер сна");
        sleepTimerBtn.setOnClickListener(v -> openSleepTimerInSettings());
        setShellChromeTint(sleepTimerBtn, sleepTimerEndsAt > 0L ? SH_HOT[0] : SH_INK);
        tab.sleepTimerButton = sleepTimerBtn;
        toolbarActions.addView(sleepTimerBtn, chromeIconParams(phonePlayerSurface() ? u(6) : u(12)));

        ImageButton reload = chromeIconButton(R.drawable.ic_v2_restart);
        reload.setContentDescription("Обновить плеер");
        reload.setOnClickListener(v -> {
            if (tab.webView != null) {
                // PLAYER_RESTORE_SNAPSHOT: только кнопка ↻ — Kinobox после reload сначала [1].
                tab.playerRestoreArmed = true;
                snapshotPlayerRestoreTarget(tab);
                tab.playerRestoreNoMenuFails = 0;
                tab.playerChoiceRestoredGeneration = -1;
                tab.playerChoiceRestoreInFlightGeneration = -1;
                tab.playerIsolated = false;
                tab.playerReady = false;
                tab.playbackResourceSeen = false;
                showPlayerShield(tab, "Загружаем плеер…");
                showPlayerLoading(tab);
                tab.webView.reload();
            }
        });
        toolbarActions.addView(reload, chromeIconParams(phonePlayerSurface() ? u(6) : u(12)));

        Button adPicker = shellHotButton(adRemovalMode ? "Режим…"
                : (phonePortraitUi() ? "Реклама" : "Убрать рекламу"));
        adPicker.setContentDescription("Убрать рекламу: удалить / неотключаемый / отменить");
        adPicker.setOnClickListener(v -> showAdRemovalMenu(tab));
        tab.adPickerButton = adPicker;
        LinearLayout.LayoutParams adPickerParams = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, phonePlayerSurface() ? btn(48) : btn(64));
        adPickerParams.setMargins(phonePlayerSurface() ? u(8) : u(14), 0, 0, 0);
        toolbarActions.addView(adPicker, adPickerParams);

        // markVideoAd / undo — только внутри меню «Убрать рекламу», не в chrome.
        tab.markVideoAdButton = null;
        tab.undoAdButton = null;

        root.addView(toolbar, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        // Вторая тонкая полоса: озвучка/сезон/серия (не поверх Kinobox).
        LinearLayout.LayoutParams controlsParams = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        playerControls.setPadding(shellSide(), 0, shellSide(), u(12));
        playerControls.setBackgroundColor(Color.TRANSPARENT);
        root.addView(playerControls, controlsParams);

        FrameLayout playerFrame = new FrameLayout(this);
        playerFrame.setBackgroundColor(Color.BLACK);
        playerFrame.setFocusable(false);
        playerFrame.setFocusableInTouchMode(false);
        boolean reuseWeb = tab.webView != null;
        WebView web = reuseWeb ? tab.webView : createPlayerWebView(tab);
        if (web.getParent() instanceof ViewGroup) {
            ((ViewGroup) web.getParent()).removeView(web);
        }
        tab.webView = web;
        playerFrame.addView(web, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));

        TextView interactionShield = text("Загружаем плеер…", compact ? 16 : 18, TEXT);
        interactionShield.setGravity(Gravity.CENTER);
        interactionShield.setBackgroundColor(Color.BLACK);
        // Visual loading layer only. It must never steal mouse/remote input from WebView.
        interactionShield.setClickable(false);
        interactionShield.setFocusable(false);
        interactionShield.setFocusableInTouchMode(false);
        playerFrame.addView(interactionShield, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        tab.interactionShield = interactionShield;

        ProgressBar loading = new ProgressBar(this);
        loading.setIndeterminate(true);
        loading.setContentDescription("Загрузка плеера");
        FrameLayout.LayoutParams loadingParams = new FrameLayout.LayoutParams(dp(48), dp(48), Gravity.CENTER);
        playerFrame.addView(loading, loadingParams);
        tab.loadingIndicator = loading;

        root.addView(playerFrame, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f));
        tab.root = root;

        // Start navigation only after WebView + shield + spinner are fully attached.
        // Previously loadUrl() ran inside createPlayerWebView(), so fast callbacks could
        // arrive before loading UI existed and leave the shield stuck forever.
        if (!reuseWeb && record != null) {
            final String initialUrl = playerUrlFor(record);
            web.post(() -> {
                if (tab.webView == web && initialUrl != null && !initialUrl.isEmpty()) {
                    web.loadUrl(initialUrl);
                }
            });
        }
        refreshPlayerToolbar(tab);
        if (reuseWeb) {
            if (tab.playerReady) {
                hidePlayerShield(tab);
                if (tab.loadingIndicator != null) tab.loadingIndicator.setVisibility(View.GONE);
            } else {
                showPlayerShield(tab, "Загружаем плеер…");
            }
        }
        return root;
    }

    private WebView createPlayerWebView(BrowserTab tab) {
        MovieRecord record = store.get(tab.key);
        WebView web = Build.VERSION.SDK_INT >= Build.VERSION_CODES.N
                ? new InputDiagnosticWebView(this, tab)
                : new WebView(this);
        tab.openedAt = SystemClock.elapsedRealtime();
        web.setBackgroundColor(Color.BLACK);
        web.setFocusable(true);
        web.setFocusableInTouchMode(true);
        web.setLayerType(View.LAYER_TYPE_HARDWARE, null);
        web.setOnFocusChangeListener((v, focused) -> {
            if (VERBOSE_INPUT_LOGS) {
                Log.i("SidiInput", "WEB_FOCUS focused=" + focused + " " + inputSnapshot());
            }
            if (!focused) {
                tab.pointerInsidePlayer = false;
                tab.lastPointerAt = 0L;
            }
        });
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.M) {
            web.getSettings().setOffscreenPreRaster(false);
        }
        configureWebSettings(web, false);
        web.setInitialScale(0);
        web.addJavascriptInterface(new AdPickerBridge(tab, web), "SidiAdPicker");
        web.addJavascriptInterface(new PlayerChoiceBridge(tab, web), "SidiPlayerChoice");
        installAdPickerFrameSupport(web);
        installPlayerRemoteKeys(web);
        final boolean legacyPlayer = isLegacyWebView();
        CookieManager.getInstance().setAcceptCookie(true);
        CookieManager.getInstance().setAcceptThirdPartyCookies(web, true);

        web.setWebViewClient(new WebViewClient() {
            @Override
            public boolean shouldOverrideUrlLoading(WebView view, WebResourceRequest request) {
                if (request == null) return false;
                String next = request.getUrl().toString();
                String current = view == null ? "" : view.getUrl();

                if (!request.isForMainFrame()) return false;
                MovieRecord record = store.get(tab.key);
                if (record != null) {
                    String canonicalPlayerUrl = playerUrlFor(record);
                    if (!isAllowedPlayerMainFrameNavigation(canonicalPlayerUrl, next)) {
                        Log.i("SidiAdBlock", "AD_MAIN_FRAME_BLOCKED gesture=" + request.hasGesture()
                                + " from=" + current + " to=" + next);
                        return true;
                    }
                }
                Log.i("SidiPlayer", "MAIN_FRAME_ALLOWED gesture=" + request.hasGesture()
                        + " from=" + current + " to=" + next);
                adBlocker.allowSessionUrl(next);
                return false;
            }

            @Override
            public boolean onRenderProcessGone(WebView view, RenderProcessGoneDetail detail) {
                boolean crashed = detail != null && detail.didCrash();
                Log.e("SidiPlayer", "render process gone crashed=" + crashed
                        + " url=" + (view == null ? "" : view.getUrl()));
                // Без обработки этого коллбэка система убивает всё приложение целиком,
                // когда рендер WebView падает по OOM (частый случай на дешёвых приставках
                // во время видео). Пересоздаём WebView вкладки и возвращаем true, чтобы
                // процесс приложения выжил.
                handleRenderProcessGone(tab, view);
                return true;
            }

            @Override
            public WebResourceResponse shouldInterceptRequest(WebView view, WebResourceRequest request) {
                if (request == null) return null;
                String requestUrl = request.getUrl().toString();
                if (isStraversUrl(requestUrl) && requestUrl.contains("token_movie=")) {
                    Log.i("SidiPlayer", "STRAVERS_DOCUMENT " + requestUrl);
                }
                adBlocker.observeRequest("player", request);
                WebResourceResponse neutralized = adBlocker.interceptKnownVideoAd(request);
                if (neutralized != null) return neutralized;
                if (!tab.playbackResourceSeen
                        && isTrustedPlayerResource(requestUrl)
                        && adBlocker.isPrimaryPlaybackCandidate(requestUrl)) {
                    Log.i("SidiPlayer", "MAIN_MEDIA_FIRST host=" + Uri.parse(requestUrl).getHost());
                    adBlocker.markPrimaryPlaybackSeen();
                    markPlayerReady(tab, view, "resource", requestUrl);
                }
                return super.shouldInterceptRequest(view, request);
            }

            @Override
            public void onPageStarted(WebView view, String url, Bitmap favicon) {
                super.onPageStarted(view, url, favicon);
                tab.playerIsolated = false;
                tab.playerReady = false;
                tab.playbackResourceSeen = false;
                tab.playerIframeSeen = false;
                tab.playerLoadGeneration++;
                tab.playerChoiceRestoredGeneration = -1;
                tab.playerChoiceRestoreInFlightGeneration = -1;
                // Refresh / next play: keep suppress if this tab already played or user marked video ads.
                if (tab.adsSuppressSticky || adBlocker.hasLearnedVideoAdMarks()) {
                    adBlocker.markPrimaryPlaybackSeen();
                    tab.adsSuppressSticky = true;
                    Log.i("SidiAdBlock", "AD_POST_PLAYBACK_SUPPRESS_KEEP reason=page-start-sticky-or-learned");
                } else {
                    adBlocker.resetPlaybackAdState();
                }
                final int loadGeneration = tab.playerLoadGeneration;
                if (tab.playerRestoreArmed) {
                    handler.postDelayed(() -> {
                        if (tab.webView != view || tab.playerLoadGeneration != loadGeneration) return;
                        if (!playerRestorePending(tab)) return;
                        finishPlayerRestoreAttempt(tab, loadGeneration, false);
                        Log.i("SidiPlayerChoice", "PLAYER_RESTORE_GIVE_UP timeout gen=" + loadGeneration);
                    }, 12000L);
                }
                resetPlayerControls(tab);
                if (url != null && !isDirectPlayerPage(url)
                        && !url.startsWith("about:") && !url.startsWith("chrome-error:")) {
                    tab.wrapperUrl = url;
                    if (!tab.directPlayerFallbackUsed) tab.directPlayerPromotionTried = false;
                }
                showPlayerShield(tab, "Загружаем плеер…");
                showPlayerLoading(tab);
                Log.i("SidiPlayer", "page started=" + url);
                if (url != null) {
                    try { view.evaluateJavascript("(function(){try{var ua='Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/153.0.0.0 Safari/537.36';function d(k,v){try{Object.defineProperty(navigator,k,{get:function(){return v;},configurable:true});}catch(e){}}d('userAgent',ua);d('platform','Win32');d('maxTouchPoints',0);}catch(e){}})();", null); } catch (Throwable ignored) {}
                }
                if (legacyPlayer) {
                    // Новый Kinobox использует :has(), которого нет в Chromium/WebView 83.
                    // Патчим только известный селектор, не переписывая скрипты/HTML плеера.
                    installLegacyKinoboxCompatibility(view);
                    handler.postDelayed(() -> {
                        if (tab.webView == view && tab.playerLoadGeneration == loadGeneration)
                            installLegacyKinoboxCompatibility(view);
                    }, 120L);
                    handler.postDelayed(() -> {
                        if (tab.webView == view && tab.playerLoadGeneration == loadGeneration)
                            installLegacyKinoboxCompatibility(view);
                    }, 500L);
                }
                // Никогда больше не держим собственный shield бесконечно. Даже если
                // DOM провайдера изменился, через 8 секунд отдаём управление WebView.
                handler.postDelayed(() -> revealPlayerAfterDeadline(tab, view, loadGeneration), 8000L);
            }

            @Override
            public void onPageCommitVisible(WebView view, String url) {
                super.onPageCommitVisible(view, url);
                if (url == null || url.startsWith("chrome-error://") || url.startsWith("about:blank")) return;
                // Once Chromium has committed visible content, our overlay must get out
                // of the way even if provider-specific "ready" detection has not fired.
                hidePlayerShield(tab);
                hidePlayerLoading(tab);
                logDesktopBrowserIdentity(view);
                logDesktopBrowserIdentity(view);
                injectPlayerSafeLayout(view);
                restoreSavedPlayerChoice(tab, view);
                applySavedAdRules(view);
                autoHideKnownAdPopups(view, "page-start");
                probePlayerIframe(tab, view);
                Log.i("SidiPlayer", "page commit visible=" + url);
            }

            @Override
            public void onPageFinished(WebView view, String finishedUrl) {
                super.onPageFinished(view, finishedUrl);
                Log.i("SidiPlayer", "page finished=" + finishedUrl);
                if (finishedUrl == null || finishedUrl.startsWith("chrome-error://")
                        || finishedUrl.startsWith("about:blank")) {
                    hidePlayerLoading(tab);
                    return;
                }
                tab.mainFrameRetryCount = 0;
                if (legacyPlayer) installLegacyKinoboxCompatibility(view);
                // No iframe isolation, CSS rewriting or cleanup injection in 12.0.
                // Page content is visible and interactive now. Never keep our own
                // loading layer above it; the provider can show its own loading state.
                hidePlayerShield(tab);
                hidePlayerLoading(tab);
                injectPlayerSafeLayout(view);
                restoreSavedPlayerChoice(tab, view);
                applySavedAdRules(view);
                autoHideKnownAdPopups(view, "page-finished");
                if (adRemovalMode) activateAdPickerRuntime(view, "page-finished");
                probePlayerIframe(tab, view);
                handler.postDelayed(() -> {
                    if (tab.webView == view) {
                        injectPlayerSafeLayout(view);
                        restoreSavedPlayerChoice(tab, view);
                        applySavedAdRules(view);
                        autoHideKnownAdPopups(view, "page-finished-900");
                        if (adRemovalMode) activateAdPickerRuntime(view, "page-finished-900");
                        probePlayerIframe(tab, view);
                    }
                }, 900L);
                handler.postDelayed(() -> {
                    if (tab.webView == view) {
                        autoHideKnownAdPopups(view, "page-finished-2500");
                        if (adRemovalMode) activateAdPickerRuntime(view, "page-finished-2500");
                        restoreSavedPlayerChoice(tab, view);
                    }
                }, 2500L);
                handler.postDelayed(() -> {
                    if (tab.webView == view) autoHideKnownAdPopups(view, "page-finished-5000");
                }, 5000L);
                if (tab.playerReady || isDirectPlayerPage(finishedUrl)) {
                    tab.playerReady = true;
                }
                handler.postDelayed(() -> refreshPlayerControls(tab, false), 800L);
                handler.postDelayed(() -> capturePlayerState(tab), 5000L);
            }

            @Override
            public void onReceivedError(WebView view, WebResourceRequest request, android.webkit.WebResourceError error) {
                super.onReceivedError(view, request, error);
                if (request != null && isStraversUrl(request.getUrl() == null ? "" : request.getUrl().toString())) {
                    Log.e("SidiPlayer", "STRAVERS_NETWORK_ERROR " + request.getUrl());
                }
                if (request != null && request.isForMainFrame()) {
                    int code = error == null ? 0 : error.getErrorCode();
                    String failedUrl = request.getUrl() == null ? "" : request.getUrl().toString();
                    String message = error == null ? "Ошибка загрузки" : String.valueOf(error.getDescription());
                    Log.e("SidiPlayer", "PLAYER_INIT_ERROR main-frame code=" + code + " url=" + failedUrl
                            + " description=" + message);
                    boolean transientError = code == android.webkit.WebViewClient.ERROR_HOST_LOOKUP
                            || code == android.webkit.WebViewClient.ERROR_CONNECT
                            || code == android.webkit.WebViewClient.ERROR_TIMEOUT;
                    if (transientError && tab.mainFrameRetryCount < 2
                            && isSafePlayerRetryUrl(failedUrl)) {
                        tab.mainFrameRetryCount++;
                        int attempt = tab.mainFrameRetryCount;
                        handler.postDelayed(() -> {
                            if (tab.webView == view) {
                                Log.i("SidiPlayer", "retry main frame attempt=" + attempt + " url=" + failedUrl);
                                view.loadUrl(failedUrl);
                            }
                        }, 1200L * attempt);
                        return;
                    }
                    if (isDirectPlayerPage(failedUrl) && fallbackToWrapperPlayer(view, tab,
                            "network-error-" + code)) {
                        return;
                    }
                    hidePlayerLoading(tab);
                    tab.playerReady = false;
                    showPlayerShield(tab, transientError
                            ? "Не удалось подключиться к серверу плеера. Проверьте интернет / DNS и нажмите ↻"
                            : "Плеер не загрузился: " + message + "\nНажмите ↻ для повтора");
                    if (!transientError) {
                        Toast.makeText(MainActivity.this, "Плеер: " + message, Toast.LENGTH_LONG).show();
                    }
                }
            }

            @Override
            public void onReceivedHttpError(WebView view, WebResourceRequest request, WebResourceResponse response) {
                super.onReceivedHttpError(view, request, response);
                if (request != null && response != null
                        && isStraversUrl(request.getUrl() == null ? "" : request.getUrl().toString())
                        && response.getStatusCode() >= 400) {
                    Log.w("SidiPlayer", "STRAVERS_HTTP_ERROR " + response.getStatusCode() + " " + request.getUrl());
                }
                if (request != null && request.isForMainFrame() && response != null) {
                    int status = response.getStatusCode();
                    Log.w("SidiPlayer", "main-frame HTTP " + status + " " + request.getUrl());
                    String failedUrl = request.getUrl() == null ? "" : request.getUrl().toString();
                    if (status >= 500 && isDirectPlayerPage(failedUrl)
                            && fallbackToWrapperPlayer(view, tab, "http-" + status)) {
                        return;
                    }
                    // Embed-хосты (kodik, alloha и т.п.) защищают плеер проверкой Referer
                    // и временных токенов. При отказе они отдают 401/403, а не 5xx.
                    // Без этой ветки прямой плеер оставался бы мёртвой страницей, а
                    // directPlayerPromotionTried уже взведён — второго шанса не будет.
                    if ((status == 401 || status == 403) && isDirectPlayerPage(failedUrl)
                            && fallbackToWrapperPlayer(view, tab, "http-" + status)) {
                        return;
                    }
                    // Домены-обёртки Kinobox иногда отвечают HTTP 404, но всё равно отдают
                    // рабочий HTML и затем создают iframe плеера. Не останавливаем загрузку,
                    // не меняем User-Agent и не запускаем повторный переход: это ломало
                    // устройства, где страница фактически продолжала работать после 404.
                    if (status == 404 && isVillybizyUrl(failedUrl)) {
                        Log.i("SidiPlayer", "ignored wrapper 404; waiting for player iframe url=" + failedUrl);
                        return;
                    }
                    // Остальные 404 также не перекрываем собственным экраном ошибки.
                    if (status >= 500) {
                        handler.postDelayed(() -> Toast.makeText(MainActivity.this,
                                "Плеер временно недоступен: HTTP " + status,
                                Toast.LENGTH_LONG).show(), 1500);
                    }
                }
            }
        });

        web.setWebChromeClient(new WebChromeClient() {
            @Override
            public boolean onCreateWindow(WebView view, boolean isDialog, boolean isUserGesture, android.os.Message resultMsg) {
                Log.i("SidiAdBlock", "POPUP_WINDOW_BLOCKED gesture=" + isUserGesture);
                return false;
            }

            @Override
            public boolean onConsoleMessage(ConsoleMessage consoleMessage) {
                if (consoleMessage != null) {
                    String message = consoleMessage.message() == null ? "" : consoleMessage.message();
                    if (message.contains("video_init_error") || message.contains("Failed to fetch dynamically imported module")) {
                        Log.e("SidiPlayer", "PLAYER_INIT_ERROR console=" + message);
                    }
                    if (message.contains("[Sidi] allplay-choice")) {
                        Log.i("SidiPlayhead", message);
                    }
                    String marker = "[Kinobox] Switch to player:";
                    int markerAt = message.indexOf(marker);
                    if (markerAt >= 0) {
                        String provider = message.substring(markerAt + marker.length()).trim();
                        Log.i("SidiPlayerChoice", "PLAYER_PROVIDER_SWITCH provider=" + provider);
                        if (!provider.isEmpty()) {
                            if (playerRestorePending(tab)) {
                                Log.i("SidiPlayerChoice", "PLAYER_PROVIDER_SWITCH_IGNORED key=" + tab.key
                                        + " provider=" + provider);
                            } else {
                                MovieRecord record = store.get(tab.key);
                                if (record != null && applyAutoPlayer(record, record.autoPlayerIndex, provider, "")) {
                                    store.update(record);
                                    refreshPlayerToolbar(tab);
                                    Log.i("SidiPlayerChoice", "PLAYER_PROVIDER_SAVED key=" + tab.key
                                            + " index=" + record.autoPlayerIndex + " provider=" + provider);
                                }
                            }
                        }
                    }
                }
                return super.onConsoleMessage(consoleMessage);
            }

            @Override
            public void onShowCustomView(View view, CustomViewCallback callback) {
                Log.i("SidiPlayer", "onShowCustomView class="
                        + (view == null ? "null" : view.getClass().getName())
                        + " page=" + (web.getUrl() == null ? "" : web.getUrl()));
                enterNativeFullScreen(view, callback, tab);
            }

            @Override
            public void onHideCustomView() {
                Log.i("SidiPlayer", "onHideCustomView");
                exitNativeFullScreenFromWeb();
            }
        });
        return web;
    }

    private void handleRenderProcessGone(BrowserTab tab, WebView deadView) {
        if (tab == null || deadView == null) return;
        // При падении рендера возвращаем обычную компоновку до пересоздания WebView.
        if (embeddedFullScreen) exitEmbeddedFullScreen();

        ViewGroup parent = deadView.getParent() instanceof ViewGroup
                ? (ViewGroup) deadView.getParent() : null;
        boolean wasActiveTab = tab.webView == deadView;
        try {
            deadView.stopLoading();
        } catch (Throwable ignored) {
        }
        if (parent != null) parent.removeView(deadView);
        try {
            deadView.destroy();
        } catch (Throwable ignored) {
        }
        if (!wasActiveTab) {
            // WebView неактивной/закрытой вкладки — просто освобождаем ссылку.
            if (tab.webView == deadView) tab.webView = null;
            return;
        }

        tab.playerIsolated = false;
        tab.playerReady = false;
        tab.playbackResourceSeen = false;
        tab.directPlayerPromotionTried = false;
        tab.directPlayerFallbackUsed = false;
        tab.mainFrameRetryCount = 0;

        WebView fresh = createPlayerWebView(tab);
        tab.webView = fresh;
        if (parent instanceof FrameLayout) {
            // Возвращаем WebView под shield и индикатор загрузки (индекс 0).
            parent.addView(fresh, 0, new FrameLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        } else if (parent != null) {
            parent.addView(fresh);
        }
        showPlayerShield(tab, "Плеер перезапущен после сбоя. Загружаем заново…");
        showPlayerLoading(tab);
        MovieRecord record = store.get(tab.key);
        if (record != null) {
            final String restartUrl = playerUrlFor(record);
            fresh.post(() -> {
                if (tab.webView == fresh && restartUrl != null && !restartUrl.isEmpty()) {
                    fresh.loadUrl(restartUrl);
                }
            });
        }
        if (activeTab == tab) resumeTabWebView(tab);
        toast("Плеер перезапущен после нехватки памяти");
    }

    private boolean isVideoTapZone(View view, float x, float y) {
        if (view == null || view.getWidth() <= 0 || view.getHeight() <= 0) return false;
        int bottomControls = Math.max(dp(78), Math.round(view.getHeight() * 0.14f));
        return x >= 0 && y >= 0 && x < view.getWidth() && y < view.getHeight() - bottomControls;
    }

    private boolean isPlaybackResource(String url) {
        if (url == null || url.isEmpty()) return false;
        try {
            String host = Uri.parse(url).getHost();
            if (host == null) return false;
            host = host.toLowerCase(Locale.US);
            return host.equals("theatre.stravers.live") || host.endsWith(".stravers.live")
                    || host.equals("vkvideo.cloud") || host.endsWith(".vkvideo.cloud")
                    || host.contains("alloha") || host.contains("kodik")
                    || host.contains("bazon") || host.contains("collaps")
                    || host.contains("videocdn") || host.contains("video-cdn");
        } catch (Throwable ignored) {
            return false;
        }
    }

    private void markPlayerReady(BrowserTab tab, WebView web, String source, String detail) {
        if (tab == null || web == null) return;
        handler.post(() -> {
            if (tab.webView != web) return;
            boolean first = !tab.playerReady;
            tab.playbackResourceSeen = true;
            tab.playerReady = true;
            tab.adsSuppressSticky = true;
            tab.playerReadyUrl = detail == null ? "" : detail;
            if (adBlocker != null) adBlocker.markPrimaryPlaybackSeen();
            hidePlayerShield(tab);
            hidePlayerLoading(tab);
            if (first) {
                Log.i("SidiPlayer", "PLAYER_READY source=" + source + " detail=" + tab.playerReadyUrl);
            }
            focusPlayerInput();
            focusPlayerFrame(web);
            autoHideKnownAdPopups(web, first ? "player-ready" : "player-ready-again");
            handler.postDelayed(() -> {
                if (tab.webView == web) autoHideKnownAdPopups(web, "player-ready-delayed");
            }, 1500L);
            if (adRemovalMode) activateAdPickerRuntime(web, "player-ready");
        });
    }

    private void revealPlayerAfterDeadline(BrowserTab tab, WebView web, int generation) {
        if (tab == null || web == null || tab.webView != web
                || tab.playerLoadGeneration != generation || tab.playerReady) return;
        String url = web.getUrl() == null ? "" : web.getUrl();
        if (url.startsWith("chrome-error://") || url.startsWith("about:blank")) return;
        tab.playerReady = true;
        hidePlayerShield(tab);
        hidePlayerLoading(tab);
        focusPlayerInput();
        focusPlayerFrame(web);
        Log.w("SidiPlayer", "player readiness deadline reached; revealing WebView url=" + url);
    }

    /**
     * Chromium 83 не понимает CSS4 selector :has() в querySelector(). Текущий
     * Kinobox вызывает ровно один такой селектор. Подменяем только этот случай;
     * остальные selector API остаются нативными. Это не меняет HTML/JS Stravers
     * и не затрагивает SRI-защищённые ресурсы.
     */
    private void installLegacyKinoboxCompatibility(WebView web) {
        if (web == null || !isLegacyWebView()) return;
        String js = "(function(){try{" +
                "if(window.__sidiHasCompat)return 'already';" +
                "var D=window.Document&&Document.prototype,E=window.Element&&Element.prototype;" +
                "if(!D||!D.querySelector||!D.querySelectorAll)return 'no-api';" +
                "var dqs=D.querySelector,dqsa=D.querySelectorAll;" +
                "var eqs=E&&E.querySelector,eqsa=E&&E.querySelectorAll;" +
                "var target='.kinobox__menuBody:has(.kinobox__menuItem)';" +
                "function first(root,all){var b=all.call(root,'.kinobox__menuBody');" +
                "for(var i=0;i<b.length;i++){try{if(b[i].querySelector('.kinobox__menuItem'))return b[i];}catch(x){}}return null;}" +
                "D.querySelector=function(s){if(s===target){var found=first(this,dqsa);if(found)return found;var dead=document.createElement('div');dead.querySelector=function(){return null;};return dead;}return dqs.call(this,s);};" +
                "if(E&&eqs&&eqsa)E.querySelector=function(s){if(s===target)return first(this,eqsa);return eqs.call(this,s);};" +
                "window.__sidiHasCompat=true;return 'installed';" +
                "}catch(e){return 'error:'+String(e&&e.message||e);}})();";
        try {
            web.evaluateJavascript(js, result -> {
                if (result != null && result.contains("installed"))
                    Log.i("SidiPlayer", "legacy Kinobox :has compatibility installed");
            });
        } catch (Throwable error) {
            Log.w("SidiPlayer", "legacy Kinobox compatibility failed", error);
        }
    }

    private boolean isTrustedPlayerResource(String url) {
        if (url == null || url.isEmpty()) return false;
        try {
            String host = Uri.parse(url).getHost();
            if (host == null) return false;
            host = host.toLowerCase(Locale.US);
            return host.equals("theatre.stravers.live") || host.endsWith(".stravers.live")
                    || host.equals("fbphdplay.top") || host.endsWith(".fbphdplay.top")
                    || host.equals("vkvideo.cloud") || host.endsWith(".vkvideo.cloud")
                    || host.contains("alloha") || host.contains("kodik")
                    || host.contains("bazon") || host.contains("collaps")
                    || host.contains("videocdn") || host.contains("video-cdn");
        } catch (Throwable ignored) {
            return false;
        }
    }

    private boolean isAllowedPlayerMainFrameNavigation(String currentUrl, String nextUrl) {
        try {
            Uri current = Uri.parse(currentUrl == null ? "" : currentUrl);
            Uri next = Uri.parse(nextUrl == null ? "" : nextUrl);
            String currentHost = current.getHost() == null ? "" : current.getHost().toLowerCase(Locale.US);
            String nextHost = next.getHost() == null ? "" : next.getHost().toLowerCase(Locale.US);
            if (nextHost.isEmpty()) return false;
            if (nextHost.equals(currentHost)) return true;
            if (playerUrlRules != null && playerUrlRules.isKnownMirrorHost(nextHost)) return true;
            // Актуальная обёртка Kinobox/SSPoisk (2026-09). Это рабочий player host,
            // в отличие от рекламных redirect-доменов beebounder/gorgeous/melbet.
            if (nextHost.startsWith("bulkikim.")) return true;
            if (nextHost.equals("villybizy.best") || nextHost.endsWith(".villybizy.best")
                    || nextHost.equals("villybizy.skin") || nextHost.endsWith(".villybizy.skin")
                    || nextHost.startsWith("villybizy.")) return true;
            if (nextHost.equals("fbphdplay.top") || nextHost.endsWith(".fbphdplay.top")) return true;
            if (nextHost.equals("stravers.live") || nextHost.endsWith(".stravers.live")) return true;
            if (nextHost.equals("vkvideo.cloud") || nextHost.endsWith(".vkvideo.cloud")) return true;
            if (nextHost.contains("alloha") || nextHost.contains("kodik")
                    || nextHost.contains("bazon") || nextHost.contains("collaps")
                    || nextHost.contains("videocdn") || nextHost.contains("video-cdn")) return true;

            // SSPoisk/Kinobox регулярно меняет зеркало wrapper-домена. Если redirect
            // сохраняет тот же /film/<id>/ или /series/<id>/, это продолжение той же
            // страницы фильма, а не рекламный уход. Не привязываемся к конкретному TLD.
            String currentId = extractNumericId(currentUrl);
            String nextId = extractNumericId(nextUrl);
            if (nextId.isEmpty()) nextId = watchQueryId(next);
            String currentPath = current.getPath() == null ? "" : current.getPath();
            String nextPath = next.getPath() == null ? "" : next.getPath();
            if (!currentId.isEmpty() && currentId.equals(nextId)) {
                boolean currentMoviePath = currentPath.matches("/(film|series)/\\d+/?");
                boolean nextMoviePath = nextPath.matches("/(film|series)/\\d+/?");
                if (currentMoviePath && nextMoviePath) return true;
                // 14.10: зеркало редиректит /film|series/<id>/ на /watch?id=<id>, часто по http.
                boolean nextWatchPath = "/watch".equals(nextPath) || "/watch/".equals(nextPath);
                if (nextWatchPath) return true;
            }

            // Неизвестный домен разрешаем по эвристике только через HTTPS.
            // Это сохраняет совместимость с новыми зеркалами, но не даёт
            // рекламному popup увести WebView на произвольный cleartext-сайт.
            String scheme = next.getScheme() == null ? "" : next.getScheme().toLowerCase(Locale.US);
            if (!"https".equals(scheme)) return false;

            String lower = nextUrl == null ? "" : nextUrl.toLowerCase(Locale.US);
            return lower.contains("/player") || lower.contains("/embed")
                    || lower.contains("iframe") || lower.contains("alloha")
                    || lower.contains("kodik") || lower.contains("bazon")
                    || lower.contains("collaps") || lower.contains("videocdn")
                    || lower.contains("video-cdn") || lower.contains("stream");
        } catch (Throwable ignored) {
            return false;
        }
    }

    private boolean isDirectPlayerPage(String rawUrl) {
        if (rawUrl == null || rawUrl.isEmpty()) return false;
        try {
            Uri uri = Uri.parse(rawUrl);
            String host = uri.getHost() == null ? "" : uri.getHost().toLowerCase(Locale.US);
            if (host.equals("theatre.stravers.live") || host.endsWith(".stravers.live")) return true;
            if (host.equals("vkvideo.cloud") || host.endsWith(".vkvideo.cloud")) return true;
            return host.contains("alloha") || host.contains("kodik") || host.contains("bazon")
                    || host.contains("collaps") || host.contains("videocdn")
                    || host.contains("video-cdn");
        } catch (Throwable ignored) {
            return false;
        }
    }

    private void prepareDirectPlayerPage(WebView web) {
        if (web == null) return;
        String js = "(function(){try{" +
                "var st=document.getElementById('__sidi_direct_style');" +
                "if(!st){st=document.createElement('style');st.id='__sidi_direct_style';" +
                "st.textContent='html,body{margin:0!important;padding:0!important;width:100%!important;height:100%!important;background:#000!important;overflow:hidden!important}' +" +
                "'video,iframe{max-width:none!important;max-height:none!important}html,body,video,*{cursor:default!important}';" +
                "(document.head||document.documentElement).appendChild(st);}" +
                "var v=document.querySelector('video');if(v){v.style.setProperty('width','100vw','important');" +
                "v.style.setProperty('height','100vh','important');v.style.setProperty('object-fit','contain','important');}" +
                "return 'direct-ready:'+(v?'video':'page');" +
                "}catch(e){return 'direct-error:'+String(e&&e.message||e);}})();";
        try {
            web.evaluateJavascript(js, result -> Log.i("SidiPlayer", "direct layout=" + result));
            handler.postDelayed(() -> {
                try { web.evaluateJavascript(js, null); } catch (Throwable ignored) {}
            }, 1500);
        } catch (Throwable error) {
            Log.w("SidiPlayer", "direct player layout failed", error);
        }
    }

    private void startPlayerIsolation(WebView web, BrowserTab tab, int attempt) {
        if (web == null || tab == null || tab.webView != web || tab.playerIsolated) return;
        String js = "(function(){try{" +
                "var bad=/(doubleclick|adservice|adsterra|exoclick|popads|onclick|banner|advert|vast|vpaid)/i;" +
                "var fs=document.querySelectorAll('iframe[src]'),f=null,best=-1,bestSrc='';" +
                "for(var i=0;i<fs.length;i++){var x=fs[i],src=x.src||x.getAttribute('src')||'';if(!src||bad.test(src))continue;" +
                "var r=x.getBoundingClientRect(),score=0;" +
                "if(/theatre\\.stravers\\.live/i.test(src))score=120;else if(/stravers\\.live/i.test(src))score=110;" +
                "else if(/alloha/i.test(src))score=100;else if(/kodik/i.test(src))score=90;else if(/bazon/i.test(src))score=85;" +
                "else if(/collaps/i.test(src))score=80;else if(/videocdn|video-cdn/i.test(src))score=75;" +
                "else if(/\\/(embed|player)(?:[\\/?#]|$)/i.test(src))score=45;" +
                "if(r.width>=480&&r.height>=250)score+=20;else if(r.width>=300&&r.height>=160)score+=8;" +
                "if(score>best){best=score;f=x;bestSrc=src;}}" +
                "if(!f||best<70)return 'waiting:'+fs.length+':'+best+':'+bestSrc;" +
                "var n=f;while(n&&n!==document.documentElement){" +
                "var p=n.parentElement;if(p){for(var j=0;j<p.children.length;j++){var c=p.children[j];" +
                "if(c!==n)c.style.setProperty('display','none','important');}}" +
                "n.style.setProperty('display','block','important');" +
                "n.style.setProperty('visibility','visible','important');" +
                "n.style.setProperty('opacity','1','important');" +
                "n.style.setProperty('transform','none','important');" +
                "n.style.setProperty('filter','none','important');" +
                "n.style.setProperty('overflow','visible','important');n=p;}" +
                "var h=document.documentElement,b=document.body;" +
                "var cs=document.getElementById('__sidi_cursor_style');if(!cs){cs=document.createElement('style');" +
                "cs.id='__sidi_cursor_style';cs.textContent='html,body,iframe,*{cursor:default!important}';" +
                "(document.head||document.documentElement).appendChild(cs);}" +
                "[h,b].forEach(function(e){if(!e)return;e.style.setProperty('margin','0','important');" +
                "e.style.setProperty('padding','0','important');e.style.setProperty('width','100%','important');" +
                "e.style.setProperty('height','100%','important');e.style.setProperty('overflow','hidden','important');" +
                "e.style.setProperty('background','#000','important');});" +
                "f.style.setProperty('position','fixed','important');f.style.setProperty('inset','0','important');" +
                "f.style.setProperty('left','0','important');f.style.setProperty('top','0','important');" +
                "f.style.setProperty('width','100vw','important');f.style.setProperty('height','100vh','important');" +
                "f.style.setProperty('min-width','100vw','important');f.style.setProperty('min-height','100vh','important');" +
                "f.style.setProperty('max-width','none','important');f.style.setProperty('max-height','none','important');" +
                "f.style.setProperty('border','0','important');f.style.setProperty('z-index','2147483647','important');" +
                "f.style.setProperty('pointer-events','auto','important');f.setAttribute('allowfullscreen','');" +
                "f.setAttribute('allow','autoplay; fullscreen; picture-in-picture');" +
                "window.__sidiPlayerIsolated=true;return 'isolated:'+best+':'+String(f.src||'');" +
                "}catch(e){return 'error:'+String(e&&e.message||e);}})();";
        try {
            web.evaluateJavascript(js, value -> {
                if (tab.webView != web || tab.playerIsolated) return;
                String result = value == null ? "" : value;
                if (result.contains("isolated:")) {
                    String playerUrl = extractIsolatedPlayerUrl(result);
                    Log.i("SidiPlayer", "player iframe isolated result=" + result);
                    if (shouldPromotePlayerFrame() && !tab.directPlayerPromotionTried
                            && isDirectPlayerPage(playerUrl)) {
                        tab.directPlayerPromotionTried = true;
                        tab.directPlayerUrl = playerUrl;
                        promotePlayerToMainFrame(web, tab, playerUrl);
                        return;
                    }
                    tab.playerIsolated = true;
                    hidePlayerShield(tab);
                    hidePlayerLoading(tab);
                    tab.playerReady = true;
                    handler.postDelayed(() -> refreshPlayerControls(tab, true), 250L);
                    handler.postDelayed(() -> refreshPlayerControls(tab, false), 1200L);
                    return;
                }
                if (result.contains("error:")) {
                    Log.w("SidiPlayer", "player isolation JS " + result);
                } else if (attempt % 20 == 0) {
                    Log.i("SidiPlayer", "player isolation wait attempt=" + attempt + " result=" + result);
                }
                int maxAttempts = tab.playerReady ? 18 : 90;
                if (attempt < maxAttempts) {
                    handler.postDelayed(() -> startPlayerIsolation(web, tab, attempt + 1), 800);
                } else {
                    // Если playback-ресурс уже работает, отсутствие доступного iframe
                    // не является ошибкой: provider мог спрятать его в закрытом shadow DOM.
                    Log.i("SidiPlayer", "player iframe isolation finished ready=" + tab.playerReady
                            + " url=" + web.getUrl());
                    hidePlayerShield(tab);
                    hidePlayerLoading(tab);
                    if (!tab.playerReady) {
                        Toast.makeText(MainActivity.this,
                                "Не удалось автоматически выделить плеер", Toast.LENGTH_LONG).show();
                    }
                }
            });
        } catch (Throwable error) {
            Log.e("SidiPlayer", "cannot run player isolation", error);
            int maxAttempts = tab.playerReady ? 18 : 90;
            if (attempt < maxAttempts) {
                handler.postDelayed(() -> startPlayerIsolation(web, tab, attempt + 1), 800);
            }
        }
    }

    private String extractIsolatedPlayerUrl(String result) {
        if (result == null) return "";
        String value = result.trim();
        if (value.startsWith("\"") && value.endsWith("\"") && value.length() >= 2) {
            try {
                value = new JSONTokener(value).nextValue().toString();
            } catch (Throwable ignored) {
                value = value.substring(1, value.length() - 1);
            }
        }
        int marker = value.indexOf("isolated:");
        if (marker < 0) return "";
        int scoreEnd = value.indexOf(':', marker + "isolated:".length());
        if (scoreEnd < 0 || scoreEnd + 1 >= value.length()) return "";
        return value.substring(scoreEnd + 1).trim();
    }

    private void promotePlayerToMainFrame(WebView web, BrowserTab tab, String playerUrl) {
        if (web == null || tab == null || playerUrl == null || playerUrl.isEmpty()) return;
        String referer = tab.wrapperUrl == null || tab.wrapperUrl.isEmpty()
                ? web.getUrl() : tab.wrapperUrl;
        Map<String, String> headers = new LinkedHashMap<>();
        if (referer != null && !referer.isEmpty()) headers.put("Referer", referer);
        Log.i("SidiPlayer", "promoting player iframe to main frame url=" + playerUrl
                + " referer=" + referer);
        showPlayerShield(tab, "Открываем плеер…");
        showPlayerLoading(tab);
        adBlocker.allowSessionUrl(playerUrl);
        handler.post(() -> {
            if (tab.webView != web) return;
            try {
                web.loadUrl(playerUrl, headers);
            } catch (Throwable error) {
                Log.e("SidiPlayer", "direct player promotion failed", error);
                fallbackToWrapperPlayer(web, tab, "promotion-exception");
            }
        });
    }

    private boolean fallbackToWrapperPlayer(WebView web, BrowserTab tab, String reason) {
        if (web == null || tab == null || tab.directPlayerFallbackUsed) return false;
        String wrapper = tab.wrapperUrl == null ? "" : tab.wrapperUrl.trim();
        if (wrapper.isEmpty() || isDirectPlayerPage(wrapper)) return false;
        tab.directPlayerFallbackUsed = true;
        tab.directPlayerPromotionTried = true;
        tab.playerIsolated = false;
        Log.w("SidiPlayer", "direct player fallback to wrapper reason=" + reason
                + " wrapper=" + wrapper);
        showPlayerShield(tab, "Возвращаем совместимый режим…");
        showPlayerLoading(tab);
        handler.postDelayed(() -> {
            if (tab.webView == web) web.loadUrl(wrapper);
        }, 350L);
        return true;
    }

    private void showPlayerShield(BrowserTab tab, String message) {
        if (tab == null || tab.interactionShield == null) return;
        tab.interactionShield.setText(message == null ? "" : message);
        tab.interactionShield.setVisibility(View.VISIBLE);
        tab.interactionShield.bringToFront();
        if (tab.loadingIndicator != null) tab.loadingIndicator.bringToFront();
    }

    private void hidePlayerShield(BrowserTab tab) {
        if (tab != null && tab.interactionShield != null) {
            tab.interactionShield.setVisibility(View.GONE);
        }
        if (tab != null && tab.webView != null) {
            focusPlayerInput();
            focusPlayerFrame(tab.webView);
        }
    }

    private void installAdPickerFrameSupport(WebView web) {
        if (web == null) return;
        final String js = "(function(){try{" +
                "if(window.__sidiFramePicker1317)return;window.__sidiFramePicker1317=true;" +
                "if(/stravers\\.live/.test(String(location.hostname||''))&&!window.__sidiShowLoadingShim){window.__sidiShowLoadingShim=1;if(typeof window.showLoading!=='function')window.showLoading=function(){};if(typeof window.hideLoading!=='function')window.hideLoading=function(){};}" +
                "if(/stravers\\.live/.test(String(location.hostname||''))&&!window.__sidiShortAdTimer){window.__sidiShortAdTimer=1;try{var __st=window.setTimeout;window.setTimeout=function(fn,ms){if(typeof ms==='number'&&ms>=25000&&ms<=120000){try{console.log('[Sidi] shorten-ad-timeout '+ms);}catch(z){}ms=200;}return __st.apply(this,arguments);};}catch(z){}}" +
                "if(/stravers\\.live|obrut\\.show/.test(String(location.hostname||''))&&!window.__sidiKeepPlay){window.__sidiKeepPlay=1;var __sp=HTMLVideoElement.prototype,__op=__sp.pause,__oy=__sp.play;__sp.play=function(){this.__sidiPlayAt=Date.now();return __oy.apply(this,arguments);};__sp.pause=function(){var age=Date.now()-(this.__sidiPlayAt||0),d=this.duration;if(this.classList&&this.classList.contains('allplay__video')&&age>0&&age<5000&&(this.currentTime||0)<2&&(!isFinite(d)||d>200))return;return __op.apply(this,arguments);};}" +
                "if(/stravers\\.live|shortener2\\.link|nextembed\\.ws/.test(String(location.hostname||''))&&!window.__sidiSkipAdWait){window.__sidiSkipAdWait=1;var __n=0,__tick=setInterval(function(){__n++;try{var body=document.body?String(document.body.innerText||''):'';if(/Продолжить просмотр/.test(body)){var btns=document.querySelectorAll('button,div,span,a');for(var i=0;i<btns.length;i++){var t=String(btns[i].innerText||'').replace(/\\s+/g,' ').trim();if(t==='Продолжить просмотр'){try{console.log('[Sidi] skip-ad continue');}catch(z){}btns[i].click();clearInterval(__tick);break;}}}}catch(e){}if(__n>240)clearInterval(__tick);},250);}" +
                "if(/stravers\\.live|shortener2\\.link|nextembed\\.ws/.test(String(location.hostname||''))&&!window.__sidiKickPlay){window.__sidiKickPlay=1;var __k=0,__kt=setInterval(function(){__k++;try{var v=document.querySelector('video.allplay__video,video');if(!v)return;var d=v.duration;if(v.paused&&v.readyState>=2&&isFinite(d)&&d>30&&(v.currentTime||0)<1){var b=document.querySelector('[data-allplay=\"play\"],button[aria-label*=\"Play\" i],button[aria-label*=\"Воспр\" i],.vds-play-button');try{console.log('[Sidi] kick-play');}catch(z){}if(b)b.click();else v.play();clearInterval(__kt);}}catch(e){}if(__k>20)clearInterval(__kt);},700);}" +
                "if(!window.__sidiAllVid){window.__sidiAllVid=1;setInterval(function(){var host=String(location.hostname||'');if(!/moviead55|aj2635|beebounder/i.test(host))return;try{document.querySelectorAll('video').forEach(function(v){try{v.pause();v.muted=true;}catch(e){}});}catch(e){}try{document.documentElement.style.setProperty('display','none','important');}catch(e){}},2000);}" +
                "if(!window.__sidiStopMenuRaf){window.__sidiStopMenuRaf=1;var __mh=String(location.hostname||'');if(!/stravers\\.live|obrut\\.show|shortener2\\.link|nextembed\\.ws/.test(__mh)){var __raf=window.requestAnimationFrame.bind(window);window.requestAnimationFrame=function(cb){try{var s=Function.prototype.toString.call(cb);if(s&&s.indexOf('kinobox__menuBody')>=0)return 0;}catch(e){}return __raf(cb);};}}" +
                /* 13.29: Stravers iframe only. Hide the ad layer, never the movie video or controls. */
                "function straversFrame(){try{var h=String(location.hostname||'').toLowerCase();return h==='stravers.live'||h.endsWith('.stravers.live');}catch(x){return false;}}" +
                "function hideStraversAds(){if(!straversFrame())return 0;var n=0;" +
                "function hasMovie(e){try{return !!(e&&e.querySelector&&e.querySelector('video.allplay__video'));}catch(x){return false;}}" +
                "function hide(e){if(!e||hasMovie(e)||e.getAttribute('data-sidi-stravers-ad'))return;var t=String(e.tagName||'').toLowerCase();if(t==='video'||t==='audio')return;var cls='';try{cls=typeof e.className==='string'?e.className:String(e.className&&e.className.baseVal||'');}catch(x){return;}if(cls.indexOf('allplay__video')>=0||cls.indexOf('allplay__control')>=0)return;var adBox=t==='div'&&((e.classList&&e.classList.contains('rmp-ad-container'))||cls.indexOf('allplay__ads--')>=0);if(!adBox)return;try{e.style.setProperty('display','none','important');e.style.setProperty('visibility','hidden','important');e.style.setProperty('pointer-events','none','important');e.setAttribute('data-sidi-stravers-ad','1');if(e.querySelectorAll){var vids=e.querySelectorAll('video');for(var i=0;i<vids.length;i++){var v=vids[i];if(v.classList&&v.classList.contains('allplay__video'))continue;try{v.pause();}catch(z){}}}n++;}catch(x){}}" +
                "try{document.querySelectorAll('div.rmp-ad-container,div[class*=\"allplay__ads--\"]').forEach(hide);}catch(x){}return n;}" +
                "if(straversFrame()&&!window.__sidiStraversAd1329){window.__sidiStraversAd1329=true;var runS=function(){try{hideStraversAds();}catch(x){}};runS();if(!window.__sidiStraversAdTick)window.__sidiStraversAdTick=setInterval(runS,2000);}" +
                "function reportStraversPlayhead(){if(!straversFrame())return;try{var v=document.querySelector('video.allplay__video');if(!v)return;var t=v.currentTime||0,d=v.duration;if(!(t>2)||!isFinite(d)||!(d>60)||t>=d)return;var now=Date.now();if(window.__sidiPhAt&&now-window.__sidiPhAt<3000)return;window.__sidiPhAt=now;if(window.SidiAdPicker&&SidiAdPicker.playhead)SidiAdPicker.playhead(String(Math.floor(t)),String(Math.floor(d)));}catch(x){}}" +
                "if(straversFrame()&&!window.__sidiStraversPlayhead1401){window.__sidiStraversPlayhead1401=true;setInterval(reportStraversPlayhead,3000);try{document.addEventListener('timeupdate',function(ev){var n=ev&&ev.target;if(n&&n.classList&&n.classList.contains('allplay__video'))reportStraversPlayhead();},true);document.addEventListener('pause',function(ev){var n=ev&&ev.target;if(!(n&&n.classList&&n.classList.contains('allplay__video')))return;window.__sidiPhAt=0;reportStraversPlayhead();},true);}catch(x){}}" +
                "function allplayHost(){try{var h=String(location.hostname||'').toLowerCase();return /stravers\\.live|shortener2\\.link|nextembed\\.ws|obrut\\.show|videotoday|alloha|allplay/.test(h);}catch(x){return false;}}" +
                "function cleanChoiceText(t){t=String(t||'').replace(/\\s+/g,' ').trim();if(!t||t.length>80)return '';if(/undefined|\\bnull\\b/i.test(t))return '';if(/^(play|pause|settings|fullscreen|mute|volume|pip|live|auto|hls|none|n\\/a|unknown|озвучка|перевод|сезон|серия|плеер|—|-|–|−|\\d{1,2}:\\d{2}(:\\d{2})?|\\d{3,4}p)$/i.test(t))return '';if(/^озвучка/i.test(t)&&t.indexOf(' ')<0)return '';if(/вернут|предыдущ|меню|закрыть|назад на|воспроизвест|перезагруз|ошибк|\\(space\\)/i.test(t))return '';return t;}" +
                "function readUrlChoice(){var o={translation:'',season:0,episode:0};try{var p=new URLSearchParams(String(location.search||''));function num(){for(var i=0;i<arguments.length;i++){var v=parseInt(p.get(arguments[i])||'',10);if(isFinite(v)&&v>0&&v<10000)return v;}return 0;}o.season=num('season','s');o.episode=num('episode','e');var path=String(location.pathname||'');if(!o.season){var sm=path.match(/season\\/(\\d+)/i);if(sm)o.season=parseInt(sm[1],10);}if(!o.episode){var em=path.match(/episode\\/(\\d+)/i);if(em)o.episode=parseInt(em[1],10);}var tr=p.get('translation')||p.get('voice')||p.get('audio')||'';if(tr&&!/^\\d+$/.test(tr))o.translation=cleanChoiceText(tr);}catch(x){}return o;}" +
                "function absorbChoice(o,t,ctx){var raw=String(t||'').replace(/\\s+/g,' ').trim();ctx=String(ctx||'');var sm=raw.match(/(?:сезон|season)\\s*(\\d{1,3})/i);var em=raw.match(/(?:серия|episode|эпизод)\\s*(\\d{1,4})/i);if(sm){o.season=parseInt(sm[1],10);return;}if(em){o.episode=parseInt(em[1],10);return;}t=cleanChoiceText(raw);if(!t)return;if(/озвуч|перевод|translation|voice|dub|audio/i.test(ctx+' '+t)&&t.length<60&&!/^\\d+$/.test(t)&&!/\\d{3,4}p/i.test(t)){o.translation=t;return;}if(/^\\d{1,3}$/.test(t)){var n=parseInt(t,10);if(/сезон|season/i.test(ctx)&&n<80)o.season=n;else if(/сери|episode|эпизод/i.test(ctx)&&n<400)o.episode=n;}}" +
                "function scanDomChoice(o){try{var bestS={n:0,y:1e9,x:1e9},bestE={n:0,y:1e9,x:1e9},bestTr={t:'',score:0,y:1e9,x:1e9};function better(a,r){return r.top<a.y-6||(Math.abs(r.top-a.y)<6&&r.left<a.x);}var nodes=document.querySelectorAll('button,select,[role=button],[data-allplay],.allplay__control,.allplay__control__value,.allplay__menu__value,span,div');var lim=Math.min(nodes.length,700);for(var i=0;i<lim;i++){var e=nodes[i];var t=String(e.innerText||e.textContent||e.getAttribute('title')||e.getAttribute('aria-label')||e.value||'').replace(/\\s+/g,' ').trim();if(!t||t.length>40)continue;var r=null;try{r=e.getBoundingClientRect();}catch(z){}if(!r||r.width<8||r.height<8||r.bottom<0||r.top>(window.innerHeight||0)||r.left>(window.innerWidth||0))continue;if(r.width>280||r.height>72)continue;var sm=t.match(/^(?:сезон|season)\\s+(\\d{1,3})$/i);var em=t.match(/^(?:серия|episode|эпизод)\\s+(\\d{1,4})$/i);if(sm&&better(bestS,r))bestS={n:parseInt(sm[1],10),y:r.top,x:r.left};else if(em&&better(bestE,r))bestE={n:parseInt(em[1],10),y:r.top,x:r.left};else{var tr=cleanChoiceText(t);if(!tr)continue;var l=tr.toLowerCase(),score=0;if(/tvshows|lostfilm|kubik|newstudio|дубляж|многоголос/.test(l))score=3;else if(/original|оригинал|\\([^)]{3,}\\)/.test(l))score=2;else if(/озвуч|перевод/.test(l))score=1;if(score>bestTr.score||(score===bestTr.score&&score>0&&better(bestTr,r)))bestTr={t:tr,score:score,y:r.top,x:r.left};}}if(bestS.n)o.season=bestS.n;if(bestE.n)o.episode=bestE.n;if(bestTr.score>0)o.translation=bestTr.t;}catch(x){}}" +
                "function readAllplayChoice(){var o=readUrlChoice();try{document.querySelectorAll('[data-allplay]').forEach(function(e){var k=String(e.getAttribute('data-allplay')||'').toLowerCase();var t=String(e.innerText||e.textContent||'').replace(/\\s+/g,' ').trim();var nm=t.match(/(\\d{1,4})/);var n=nm?parseInt(nm[1],10):0;if(/season/.test(k)&&n>0)o.season=n;else if(/episode/.test(k)&&n>0)o.episode=n;else if(/voice|translat|audio|dub|sound/.test(k)){t=cleanChoiceText(t);if(t)o.translation=t;}});document.querySelectorAll('.allplay__control').forEach(function(e){var ctx=String(e.getAttribute('data-allplay')||'')+' '+(typeof e.className==='string'?e.className:'');absorbChoice(o,e.innerText||e.textContent||e.getAttribute('title')||'',ctx);});var nodes=document.querySelectorAll('[aria-checked=\\\"true\\\"],[aria-selected=\\\"true\\\"],[aria-pressed=\\\"true\\\"],.allplay__control.active,.allplay__control--active,[class*=selected],[class*=current],[data-season],[data-episode]');var lim=Math.min(nodes.length,100);for(var i=0;i<lim;i++){var e=nodes[i];var t=e.innerText||e.textContent||e.getAttribute('title')||e.getAttribute('aria-label')||'';var ctx=((typeof e.className==='string'?e.className:'')+' '+(e.getAttribute('data-allplay')||'')+' '+((e.parentElement&&e.parentElement.innerText)||'')).slice(0,240);absorbChoice(o,t,ctx);var ds=parseInt(e.getAttribute('data-season')||'',10);var de=parseInt(e.getAttribute('data-episode')||'',10);if(isFinite(ds)&&ds>0)o.season=ds;if(isFinite(de)&&de>0)o.episode=de;}document.querySelectorAll('.allplay__menu__value,.allplay__control__title,.allplay__control__value').forEach(function(v){absorbChoice(o,v.innerText||v.textContent||'', (v.parentElement&&v.parentElement.innerText)||'');});scanDomChoice(o);}catch(x){}return o;}" +
                "function shouldReadChoice(){if(allplayHost())return true;try{if(document.querySelector('video.allplay__video,[data-allplay],.allplay__control'))return true;var t=String((document.body&&document.body.innerText)||'');if(/сезон\\s+\\d/i.test(t)&&/сери[яи]\\s+\\d/i.test(t)&&document.querySelector('video,button,select'))return true;}catch(x){}return false;}" +
                "function reportAllplayChoice(){try{var host=String(location.hostname||'').toLowerCase();if(/moviead55|aj2635|buzzoola|beebounder|adriver|traffaret/.test(host))return;if(!shouldReadChoice())return;var o=readAllplayChoice();try{var title=String(document.title||'');var tm=title.match(/(\\d+)\\s*(?:сезон|season)[\\s\\S]{0,24}?(\\d+)\\s*(?:сери|episode|эпизод)/i);if(tm){if(!o.season)o.season=parseInt(tm[1],10);if(!o.episode)o.episode=parseInt(tm[2],10);}var se=title.match(/s(\\d{1,2})e(\\d{1,3})/i);if(se){if(!o.season)o.season=parseInt(se[1],10);if(!o.episode)o.episode=parseInt(se[2],10);}}catch(z){}var now=Date.now();var sig=[o.translation||'',o.season||0,o.episode||0].join('|');if(window.__sidiChSig===sig&&window.__sidiChAt&&now-window.__sidiChAt<2500)return;window.__sidiChSig=sig;window.__sidiChAt=now;try{console.log('[Sidi] allplay-choice '+JSON.stringify({host:host,translation:o.translation||'',season:o.season||0,episode:o.episode||0,n:document.querySelectorAll('.allplay__control,[data-allplay],button,select').length,sample:String((document.body&&document.body.innerText)||'').replace(/\\s+/g,' ').slice(0,140)}));}catch(z){}if(window.SidiAdPicker&&SidiAdPicker.choice)SidiAdPicker.choice(String(o.translation||''),String(o.season||0),String(o.episode||0),'live');}catch(x){}}" +
                "if(!window.__sidiAllplayChoice1407){window.__sidiAllplayChoice1407=true;var bootChoice=function(){try{reportAllplayChoice();}catch(x){}};bootChoice();setInterval(bootChoice,2000);try{document.addEventListener('click',function(){setTimeout(bootChoice,80);},true);}catch(x){}try{document.addEventListener('DOMContentLoaded',bootChoice);}catch(x){}}" +
                "var __ph=String(location.hostname||'').toLowerCase();" +
                "if(/stravers\\.live|obrut\\.show|nextembed\\.ws|shortener2\\.link|videotoday\\.site|alloha|kodik|voidboost|videocdn|collaps|hdvb/.test(__ph)){" +
                "if(!window.__sidiTurboAdTick){window.__sidiTurboAdTick=setInterval(function(){try{if(typeof reportAllplayChoice==='function')reportAllplayChoice();document.querySelectorAll('iframe[src*=\\\"aj2635\\\"],iframe[src*=\\\"moviead55\\\"],.rmp-ad-container,.rmp-ad-overlay,.rmp-vast-container,.rmp-vpaid-container,[class*=\\\"allplay__ads--\\\"]').forEach(function(e){if(!e||e.getAttribute('data-sidi-ad-hidden')||(e.classList&&e.classList.contains('allplay__video')))return;if(e.querySelector&&e.querySelector('video.allplay__video'))return;var tag=String(e.tagName||'').toLowerCase();var src=tag==='iframe'?String(e.src||e.getAttribute('src')||''):'';try{e.setAttribute('data-sidi-ad-hidden','1');e.style.setProperty('display','none','important');e.style.setProperty('visibility','hidden','important');e.style.setProperty('pointer-events','none','important');}catch(z){}if(tag==='iframe'&&/moviead55|aj2635/i.test(src)){try{e.remove();}catch(z){}}if(!e.querySelectorAll)return;var vids=e.querySelectorAll('video');for(var i=0;i<vids.length;i++){var v=vids[i];if(v.classList&&v.classList.contains('allplay__video'))continue;try{v.pause();}catch(z){}}});if(/stravers\\.live|obrut\\.show/.test(location.hostname||'')){document.querySelectorAll('iframe').forEach(function(f){var s=String(f.src||f.getAttribute('src')||'');if(/videotoday|filmskino|moviead55|aj2635|beebounder/i.test(s)){try{f.remove();}catch(err){}}});}}catch(x){}},2000);}return;}" +
                "function playerUrl(u){u=String(u||'').toLowerCase();return /stravers\\.live|bulkikim|villybizy|alloha|kodik|voidboost|videocdn|collaps|hdvb|nextembed\\.ws|shortener2\\.link|videotoday\\.site|obrut\\.show/.test(u);}" +
                "function isAdFrameHost(){try{var h=String(location.hostname||'').toLowerCase();if(playerUrl(location.href||''))return false;return /moviead55|buzzoola|traffaret|adriver|video-mech|betweendigital|vqserve|ussp\\.io|showjet|skcrtxr|adlook|bidster|aj2635|prestreamnos|moe\\.video/.test(h);}catch(x){return false;}}" +
                "function known(e){try{return e&&e.closest?e.closest('#movie_video,#tgWrapper,#TopAdMb,.adDown,.topAdPad,.adlook-pc-wrapper,.adlook-mob-wrapper,.adlk-sticky,.adlk-content,.adlk-player-host,.rmp-vpaid-container,.rmp-ad-container,.rmp-ad-overlay,.rmp-vast-container,[id^=ad-element],[class^=rb-adman-],iframe[src*=\\\"traffaret\\\"],iframe[src*=\\\"adriver\\\"],iframe[src*=\\\"moviead55\\\"],iframe[src*=\\\"buzzoola\\\"],iframe[src*=\\\"video-mech\\\"],iframe[src*=\\\"betweendigital\\\"],iframe[src*=\\\"go/bn\\\"],[class*=\\\"popup\\\"],[class*=\\\"banner\\\"],[class*=\\\"advert\\\"],[class*=\\\"preroll\\\"],[class*=\\\"vpaid\\\"],[class*=\\\"vast\\\"]'):null;}catch(x){return null;}}" +
                /* 13.18: ad iframes (moviead55/…) — not Turbo/obrut.player embeds */
                "function protectedNode(e){if(!e)return true;if(known(e))return false;var t=(e.tagName||'').toLowerCase();if(t==='html'||t==='body')return true;if((t==='video'||t==='audio')&&!isAdFrameHost())return true;if(t==='iframe')return playerUrl(e.src||e.getAttribute('src')||'');try{if(!isAdFrameHost()&&e.closest('video,audio'))return true;}catch(x){}return false;}" +
                "function adFramePickTarget(raw){try{var k=known(raw);if(k)return overlayRoot(k);var n=raw,best=null;while(n&&n!==document.documentElement){var t=(n.tagName||'').toLowerCase();if(t&&t!=='video'&&t!=='audio'&&t!=='source'&&t!=='html'){try{var r=n.getBoundingClientRect();if(r&&r.width>40&&r.height>40){best=n;if(t==='body')break;}}catch(z){}}n=n.parentElement;}if(best){var o=overlayRoot(best);if(o&&String(o.tagName||'').toLowerCase()!=='html')return o;if(String(best.tagName||'').toLowerCase()!=='html')return best;}var kids=document.body?document.body.children:[];for(var i=0;i<kids.length;i++){try{var rr=kids[i].getBoundingClientRect();if(rr.width>80&&rr.height>80)return kids[i];}catch(z){}}return null;}catch(x){return null;}}" +
                "function externalLink(e){try{var a=e.closest&&e.closest('a[href]');if(!a&&e.querySelector)a=e.querySelector('a[href]');if(!a)return null;var u=new URL(a.getAttribute('href')||a.href||'',location.href);if(!/^https?:$/.test(u.protocol)||u.hostname===location.hostname)return null;if(playerUrl(u.href))return null;return a;}catch(x){return null;}}" +
                "function overlayRoot(e){var link=externalLink(e),n=e,best=e,screen=Math.max(1,innerWidth*innerHeight),i=0;while(n&&n!==document.body&&i<10){if(n!==e&&protectedNode(n))break;try{var c=getComputedStyle(n),r=n.getBoundingClientRect(),a=r.width*r.height,cls=String((n.id||'')+' '+(n.className||'')).toLowerCase(),close=!!(n.querySelector&&n.querySelector('[class*=close],[class*=cross],[aria-label*=close],[aria-label*=закры],button'));var adish=/ad|advert|banner|promo|popup|preroll|vast|vpaid|allplay/.test(cls);if(r.width>24&&r.height>24&&a<screen*.92){if((adish||link||close)&&(c.position==='fixed'||c.position==='sticky'||c.position==='absolute'||a>screen*.08))best=n;}}catch(x){}n=n.parentElement;i++;}return best;}" +
                "function choose(e){if(!e)return null;var k=known(e);if(k)return overlayRoot(k);if(protectedNode(e))return null;var ext=externalLink(e);if(ext)return overlayRoot(e);var n=e,best=e,screen=Math.max(1,innerWidth*innerHeight),i=0;while(n&&n!==document.body&&i<8){if(n!==e&&protectedNode(n))break;try{var c=getComputedStyle(n),r=n.getBoundingClientRect(),a=r.width*r.height;if(r.width>18&&r.height>18&&a<screen*.78){if((c.position==='fixed'||c.position==='sticky')&&a>1200)return n;best=n;}}catch(x){}n=n.parentElement;i++;}return best;}" +
                "function esc(v){try{return CSS.escape(v);}catch(x){return String(v).replace(/[^a-zA-Z0-9_-]/g,function(c){return '\\\\'+c;});}}" +
                "function attr(n,v){return '['+n+'=\\\"'+String(v).replace(/\\\\/g,'\\\\\\\\').replace(/\\\"/g,'\\\\\\\"')+'\\\"]';}" +
                "function stableKnownSelector(e){try{if(!e)return '';if(e.id==='movie_video'||e.id==='tgWrapper'||e.id==='TopAdMb')return '#'+esc(e.id);if(e.matches('.topAdPad'))return 'div.topAdPad';if(e.matches('.rmp-vpaid-container'))return '.rmp-vpaid-container';if(e.matches('.rmp-ad-container'))return '.rmp-ad-container';if(e.matches('.rmp-ad-overlay'))return '.rmp-ad-overlay';if(e.matches('.rmp-vast-container'))return '.rmp-vast-container';var cls=[];try{Array.prototype.forEach.call(e.classList,function(c){if(cls.length<2&&c.length<60&&/^[a-zA-Z_-][a-zA-Z0-9_-]*$/.test(c)&&/ad|advert|banner|promo|popup|overlay|preroll|vast|vpaid|sponsor|allplay|creative/i.test(c))cls.push(c);});}catch(z){}if(cls.length)return e.tagName.toLowerCase()+'.'+cls.map(esc).join('.');var id=e.id||'';var m=id.match(/^([A-Za-z]{4,8})[0-9]{12,}$/);if(m)return '[id^=\"'+esc(m[1])+'\"]';}catch(x){}return '';}" +
                "function selector(e){var stable=stableKnownSelector(e);if(stable)return stable;if(e.id&&e.id.length<100)return '#'+esc(e.id);if((e.tagName||'').toLowerCase()==='iframe'&&e.getAttribute('src')){var q='iframe'+attr('src',e.getAttribute('src'));try{if(document.querySelectorAll(q).length<=2)return q;}catch(x){}}var attrs=['data-testid','data-id','data-ad','aria-label','title'];for(var ai=0;ai<attrs.length;ai++){var av=e.getAttribute&&e.getAttribute(attrs[ai]);if(av&&av.length<120){var q=e.tagName.toLowerCase()+attr(attrs[ai],av);try{if(document.querySelectorAll(q).length<=4)return q;}catch(x){}}}var parts=[],n=e,d=0;while(n&&n.nodeType===1&&d<7&&n!==document.body){var part=n.tagName.toLowerCase(),cs=[];try{Array.prototype.forEach.call(n.classList,function(c){if(cs.length<3&&c.length<40&&/^[a-zA-Z_-][a-zA-Z0-9_-]*$/.test(c)&&!/[0-9a-f]{8,}/i.test(c))cs.push(c);});}catch(x){}if(cs.length)part+='.'+cs.map(esc).join('.');else if(n.parentElement){var same=Array.prototype.filter.call(n.parentElement.children,function(x){return x.tagName===n.tagName;});if(same.length>1)part+=':nth-of-type('+(same.indexOf(n)+1)+')';}parts.unshift(part);try{if(document.querySelectorAll(parts.join(' > ')).length===1)break;}catch(x){}n=n.parentElement;d++;}return parts.join(' > ');}" +
                "function hrefFor(e){try{if((e.tagName||'').toLowerCase()==='iframe')return new URL(e.getAttribute('src')||e.src||'',location.href).href;var a=e.tagName==='A'?e:e.querySelector('a[href]');return a?new URL(a.getAttribute('href')||a.href||'',location.href).href:'';}catch(x){return '';}}" +
                "function norm(v){return String(v||'').replace(/\\s+/g,' ').trim();}" +
                "function hide(e,id){try{if(!e||protectedNode(e))return false;e.setAttribute('data-sidi-manual-hidden','1');if(id)e.setAttribute('data-sidi-manual-rule',id);e.style.setProperty('display','none','important');e.style.setProperty('visibility','hidden','important');e.style.setProperty('pointer-events','none','important');return true;}catch(x){return false;}}" +
                "function hrefOf(a){try{return new URL(a.getAttribute('href')||a.href||'',location.href).href;}catch(x){return a.href||'';}}" +
                "function fallbackRoot(e){var k=known(e);if(k)return overlayRoot(k);return overlayRoot(e);}" +
                "function applyRules(){try{var raw=SidiAdPicker.rulesForHost(location.hostname||'');if(!raw)return 0;var rules=JSON.parse(raw),st=document.getElementById('__sidi_manual_css_1310');if(!st){st=document.createElement('style');st.id='__sidi_manual_css_1310';(document.head||document.documentElement).appendChild(st);}var total=0;rules.forEach(function(r){try{if(r.selector)st.sheet.insertRule(r.selector+'{display:none!important;visibility:hidden!important;pointer-events:none!important}',st.sheet.cssRules.length);}catch(x){}var hit=0;try{document.querySelectorAll(r.selector).forEach(function(e){if(hide(e,r.id)){hit++;total++;}});}catch(x){}if(!hit&&r.href){try{document.querySelectorAll('a[href]').forEach(function(a){if(hrefOf(a)===r.href&&hide(fallbackRoot(a),r.id)){hit++;total++;}});}catch(x){}}if(!hit&&r.text&&r.text.length>=4){try{var tags=r.tag?document.getElementsByTagName(r.tag):document.querySelectorAll('a,button,div,span');for(var i=0;i<tags.length&&i<2500;i++){var e=tags[i];if(norm(e.innerText)===r.text&&hide(fallbackRoot(e),r.id)){hit++;total++;break;}}}catch(x){}}});if(rules.length&&!window.__sidiManualRuleObserver1310){window.__sidiManualRuleObserver1310=true;var pending=false;new MutationObserver(function(){if(pending)return;pending=true;setTimeout(function(){pending=false;applyRules();},120);}).observe(document.documentElement||document,{childList:true,subtree:true});}return total;}catch(x){return 0;}}" +
                "function active(){try{return !!SidiAdPicker.isActive();}catch(x){return false;}}" +
                "var box=null;function ensureBox(){if(box&&box.isConnected)return box;box=document.createElement('div');box.style.cssText='position:fixed;display:none;pointer-events:none;z-index:2147483647;border:4px solid #ffcc00;background:rgba(255,204,0,.08);box-sizing:border-box';(document.documentElement||document.body).appendChild(box);return box;}" +
                "function show(e){var b=ensureBox();if(!e){b.style.display='none';return;}try{var r=e.getBoundingClientRect();b.style.left=r.left+'px';b.style.top=r.top+'px';b.style.width=r.width+'px';b.style.height=r.height+'px';b.style.display='block';}catch(x){b.style.display='none';}}" +
                "function protectedPlayerFrameTarget(t){try{return t&&String(t.tagName||'').toLowerCase()==='iframe'&&playerUrl(t.src||t.getAttribute('src')||'');}catch(x){return false;}}" +
                "function visualAt(x,y,raw){try{var root=document.body||document.documentElement,all=root?root.querySelectorAll('*'):[],best=null,bestScore=-1e9,screen=Math.max(1,innerWidth*innerHeight),lim=Math.min(all.length,5000);for(var i=0;i<lim;i++){var e=all[i];if(!e||e===box)continue;var tag=String(e.tagName||'').toLowerCase();if(!tag||/^(html|body|script|style|meta|link|video|audio|source)$/.test(tag))continue;var r;try{r=e.getBoundingClientRect();}catch(z){continue;}if(!r||r.width<18||r.height<18||x<r.left||x>r.right||y<r.top||y>r.bottom)continue;var c;try{c=getComputedStyle(e);}catch(z){continue;}if(!c||c.display==='none'||c.visibility==='hidden'||parseFloat(c.opacity||'1')<.02)continue;var area=r.width*r.height;if(area>screen*.96)continue;var meta=String((e.id||'')+' '+(e.className||'')+' '+((e.getAttribute&&e.getAttribute('role'))||'')).toLowerCase();var adish=/ad|advert|banner|promo|popup|overlay|preroll|vast|vpaid|sponsor|allplay|creative/.test(meta);var k=known(e),ext=externalLink(e),pn=c.pointerEvents==='none',pos=c.position==='fixed'||c.position==='sticky'||c.position==='absolute';var hasVideo=false;try{hasVideo=!!(e.querySelector&&e.querySelector('video,audio'));}catch(z){}if(hasVideo&&!k&&!adish&&!ext)continue;if(protectedNode(e)&&!k&&!adish&&!ext&&!pn)continue;var zi=parseInt(c.zIndex,10);if(!isFinite(zi))zi=0;var close=false;try{close=!!(e.querySelector&&e.querySelector('[class*=close],[class*=cross],[aria-label*=close],[aria-label*=закры],button'));}catch(z){}var score=0;if(k)score+=8000;if(adish)score+=5200;if(ext)score+=3800;if(pn)score+=2600;if(pos)score+=1400;if(close)score+=700;score+=Math.min(1400,Math.max(0,zi)/4);var frac=area/screen;if(frac>.025&&frac<.82)score+=900-Math.abs(frac-.30)*700;if(raw&&e===raw)score-=1200;if(raw&&e.contains&&e.contains(raw))score+=120;if(score>bestScore){best=e;bestScore=score;}}if(best){var rr=overlayRoot(best);if(rr&&!protectedNode(rr))return rr;return best;}return choose(raw);}catch(z){return choose(raw);}}" +
                "function guard(ev){if(!active())return;if(protectedPlayerFrameTarget(ev.target))return;ev.preventDefault();ev.stopPropagation();if(ev.stopImmediatePropagation)ev.stopImmediatePropagation();}" +
                "document.addEventListener('pointerdown',guard,true);document.addEventListener('mousedown',guard,true);document.addEventListener('contextmenu',guard,true);" +
                "var __sidiVisualAt=0,__sidiVisualEl=null;document.addEventListener('mousemove',function(ev){if(!active()){if(box)box.style.display='none';return;}var now=Date.now();if(now-__sidiVisualAt>180){__sidiVisualAt=now;__sidiVisualEl=visualAt(ev.clientX,ev.clientY,ev.target);}show(__sidiVisualEl||choose(ev.target));},true);" +
                "document.addEventListener('click',function(ev){if(!active())return;var raw=ev.target;ev.preventDefault();ev.stopPropagation();if(ev.stopImmediatePropagation)ev.stopImmediatePropagation();var e=visualAt(ev.clientX,ev.clientY,raw);if(isAdFrameHost()){try{SidiAdPicker.candidate('ad-frame-block host='+(location.hostname||'')+' tag='+String((raw&&raw.tagName)||'')+' visual='+String((e&&e.tagName)||''));}catch(x){}try{SidiAdPicker.blockAdFrame(location.hostname||'');}catch(x){}if(box)box.style.display='none';return false;}if(!e){if(protectedPlayerFrameTarget(raw)){try{SidiAdPicker.deferred('player-frame:'+location.hostname);}catch(x){}}else{try{SidiAdPicker.rejected('no-visual-ad:'+location.hostname+':'+String((raw&&raw.tagName)||''));}catch(x){}}if(box)box.style.display='none';return false;}show(e);var sel=selector(e);if(!sel)return false;var token='f'+Date.now().toString(36)+Math.random().toString(36).slice(2);e.setAttribute('data-sidi-picker-token',token);var txt=String(e.innerText||e.getAttribute('title')||e.getAttribute('aria-label')||'').replace(/\s+/g,' ').trim().slice(0,160);try{SidiAdPicker.candidate((location.hostname||'')+' selector='+sel+' tag='+(e.tagName||'')+' pe='+(getComputedStyle(e).pointerEvents||''));}catch(x){}try{SidiAdPicker.pick(location.hostname||'',sel,token,e.tagName||'',hrefFor(e),txt);}catch(x){}var tries=0,t=setInterval(function(){tries++;var d=0;try{d=SidiAdPicker.decision(token);}catch(x){}if(d===1){clearInterval(t);try{var st=document.getElementById('__sidi_manual_css_1310');if(!st){st=document.createElement('style');st.id='__sidi_manual_css_1310';(document.head||document.documentElement).appendChild(st);}st.sheet.insertRule(sel+'{display:none!important;visibility:hidden!important;pointer-events:none!important}',st.sheet.cssRules.length);}catch(x){}hide(e,'approved');applyRules();if(box)box.style.display='none';try{e.removeAttribute('data-sidi-picker-token');}catch(x){}}else if(d===-1||tries>300){clearInterval(t);try{e.removeAttribute('data-sidi-picker-token');}catch(x){}if(box)box.style.display='none';}},100);return false;},true);" +
                "if(document.readyState==='loading')document.addEventListener('DOMContentLoaded',applyRules,{once:true});else applyRules();setTimeout(applyRules,400);setTimeout(applyRules,1200);setTimeout(applyRules,2800);" +
                "}catch(e){}})();";
        try {
            if (WebViewFeature.isFeatureSupported(WebViewFeature.DOCUMENT_START_SCRIPT)) {
                WebViewCompat.addDocumentStartJavaScript(web, js, Collections.singleton("*"));
                Log.i("SidiAdPicker", "FRAME_PICKER_DOCUMENT_START enabled");
            } else {
                Log.w("SidiAdPicker", "FRAME_PICKER_DOCUMENT_START unavailable; top-frame fallback only");
            }
        } catch (Throwable error) {
            Log.w("SidiAdPicker", "cannot install frame picker", error);
        }
    }

    /**
     * Remote Play/Pause and seek stay hardware events. Player iframes often ignore
     * KEYCODE_MEDIA_PLAY_PAUSE, so known player hosts toggle the visible video themselves.
     */
    private void installPlayerRemoteKeys(WebView web) {
        if (web == null) return;
        final String js = "(function(){try{" +
                "if(window.__sidiRemoteKeys1412)return;" +
                "var h=String(location.hostname||'');" +
                "if(!/(stravers\\.live|obrut\\.show|datavex\\.ws|shortener2\\.link|nextembed\\.ws|alloha|collaps|kodik|voidboost|videocdn|hdvb)/.test(h))return;" +
                "window.__sidiRemoteKeys1412=1;" +
                "function vid(){try{return document.querySelector('video.allplay__video,video');}catch(x){return null;}}" +
                "function toggle(){var v=vid();if(!v)return;try{if(v.paused)v.play();else v.pause();console.log('[Sidi] remote-playpause paused='+(!!v.paused));}catch(x){}}" +
                "function seek(d){var v=vid();if(!v)return;try{var t=(v.currentTime||0)+d,dur=v.duration;if(isFinite(dur)&&dur>0)t=Math.max(0,Math.min(dur-0.25,t));else t=Math.max(0,t);v.currentTime=t;console.log('[Sidi] remote-seek '+Math.floor(t));}catch(x){}}" +
                "window.addEventListener('keydown',function(e){" +
                "var k=String(e.key||''),c=e.keyCode||e.which||0;" +
                "if(k==='MediaPlayPause'||k==='MediaPlay'||k==='MediaPause'||c===179||c===85||c===126||c===127){e.preventDefault();toggle();}" +
                "else if(k==='ArrowLeft'||c===37){e.preventDefault();seek(-10);}" +
                "else if(k==='ArrowRight'||c===39){e.preventDefault();seek(10);}" +
                "},true);" +
                "}catch(e){}})();";
        try {
            if (WebViewFeature.isFeatureSupported(WebViewFeature.DOCUMENT_START_SCRIPT)) {
                WebViewCompat.addDocumentStartJavaScript(web, js, Collections.singleton("*"));
                Log.i("SidiPlayer", "PLAYER_REMOTE_KEYS_DOCUMENT_START enabled");
            } else {
                Log.w("SidiPlayer", "PLAYER_REMOTE_KEYS_DOCUMENT_START unavailable");
            }
        } catch (Throwable error) {
            Log.w("SidiPlayer", "cannot install player remote keys", error);
        }
    }

    private void focusPlayerFrame(WebView web) {
        if (web == null) return;
        web.evaluateJavascript("(function(){try{var fs=document.querySelectorAll('iframe');for(var i=0;i<fs.length;i++){var f=fs[i],s=String(f.src||f.getAttribute('src')||'');if(!/(stravers\\.live|obrut\\.show|datavex\\.ws|shortener2\\.link|nextembed\\.ws|alloha|collaps|kodik)/.test(s))continue;var r=f.getBoundingClientRect();if(r.width<120||r.height<80)continue;f.focus();return s;}return '';}catch(e){return '';}})();",
                value -> Log.i("SidiInput", "PLAYER_FRAME_FOCUS " + value));
    }

    private View playerInputTarget() {
        if (playerHost != null && playerHost.isFullscreen()) {
            View custom = playerHost.fullscreenView();
            if (custom != null) return custom;
        }
        if (activeTab != null && activeTab.webView != null && activeTab.root != null
                && activeTab.root.isShown()) {
            return activeTab.webView;
        }
        return null;
    }

    private boolean playerSurfaceHasInputFocus() {
        View target = playerInputTarget();
        if (target == null) return false;
        View focus = getCurrentFocus();
        return focus != null && (focus == target || isInside(focus, target) || target.hasFocus());
    }

    private boolean playerChromeHasFocus() {
        View focus = getCurrentFocus();
        if (focus == null) return false;
        if (tabButtons != null && isInside(focus, tabButtons)) return true;
        if (activeTab != null && activeTab.toolbar != null && isInside(focus, activeTab.toolbar)) {
            return true;
        }
        if (activeTab != null && activeTab.controlsGroup != null
                && isInside(focus, activeTab.controlsGroup)) {
            return true;
        }
        return false;
    }

    private void focusPlayerInput() {
        View target = playerInputTarget();
        if (target == null || playerChromeHasFocus()) return;
        target.setFocusable(true);
        target.setFocusableInTouchMode(true);
        target.requestFocus();
        Log.i("SidiInput", "PLAYER_INPUT_FOCUS " + inputSnapshot());
    }

    private boolean isPlayerRemoteKey(int keyCode) {
        return keyCode == KeyEvent.KEYCODE_MEDIA_PLAY_PAUSE
                || keyCode == KeyEvent.KEYCODE_MEDIA_PLAY
                || keyCode == KeyEvent.KEYCODE_MEDIA_PAUSE
                || keyCode == KeyEvent.KEYCODE_MEDIA_REWIND
                || keyCode == KeyEvent.KEYCODE_MEDIA_FAST_FORWARD
                || keyCode == KeyEvent.KEYCODE_DPAD_LEFT
                || keyCode == KeyEvent.KEYCODE_DPAD_RIGHT;
    }

    private boolean routePlayerRemoteKey(KeyEvent event) {
        if (event == null || settingsOverlay != null || recentsOverlay != null) return false;
        if (activeTab == null || activeTab.root == null || !activeTab.root.isShown()) return false;
        int keyCode = event.getKeyCode();
        if (!isPlayerRemoteKey(keyCode)) return false;
        boolean seekKey = keyCode == KeyEvent.KEYCODE_DPAD_LEFT
                || keyCode == KeyEvent.KEYCODE_DPAD_RIGHT
                || keyCode == KeyEvent.KEYCODE_MEDIA_REWIND
                || keyCode == KeyEvent.KEYCODE_MEDIA_FAST_FORWARD;
        if (seekKey && !embeddedFullScreen && playerChromeHasFocus()) return false;
        View target = playerInputTarget();
        if (target == null) return false;
        if (!playerSurfaceHasInputFocus()) {
            target.setFocusable(true);
            target.setFocusableInTouchMode(true);
            target.requestFocus();
            if (activeTab.webView != null) focusPlayerFrame(activeTab.webView);
        } else if (event.getAction() == KeyEvent.ACTION_DOWN && activeTab.webView != null) {
            focusPlayerFrame(activeTab.webView);
        }
        if (playerSurfaceHasInputFocus()) return false;
        return target.dispatchKeyEvent(event);
    }

    private void configureWebSettings(WebView web, boolean searchOnly) {
        WebSettings s = web.getSettings();
        s.setJavaScriptEnabled(true);
        s.setDomStorageEnabled(true);
        s.setDatabaseEnabled(true);
        s.setMediaPlaybackRequiresUserGesture(false);
        s.setLoadsImagesAutomatically(true);
        s.setAllowFileAccess(false);
        s.setAllowContentAccess(false);
        s.setSupportMultipleWindows(false);
        s.setJavaScriptCanOpenWindowsAutomatically(false);
        // Поиск работает только по HTTPS. Совместимость со смешанным контентом
        // оставлена исключительно плееру, где встречаются старые HTTP-источники.
        s.setMixedContentMode(searchOnly
                ? WebSettings.MIXED_CONTENT_NEVER_ALLOW
                : WebSettings.MIXED_CONTENT_COMPATIBILITY_MODE);
        s.setUseWideViewPort(true);
        s.setLoadWithOverviewMode(!searchOnly);
        if (!searchOnly) {
            s.setUserAgentString(DESKTOP_WINDOWS_UA);
        }
        s.setCacheMode(WebSettings.LOAD_DEFAULT);
        // Player WebView получает desktop UA вместе с wide viewport: Kinobox иначе прячет
        // selector источников и отдаёт TV/mobile layout даже на Full HD экране.
    }

    private void installDesktopBrowserIdentity(WebView web) {
        if (web == null) return;
        final String js = "(function(){try{" +
                "var ua='Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/153.0.0.0 Safari/537.36';" +
                "function d(o,k,v){try{Object.defineProperty(o,k,{get:function(){return v;},configurable:true});return true;}catch(e){try{Object.defineProperty(navigator,k,{get:function(){return v;},configurable:true});return true;}catch(x){return false;}}}" +
                "d(Navigator.prototype,'userAgent',ua);d(Navigator.prototype,'appVersion','5.0 (Windows)');d(Navigator.prototype,'platform','Win32');d(Navigator.prototype,'maxTouchPoints',0);" +
                "var brands=[{brand:'Chromium',version:'153'},{brand:'Google Chrome',version:'153'},{brand:'Not_A Brand',version:'99'}];" +
                "var data={brands:brands,mobile:false,platform:'Windows',toJSON:function(){return {brands:brands,mobile:false,platform:'Windows'};},getHighEntropyValues:function(){return Promise.resolve({architecture:'x86',bitness:'64',brands:brands,fullVersionList:[{brand:'Chromium',version:'153.0.0.0'},{brand:'Google Chrome',version:'153.0.0.0'},{brand:'Not_A Brand',version:'99.0.0.0'}],mobile:false,model:'',platform:'Windows',platformVersion:'10.0.0',uaFullVersion:'153.0.0.0',wow64:false});}};" +
                "d(Navigator.prototype,'userAgentData',data);" +
                "window.__sidiDesktopIdentity={ua:navigator.userAgent,platform:navigator.platform,touch:navigator.maxTouchPoints,mobile:navigator.userAgentData?navigator.userAgentData.mobile:null,uaPlatform:navigator.userAgentData?navigator.userAgentData.platform:null};" +
                "}catch(e){}})();";
        try {
            if (WebViewFeature.isFeatureSupported(WebViewFeature.DOCUMENT_START_SCRIPT)) {
                WebViewCompat.addDocumentStartJavaScript(web, js, Collections.singleton("*"));
                Log.i("SidiPlayer", "DESKTOP_IDENTITY_DOCUMENT_START enabled");
            } else {
                Log.w("SidiPlayer", "DOCUMENT_START_SCRIPT unavailable; using page-start fallback");
            }
        } catch (Throwable error) {
            Log.w("SidiPlayer", "cannot install desktop identity at document start", error);
        }
    }

    private void logDesktopBrowserIdentity(WebView web) {
        if (web == null) return;
        String js = "(function(){try{return JSON.stringify({ua:navigator.userAgent,platform:navigator.platform,touch:navigator.maxTouchPoints,mobile:navigator.userAgentData?navigator.userAgentData.mobile:null,uaPlatform:navigator.userAgentData?navigator.userAgentData.platform:null,iw:innerWidth,ih:innerHeight});}catch(e){return JSON.stringify({error:String(e)});}})();";
        try { web.evaluateJavascript(js, value -> Log.i("SidiPlayer", "DESKTOP_IDENTITY " + value)); }
        catch (Throwable ignored) {}
    }

    private boolean shouldUseLightTheme() {
        String mode = getThemeMode();
        boolean systemNight = (getResources().getConfiguration().uiMode
                & Configuration.UI_MODE_NIGHT_MASK) == Configuration.UI_MODE_NIGHT_YES;
        return "day".equals(mode) || ("system".equals(mode) && !systemNight);
    }

    private void applyThemePalette() {
        lightTheme = shouldUseLightTheme();
        if (lightTheme) {
            BG = Color.rgb(238, 244, 250);
            PANEL = Color.rgb(255, 255, 255);
            PANEL_2 = Color.rgb(247, 250, 253);
            BORDER = Color.rgb(183, 199, 216);
            TEXT = Color.rgb(17, 31, 48);
            MUTED = Color.rgb(89, 108, 130);
            ACCENT = Color.rgb(0, 130, 220);
            ACCENT_DARK = Color.rgb(99, 170, 220);
            HEADER_BG = Color.rgb(228, 237, 246);
            FOCUS_BG = Color.rgb(221, 239, 252);
        } else {
            // seans-ref SVG tokens 1:1 — #0C0E11 #101216 #20242B #282C34 #969BA6 #F3F4F1 #0088EB
            BG = Color.rgb(0x0C, 0x0E, 0x11);
            PANEL = Color.rgb(0x10, 0x12, 0x16);
            PANEL_2 = Color.rgb(0x20, 0x24, 0x2B);
            BORDER = Color.rgb(0x28, 0x2C, 0x34);
            TEXT = Color.rgb(0xF3, 0xF4, 0xF1);
            MUTED = Color.rgb(0x96, 0x9B, 0xA6);
            ACCENT = Color.rgb(0x00, 0x88, 0xEB);
            ACCENT_DARK = Color.rgb(0x00, 0x5F, 0xA8);
            HEADER_BG = Color.rgb(0x10, 0x12, 0x16);
            FOCUS_BG = Color.rgb(0x20, 0x24, 0x2B);
        }
        applyAccentStrengthToPalette();
    }

    private void applyAccentStrengthToPalette() {
        int strength = accentStrength;
        if (strength <= 0) {
            ACCENT = lightTheme ? Color.rgb(70, 140, 190) : Color.rgb(0x40, 0x90, 0xC8);
        } else if (strength >= 2) {
            ACCENT = lightTheme ? Color.rgb(0, 150, 255) : Color.rgb(0x33, 0xA8, 0xFF);
        }
    }

    private void loadUiShellPrefs() {
        android.content.SharedPreferences p = getSharedPreferences(UI_PREFS, Context.MODE_PRIVATE);
        uiTextScale = clampFloat(p.getFloat(KEY_TEXT_SCALE, 1f), 0.85f, 1.35f);
        uiButtonScale = clampFloat(p.getFloat(KEY_BUTTON_SCALE, 1f), 0.85f, 1.35f);
        listDensity = p.getString(KEY_LIST_DENSITY, "normal");
        if (listDensity == null) listDensity = "normal";
        reduceMotion = p.getBoolean(KEY_REDUCE_MOTION, false);
        accentStrength = p.getInt(KEY_ACCENT_STRENGTH, 1);
        applyAccentStrengthToPalette();
    }

    private static float clampFloat(float v, float min, float max) {
        return Math.max(min, Math.min(max, v));
    }

    private android.content.SharedPreferences uiPrefs() {
        return getSharedPreferences(UI_PREFS, Context.MODE_PRIVATE);
    }

    private boolean isHomeFavoritesEnabled() {
        return uiPrefs().getBoolean(KEY_HOME_FAVORITES, true);
    }

    private boolean isHomeHistoryEnabled() {
        return uiPrefs().getBoolean(KEY_HOME_HISTORY, true);
    }

    private boolean isRememberVoiceEnabled() {
        return uiPrefs().getBoolean(KEY_REMEMBER_VOICE, true);
    }

    private int scaledSp(int baseSp) {
        return Math.max(10, Math.round(baseSp * uiTextScale));
    }

    private int scaledButtonDp(int baseDp) {
        return Math.max(28, Math.round(baseDp * uiButtonScale));
    }

    private int densityGapDp() {
        if ("dense".equals(listDensity)) return 6;
        if ("comfortable".equals(listDensity)) return 18;
        return 12;
    }

    private long animMs(long normal) {
        return reduceMotion ? Math.min(40L, normal / 4) : normal;
    }

    private String getThemeMode() {
        return getSharedPreferences(UI_PREFS, Context.MODE_PRIVATE)
                .getString(KEY_THEME_MODE, "night");
    }

    private String themeModeLabel() {
        String mode = getThemeMode();
        if ("day".equals(mode)) return "День";
        if ("night".equals(mode)) return "Ночь";
        return "Системный";
    }

    private void setThemeMode(String mode) {
        getSharedPreferences(UI_PREFS, Context.MODE_PRIVATE)
                .edit().putString(KEY_THEME_MODE, mode).apply();
        recreate();
    }

    private String shortAppVersion() {
        try {
            android.content.pm.PackageInfo info = getPackageManager().getPackageInfo(getPackageName(), 0);
            String version = info.versionName == null ? "?" : info.versionName.trim();
            int dash = version.indexOf('-');
            return dash > 0 ? version.substring(0, dash) : version;
        } catch (Throwable ignored) {
            return "?";
        }
    }

    // Промоушен iframe плеера в основной документ (добавлен в 11.7.1) ломает
    // балансеры, которые требуют встроенного (iframe) запуска: Stravers и подобные
    // при top-level загрузке отдают заглушку «контент не найден/недоступен в регионе»
    // с HTTP 200, поэтому сетевой fallback не срабатывает. В 11.7 промоушена не было
    // и плеер играл как iframe. Оставляем это поведением по умолчанию; промоушен
    // включается вручную только там, где нужен JS-доступ к video для Play/Pause.
    private static final boolean ENABLE_PLAYER_FRAME_PROMOTION = false;

    private boolean shouldPromotePlayerFrame() {
        if (!ENABLE_PLAYER_FRAME_PROMOTION) return false;
        try {
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
                android.content.pm.PackageInfo info = WebView.getCurrentWebViewPackage();
                if (info != null && info.versionName != null) {
                    String version = info.versionName;
                    int dot = version.indexOf('.');
                    String majorText = dot < 0 ? version : version.substring(0, dot);
                    int major = Integer.parseInt(majorText);
                    return major > 0 && major < 105;
                }
            }
        } catch (Throwable ignored) {
        }
        return false;
    }

    private boolean isLegacyWebView() {
        try {
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
                android.content.pm.PackageInfo info = WebView.getCurrentWebViewPackage();
                if (info != null && info.versionName != null) {
                    String version = info.versionName;
                    int dot = version.indexOf('.');
                    String majorText = dot < 0 ? version : version.substring(0, dot);
                    int major = Integer.parseInt(majorText);
                    return major > 0 && major < 105;
                }
            }
        } catch (Throwable ignored) {
        }
        return Build.VERSION.SDK_INT <= Build.VERSION_CODES.R;
    }


    private boolean isYandexWebView() {
        try {
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
                android.content.pm.PackageInfo info = WebView.getCurrentWebViewPackage();
                return info != null && "com.yandex.webview".equals(info.packageName);
            }
        } catch (Throwable ignored) {
        }
        return false;
    }

    private boolean isVillybizyUrl(String rawUrl) {
        try {
            String host = Uri.parse(rawUrl).getHost();
            return host != null && (host.equalsIgnoreCase("villybizy.best")
                    || host.toLowerCase(Locale.US).endsWith(".villybizy.best"));
        } catch (Throwable ignored) {
            return false;
        }
    }

    private void applyPlayerCompatibilityUserAgent(WebView web) {
        if (web == null) return;
        try {
            // Не меняем UA глобально. Подмена применяется только после воспроизведённого
            // 404 на Yandex WebView, поэтому устройства с рабочим плеером остаются на
            // штатном профиле WebView.
            web.getSettings().setUserAgentString(
                    "Mozilla/5.0 (Linux; Android 11; Android TV) "
                            + "AppleWebKit/537.36 (KHTML, like Gecko) "
                            + "Chrome/120.0.0.0 Safari/537.36");
            web.getSettings().setCacheMode(WebSettings.LOAD_NO_CACHE);
            CookieManager.getInstance().flush();
            Log.i("SidiPlayer", "compatibility UA enabled for Yandex WebView");
        } catch (Throwable error) {
            Log.e("SidiPlayer", "cannot enable compatibility UA", error);
        }
    }

    private boolean looksLikePlayerResource(String rawUrl) {
        if (rawUrl == null) return false;
        String lower = rawUrl.toLowerCase(Locale.US);
        return lower.contains("stravers.live") || lower.contains("vkvideo.cloud")
                || lower.contains(".m3u8") || lower.contains(".mpd")
                || lower.contains(".m4s") || lower.contains(".mp4")
                || lower.contains("manifest") || lower.contains("playlist");
    }

    private boolean shouldPatchLegacyPlayerDocument(String rawUrl) {
        if (rawUrl == null) return false;
        try {
            Uri uri = Uri.parse(rawUrl);
            String host = uri.getHost();
            String path = uri.getPath();
            return host != null
                    && host.toLowerCase(Locale.US).endsWith("theatre.stravers.live")
                    && (path == null || path.isEmpty() || "/".equals(path));
        } catch (Throwable ignored) {
            return false;
        }
    }

    private WebResourceResponse interceptPatchedLegacyPlayerDocument(WebResourceRequest request) {
        if (request == null) return null;
        String rawUrl = request.getUrl().toString();
        HttpURLConnection connection = null;
        try {
            connection = (HttpURLConnection) new URL(rawUrl).openConnection();
            connection.setConnectTimeout(10000);
            connection.setReadTimeout(18000);
            connection.setInstanceFollowRedirects(true);
            connection.setRequestProperty("Accept-Encoding", "identity");

            Map<String, String> requestHeaders = request.getRequestHeaders();
            String requestUserAgent = requestHeaders.get("User-Agent");
            connection.setRequestProperty("User-Agent", requestUserAgent == null || requestUserAgent.isEmpty()
                    ? "Mozilla/5.0 (Linux; Android 11) AppleWebKit/537.36 Chrome/83.0.4103.120 Safari/537.36"
                    : requestUserAgent);

            String cookie = CookieManager.getInstance().getCookie(rawUrl);
            if (cookie != null && !cookie.isEmpty()) connection.setRequestProperty("Cookie", cookie);
            for (Map.Entry<String, String> entry : requestHeaders.entrySet()) {
                String key = entry.getKey();
                if (key == null || key.equalsIgnoreCase("Accept-Encoding")
                        || key.equalsIgnoreCase("Cookie") || key.equalsIgnoreCase("User-Agent")) continue;
                connection.setRequestProperty(key, entry.getValue());
            }

            int code = connection.getResponseCode();
            if (code < 200 || code >= 400) {
                Log.w("SidiPlayer", "player document fetch HTTP " + code);
                return null;
            }

            InputStream stream = connection.getInputStream();
            if ("gzip".equalsIgnoreCase(connection.getContentEncoding())) stream = new GZIPInputStream(stream);
            byte[] original = readLimited(stream, 3 * 1024 * 1024);
            String html = new String(original, StandardCharsets.UTF_8);

            // Удаляем Subresource Integrity: иначе браузер отвергнет даже корректно
            // загруженный JS после любых изменений/проксирования.
            html = html.replaceAll("(?is)\\s+integrity\\s*=\\s*(['\"]).*?\\1", "");

            String guard = "<script>" + legacyPlayerGuardSource()
                    + "console.log('[Sidi] iframe codec guard booted');</script>";
            if (html.matches("(?is).*<head[^>]*>.*")) {
                html = html.replaceFirst("(?is)<head([^>]*)>", "<head$1>" + guard);
            } else {
                html = guard + html;
            }

            Map<String, String> responseHeaders = new LinkedHashMap<>();
            for (Map.Entry<String, List<String>> entry : connection.getHeaderFields().entrySet()) {
                String key = entry.getKey();
                List<String> values = entry.getValue();
                if (key == null || values == null || values.isEmpty()) continue;
                if (key.equalsIgnoreCase("Content-Length")
                        || key.equalsIgnoreCase("Content-Encoding")
                        || key.equalsIgnoreCase("Content-Security-Policy")
                        || key.equalsIgnoreCase("Content-Security-Policy-Report-Only")
                        || key.equalsIgnoreCase("X-WebKit-CSP")) continue;
                responseHeaders.put(key, values.get(values.size() - 1));
                if (key.equalsIgnoreCase("Set-Cookie")) {
                    for (String value : values) CookieManager.getInstance().setCookie(rawUrl, value);
                }
            }
            responseHeaders.put("Cache-Control", "no-store, no-cache, must-revalidate");
            responseHeaders.put("Pragma", "no-cache");

            byte[] patched = html.getBytes(StandardCharsets.UTF_8);
            Log.i("SidiPlayer", "legacy iframe HTML patched, bytes=" + patched.length);
            return new WebResourceResponse(
                    "text/html",
                    "UTF-8",
                    code,
                    connection.getResponseMessage() == null ? "OK" : connection.getResponseMessage(),
                    responseHeaders,
                    new ByteArrayInputStream(patched));
        } catch (Throwable error) {
            Log.e("SidiPlayer", "cannot patch player document", error);
            return null;
        } finally {
            if (connection != null) connection.disconnect();
        }
    }

    private byte[] readLimited(InputStream stream, int limit) throws Exception {
        try (InputStream input = stream; ByteArrayOutputStream output = new ByteArrayOutputStream()) {
            byte[] buffer = new byte[16384];
            int total = 0;
            int read;
            while ((read = input.read(buffer)) != -1) {
                total += read;
                if (total > limit) throw new IllegalStateException("player script is too large");
                output.write(buffer, 0, read);
            }
            return output.toByteArray();
        }
    }

    private String legacyPlayerGuardSource() {
        return "(function(){try{" +
                "var av=/av01|\\bav1\\b/i;" +
                "if(window.MediaSource&&MediaSource.isTypeSupported){var old=MediaSource.isTypeSupported.bind(MediaSource);" +
                "MediaSource.isTypeSupported=function(t){if(av.test(String(t||'')))return false;return old(t);};}" +
                "var p=window.HTMLMediaElement&&HTMLMediaElement.prototype;if(p&&p.canPlayType){var cp=p.canPlayType;" +
                "p.canPlayType=function(t){if(av.test(String(t||'')))return '';return cp.call(this,t);};}" +
                "if(navigator.mediaCapabilities&&navigator.mediaCapabilities.decodingInfo){" +
                "var di=navigator.mediaCapabilities.decodingInfo.bind(navigator.mediaCapabilities);" +
                "navigator.mediaCapabilities.decodingInfo=function(c){try{var t=c&&c.video&&c.video.contentType;" +
                "if(av.test(String(t||'')))return Promise.resolve({supported:false,smooth:false,powerEfficient:false});" +
                "}catch(x){}return di(c);};}" +
                "console.log('[Sidi] codec guard installed in current document');" +
                "}catch(e){console.log('[Sidi] codec guard error: '+e);}})();";
    }

    private void showPlayerLoading(BrowserTab tab) {
        if (tab != null && tab.loadingIndicator != null) tab.loadingIndicator.setVisibility(View.VISIBLE);
    }

    private void hidePlayerLoading(BrowserTab tab) {
        if (tab != null && tab.loadingIndicator != null) tab.loadingIndicator.setVisibility(View.GONE);
    }

    private void injectLegacyPlayerCompatibility(WebView web) {
        if (web == null) return;
        String js = legacyPlayerGuardSource();
        try {
            web.evaluateJavascript(js, null);
        } catch (Throwable ignored) {
            try { web.loadUrl("javascript:" + js); } catch (Throwable ignoredAgain) {}
        }
    }

    private void discoverPlayerHosts(WebView web) {
        if (web == null) return;
        String js = "(function(){var out=[];function add(v){try{if(!v)return;var u=new URL(v,location.href);" +
                "if(/^https?:$/.test(u.protocol)&&out.indexOf(u.href)<0)out.push(u.href);}catch(e){}}" +
                "document.querySelectorAll('iframe[src],video[src],source[src]').forEach(function(e){add(e.src||e.getAttribute('src'));});" +
                "return JSON.stringify(out);})()";
        web.evaluateJavascript(js, value -> {
            try {
                Object decoded = new JSONTokener(value).nextValue();
                String json = decoded instanceof String ? (String) decoded : value;
                JSONArray urls = new JSONArray(json);
                for (int i = 0; i < urls.length(); i++) adBlocker.allowSessionUrl(urls.optString(i));
            } catch (Exception ignored) {
            }
        });
    }

    private void injectPlayerSafeLayout(WebView web) {
        if (web == null) return;
        String js = "(function(){try{" +
                "var head=document.head||document.getElementsByTagName('head')[0];if(!head)return JSON.stringify({wait:'head'});" +
                "if(window.__sidiForceRelayout1413){window.__sidiPlayerLayoutOnce=false;window.__sidiForceRelayout1413=false;}" +
                "if(window.__sidiPlayerLayoutOnce)return JSON.stringify({once:1});" +
                "window.__sidiLayoutN=(window.__sidiLayoutN||0)+1;" +
                "var meta=document.querySelector('meta[name=viewport]');if(!meta){meta=document.createElement('meta');meta.name='viewport';meta.setAttribute('content','width=device-width, initial-scale=1, user-scalable=yes');head.appendChild(meta);}" +
                "var id='__sidi_desktop_player_136';var st=document.getElementById(id);" +
                "if(!st){st=document.createElement('style');st.id=id;st.textContent='" +
                "html,body{margin:0!important;padding:0!important;background:#000!important;}" +
                ".kinobox_iframe_container,.kinobox__iframeWrapper{box-sizing:border-box!important;}" +
                ".kinobox__menuItem,.kinobox_menu li,.kbt_list li,.kbt_button li{visibility:visible!important;opacity:1!important;}" +
                "';head.appendChild(st);}" +
                "function playerUrl(u){u=String(u||'').toLowerCase();return /stravers\\.live|bulkikim|villybizy|alloha|kodik|voidboost|videocdn|collaps|hdvb|nextembed\\.ws|shortener2\\.link|videotoday\\.site|obrut\\.show/.test(u);}" +
                "function adUrl(u){u=String(u||'').toLowerCase();return /moviead55|buzzoola|video-mech|vqserve|adhigh\\.net|ussp\\.io|showjet|skcrtxr|bidster|adlook|traffaret|adriver|betweendigital|prestreamnos/.test(u);}" +
                "function rect(e){try{var r=e.getBoundingClientRect();return {top:Math.round(r.top),left:Math.round(r.left),w:Math.round(r.width),h:Math.round(r.height),bottom:Math.round(r.bottom)};}catch(x){return null;}}" +
                "function hasMainPlayer(e){try{var fs=e.querySelectorAll('iframe[src]');for(var i=0;i<fs.length;i++){if(playerUrl(fs[i].src||fs[i].getAttribute('src')||''))return true;}}catch(x){}return false;}" +
                "function hideAd(e,why){if(!e||hasMainPlayer(e))return 0;try{e.setAttribute('data-sidi-known-ad',why||'1');e.style.setProperty('display','none','important');e.style.setProperty('visibility','hidden','important');e.style.setProperty('pointer-events','none','important');return 1;}catch(x){return 0;}}" +
                "function cleanKnownAds(){var n=0;['#movie_video','div.topAdPad','#tgWrapper','.rmp-vpaid-container','.rmp-ad-container','.rmp-ad-overlay'].forEach(function(q){try{document.querySelectorAll(q).forEach(function(e){n+=hideAd(e,q);});}catch(x){}});" +
                "try{document.querySelectorAll('iframe[src]').forEach(function(f){var s=(f.src||f.getAttribute('src')||'').toLowerCase();if(playerUrl(s))return;if(adUrl(s))n+=hideAd(f,'ad-iframe');});}catch(x){}" +
                "try{document.querySelectorAll('[id]').forEach(function(e){var v=e.id||'';if(!/^[A-Za-z]{5}[0-9]{10,22}$/.test(v)||hasMainPlayer(e))return;try{if(e.closest&&e.closest('.kinobox,.kinobox_iframe_container,.kinobox__iframeWrapper'))return;}catch(z){}var c=getComputedStyle(e),z=parseInt(c.zIndex||'0',10)||0;var pos=c.position==='fixed'||c.position==='sticky'||c.position==='absolute';if(!(pos||z>=100))return;var hasBlank=!!e.querySelector('a[target=\"_blank\"]');var hasIframe=!!e.querySelector('iframe');if(pos||hasBlank||hasIframe)n+=hideAd(e,'logged-random-id');});}catch(x){}" +
                "try{var screen=Math.max(1,innerWidth*innerHeight),nodes=document.querySelectorAll('div,section,aside');for(var i=0;i<nodes.length&&i<2000;i++){var e=nodes[i];if(hasMainPlayer(e)||e.getAttribute('data-sidi-known-ad'))continue;var c=getComputedStyle(e);if(c.position!=='fixed'&&c.position!=='sticky'&&c.position!=='absolute')continue;var r=e.getBoundingClientRect(),a=r.width*r.height;if(r.width<60||r.height<40||a<60*40||a>screen*0.96)continue;var meta=String((e.id||'')+' '+(e.className||'')).toLowerCase();var adish=/ad|advert|banner|promo|popup|overlay|preroll|vast|vpaid|traffaret|adriver|bn_|bn-/.test(meta);var close=!!(e.querySelector&&e.querySelector('[class*=close],[class*=cross],[aria-label*=close],[aria-label*=закры]'));var corner=(r.left<80&&r.bottom>innerHeight*0.55)||(r.right>innerWidth-80&&r.bottom>innerHeight*0.55);if(adish||(close&&(a>screen*0.02||corner))||(corner&&a>screen*0.015&&!!e.querySelector('iframe,img,a[target=\\\"_blank\\\"]')))n+=hideAd(e,adish?'auto-fixed-ad':(corner?'auto-corner-banner':'auto-fixed-close'));}}catch(x){}return n;}" +
                "var adsHidden=window.__sidiLayoutN>=3?cleanKnownAds():0;" +
                "if(adsHidden){try{console.log('SidiAutoAd hidden='+adsHidden);}catch(x){}}" +
                "if(!window.__sidiKnownPopupGuard136){window.__sidiKnownPopupGuard136=true;document.addEventListener('click',function(ev){try{var a=ev.target&&ev.target.closest?ev.target.closest('a[href]'):null;if(!a)return;var h=a.href||a.getAttribute('href')||'';if((a.target||'').toLowerCase()==='_blank'&&adUrl(h)){ev.preventDefault();ev.stopPropagation();if(ev.stopImmediatePropagation)ev.stopImmediatePropagation();}}catch(x){}},true);}" +
                "var frame=null;Array.prototype.slice.call(document.querySelectorAll('iframe[src]')).some(function(f){if(playerUrl(f.src||f.getAttribute('src')||'')){frame=f;return true;}return false;});" +
                "var wrap=document.querySelector('.kinobox__iframeWrapper,.kinobox_iframe_container');" +
                "if(!wrap&&frame)wrap=frame.parentElement;" +
                "var root=wrap?(wrap.closest('.kinobox')||wrap.parentElement):null;" +
                "var before=rect(wrap),frBefore=rect(frame);" +
                "var menuItems=document.querySelectorAll('.kinobox__menuItem,.kinobox_menu li,.kbt_list li,.kbt_button li');" +
                "var menu=document.querySelector('.kinobox__menuBody,.kinobox_menu,.kbt_list,.kbt_button');" +
                "if(!window.__sidiPlayerChoiceListener1310){window.__sidiPlayerChoiceListener1310=true;document.addEventListener('click',function(ev){try{var item=ev.target&&ev.target.closest?ev.target.closest('.kinobox__menuItem,.kinobox_menu li,.kbt_list li,.kbt_button li'):null;if(!item)return;var items=Array.prototype.slice.call(document.querySelectorAll('.kinobox__menuItem,.kinobox_menu li,.kbt_list li,.kbt_button li'));var idx=items.indexOf(item);if(idx<0)return;var label=String(item.innerText||item.textContent||item.getAttribute('title')||'').replace(/\\s+/g,' ').trim().slice(0,120);SidiPlayerChoice.save(idx,label);}catch(x){}},true);}" +
                "function reportKinoboxChoice(){try{var items=Array.prototype.slice.call(document.querySelectorAll('.kinobox__menuItem,.kinobox_menu li,.kbt_list li,.kbt_button li'));var idx=-1,label='';for(var i=0;i<items.length;i++){var e=items[i],cls=String(e.className||'').toLowerCase();if(e.getAttribute('aria-selected')==='true'||/(^|\\s)(active|selected|current)(\\s|$)/.test(cls)){idx=i;label=String(e.innerText||e.textContent||e.getAttribute('title')||'').replace(/\\s+/g,' ').trim().slice(0,120);break;}}var iframe=document.querySelector('iframe[src]'),src=iframe?(iframe.src||iframe.getAttribute('src')||''):'';if(window.SidiPlayerChoice&&SidiPlayerChoice.observe)SidiPlayerChoice.observe(idx,label,src);var season='',episode='',tr='';if(src){try{var u=new URL(src,location.href);season=u.searchParams.get('season')||u.searchParams.get('s')||'';episode=u.searchParams.get('episode')||u.searchParams.get('e')||'';tr=u.searchParams.get('translation')||u.searchParams.get('voice')||'';if(!season){var sm=String(u.pathname||'').match(/season\\/(\\d+)/i);if(sm)season=sm[1];}if(!episode){var em=String(u.pathname||'').match(/episode\\/(\\d+)/i);if(em)episode=em[1];}if(tr&&(/^\\d+$/.test(tr)||/^(undefined|null|none)$/i.test(tr)))tr='';}catch(z){}}if(window.SidiAdPicker&&SidiAdPicker.choice&&(tr||season||episode))SidiAdPicker.choice(tr,season,episode,'src');}catch(x){}}" +
                "if(!window.__sidiChoiceSrc1407){window.__sidiChoiceSrc1407=true;reportKinoboxChoice();setInterval(reportKinoboxChoice,4000);}" +
                "if(wrap){var phoneLayout=" + (phonePlayerSurface() ? "true" : "false") + ";var viewportW=phoneLayout?Math.max(1,window.innerWidth):Math.max(640,Math.min(window.innerWidth,(document.documentElement&&document.documentElement.clientWidth)||window.innerWidth));var menuW=Math.min(220,Math.max(180,Math.round(viewportW*0.22)));var playerW=phoneLayout?viewportW:Math.min(760,Math.max(560,viewportW-menuW-16));var playerH=330;if(phoneLayout){var top=Math.max(0,Math.round(wrap.getBoundingClientRect().top));playerH=Math.max(180,Math.floor(window.innerHeight-top-2));}" +
                "wrap.style.setProperty('width',playerW+'px','important');wrap.style.setProperty('max-width',playerW+'px','important');wrap.style.setProperty('min-width','0','important');" +
                "wrap.style.setProperty('height',playerH+'px','important');wrap.style.setProperty('min-height',playerH+'px','important');wrap.style.setProperty('max-height',playerH+'px','important');wrap.style.setProperty('padding-top','0','important');wrap.style.setProperty('overflow','hidden','important');" +
                "if(frame){frame.style.setProperty('width','100%','important');frame.style.setProperty('max-width','100%','important');frame.style.setProperty('height',playerH+'px','important');frame.style.setProperty('max-height',playerH+'px','important');}" +
                "if(root){root.style.setProperty('position','relative','important');root.style.setProperty('width',(phoneLayout?playerW:Math.min(viewportW,playerW+menuW+12))+'px','important');root.style.setProperty('max-width','100%','important');root.style.setProperty('min-height',playerH+'px','important');root.style.setProperty('overflow','visible','important');}" +
                "if(menu){var wr=wrap.getBoundingClientRect(),rr=root?root.getBoundingClientRect():{left:0,top:0};var left=Math.round((wr.left-rr.left)+playerW+12),top=Math.round(wr.top-rr.top);menu.style.setProperty('display','block','important');menu.style.setProperty('visibility','visible','important');menu.style.setProperty('opacity','1','important');menu.style.setProperty('position','absolute','important');menu.style.setProperty('left',left+'px','important');menu.style.setProperty('top',top+'px','important');menu.style.setProperty('width',menuW+'px','important');menu.style.setProperty('height',playerH+'px','important');menu.style.setProperty('z-index','20','important');menu.style.setProperty('max-height',playerH+'px','important');menu.style.setProperty('overflow-y','auto','important');menu.style.setProperty('z-index','20','important');}" +
                "}" +
                "if(wrap&&!window.__sidiPlayerAutoScrolled136){window.__sidiPlayerAutoScrolled136=true;setTimeout(function(){try{var r=wrap.getBoundingClientRect();if(r.top>80||r.bottom>window.innerHeight+20){window.scrollTo({top:Math.max(0,(window.scrollY||0)+r.top-8),behavior:'auto'});}}catch(x){}},180);}" +
                "if(window.__sidiLayoutN>=3||(wrap&&menuItems&&menuItems.length&&window.__sidiLayoutN>=2))window.__sidiPlayerLayoutOnce=true;" +
                "return JSON.stringify({iw:window.innerWidth,ih:window.innerHeight,scrollY:Math.round(window.scrollY||0),dpr:window.devicePixelRatio,frame:frame?(frame.src||'').slice(0,220):'',wrapClass:wrap?(wrap.className||wrap.id||wrap.tagName):'',before:before,frameBefore:frBefore,after:rect(wrap),frameAfter:rect(frame),menuItems:menuItems.length,menu:rect(menu),viewportW:(typeof viewportW==='number'?viewportW:null),playerW:(typeof playerW==='number'?playerW:null),menuW:(typeof menuW==='number'?menuW:null),adsHidden:adsHidden,docH:Math.max(document.body?document.body.scrollHeight:0,document.documentElement?document.documentElement.scrollHeight:0)});" +
                "}catch(e){return JSON.stringify({error:String(e&&e.message||e)});}})();";
        try {
            web.evaluateJavascript(js, result -> Log.i("SidiPlayerLayout", "PLAYER_DESKTOP_LAYOUT_136 " + result));
        } catch (Throwable ignored) {}
    }


    private void snapshotPlayerRestoreTarget(BrowserTab tab) {
        if (tab == null || store == null) return;
        MovieRecord record = store.get(tab.key);
        if (record == null) return;
        tab.restorePlayerIndex = record.shownPlayerIndex();
        tab.restorePlayerLabel = record.shownPlayerLabel();
    }

    private boolean playerRestorePending(BrowserTab tab) {
        return tab != null
                && tab.playerRestoreArmed
                && tab.playerChoiceRestoredGeneration != tab.playerLoadGeneration
                && (tab.restorePlayerIndex >= 0
                || (tab.restorePlayerLabel != null && !tab.restorePlayerLabel.isEmpty()));
    }

    private void finishPlayerRestoreAttempt(BrowserTab tab, int generation, boolean refreshedToolbar) {
        if (tab == null || tab.playerLoadGeneration != generation) return;
        tab.playerChoiceRestoredGeneration = generation;
        tab.playerRestoreArmed = false;
        tab.playerRestoreNoMenuFails = 0;
        tab.playerChoiceRestoreInFlightGeneration = -1;
        if (refreshedToolbar) refreshPlayerToolbar(tab);
    }

    private boolean iframeMatchesRestoreSlot(String iframeSrc, int restoreIndex) {
        if (restoreIndex < 0 || restoreIndex > 3 || iframeSrc == null || iframeSrc.isEmpty()) {
            return false;
        }
        String host = iframeSrc.toLowerCase(Locale.US);
        switch (restoreIndex) {
            case 0:
                return host.contains("stravers") || host.contains("alloha");
            case 1:
                return host.contains("shortener2") || host.contains("veo");
            case 2:
                return host.contains("obrut") || host.contains("turbo");
            case 3:
                return host.contains("nextembed") || host.contains("collaps");
            default:
                return false;
        }
    }

    private boolean shouldAcceptKinoboxPlayerObserve(BrowserTab tab, int index, String iframeSrc) {
        if (!playerRestorePending(tab)) return true;
        int wanted = tab.restorePlayerIndex;
        if (wanted < 0) return true;
        if (index == wanted) return true;
        if (iframeMatchesRestoreSlot(iframeSrc, wanted)) return true;
        return false;
    }

    private void restoreSavedPlayerChoice(BrowserTab tab, WebView web) {
        if (tab == null || web == null || tab.webView != web) return;
        MovieRecord record = store.get(tab.key);
        if (record == null) return;
        final boolean armed = tab.playerRestoreArmed;
        final int wantedIndex = armed && tab.restorePlayerIndex >= 0
                ? tab.restorePlayerIndex : record.shownPlayerIndex();
        final String wantedLabel = armed && tab.restorePlayerLabel != null && !tab.restorePlayerLabel.isEmpty()
                ? tab.restorePlayerLabel : record.shownPlayerLabel();
        if (wantedIndex < 0 && wantedLabel.isEmpty()) return;
        if (tab.playerChoiceRestoredGeneration == tab.playerLoadGeneration) return;
        if (tab.playerChoiceRestoreInFlightGeneration == tab.playerLoadGeneration) return;
        String js = "(function(){try{" +
                "var items=Array.prototype.slice.call(document.querySelectorAll('.kinobox__menuItem,.kinobox_menu li,.kbt_list li,.kbt_button li'));" +
                "if(!items.length)return JSON.stringify({status:'no-menu'});" +
                "function norm(v){return String(v||'').replace(/\\s+/g,' ').trim().toLowerCase();}" +
                "var idx=" + wantedIndex + ",wanted=" + JSONObject.quote(wantedLabel) + ";" +
                "if((idx<0||idx>=items.length)&&wanted){var w=norm(wanted);for(var i=0;i<items.length;i++){var t=norm(items[i].innerText||items[i].textContent||items[i].getAttribute('title')||'');if(t===w||t.indexOf(w)>=0||w.indexOf(t)>=0){idx=i;break;}}}" +
                "if(idx<0||idx>=items.length)return JSON.stringify({status:'not-found',count:items.length,index:idx,wanted:wanted});" +
                "var e=items[idx],cls=String(e.className||'').toLowerCase(),selected=e.getAttribute('aria-selected')==='true'||/(^|\\s)(active|selected|current)(\\s|$)/.test(cls);" +
                "var label=String(e.innerText||e.textContent||e.getAttribute('title')||'').replace(/\\s+/g,' ').trim();" +
                "if(selected)return JSON.stringify({status:'already',index:idx,label:label,count:items.length});" +
                "var iframe=document.querySelector('iframe[src]'),src=iframe?(iframe.src||iframe.getAttribute('src')||''):'';" +
                "var want=norm(wanted+' '+label);" +
                "if(src){var keep=(/stravers/.test(src)&&(idx===0||/alloha/.test(want)))" +
                "||(/shortener2/.test(src)&&(idx===1||/veo|shortener/.test(want)))" +
                "||(/obrut/.test(src)&&(idx===2||/turbo|obrut/.test(want)))" +
                "||(/nextembed/.test(src)&&(idx===3||/collaps|nextembed/.test(want)));" +
                "if(keep)return JSON.stringify({status:'keep-current',index:idx,label:label,count:items.length,src:src.slice(0,160)});}" +
                "e.click();return JSON.stringify({status:'clicked',index:idx,label:label,count:items.length});" +
                "}catch(e){return JSON.stringify({status:'error',error:String(e&&e.message||e)});}})();";
        try {
            final int generation = tab.playerLoadGeneration;
            tab.playerChoiceRestoreInFlightGeneration = generation;
            web.evaluateJavascript(js, value -> {
                if (tab.webView != web || tab.playerLoadGeneration != generation || value == null) return;
                String decoded = value;
                try {
                    Object raw = new JSONTokener(value).nextValue();
                    if (raw instanceof String) decoded = (String) raw;
                    JSONObject result = new JSONObject(decoded);
                    String status = result.optString("status", "");
                    Log.i("SidiPlayerChoice", "PLAYER_CHOICE_RESTORE status=" + status
                            + " index=" + result.optInt("index", -1)
                            + " label=" + result.optString("label", "")
                            + " count=" + result.optInt("count", 0));
                    if ("clicked".equals(status) || "already".equals(status)
                            || "keep-current".equals(status)) {
                        finishPlayerRestoreAttempt(tab, generation, true);
                    } else if ("no-menu".equals(status) || "not-found".equals(status)) {
                        if (tab.playerChoiceRestoreInFlightGeneration == generation) {
                            tab.playerChoiceRestoreInFlightGeneration = -1;
                        }
                        if (tab.playerRestoreArmed) {
                            tab.playerRestoreNoMenuFails++;
                            if (tab.playerRestoreNoMenuFails >= 4) {
                                finishPlayerRestoreAttempt(tab, generation, false);
                                Log.i("SidiPlayerChoice", "PLAYER_RESTORE_GIVE_UP no-menu gen=" + generation);
                            }
                        }
                    }
                } catch (Throwable ignored) {
                    Log.i("SidiPlayerChoice", "PLAYER_CHOICE_RESTORE raw=" + value);
                }
            });
        } catch (Throwable error) {
            Log.w("SidiPlayerChoice", "PLAYER_CHOICE_RESTORE_FAILED", error);
        }
    }

    private void commitLastWatched(BrowserTab tab) {
        if (tab == null || store == null) return;
        MovieRecord record = store.get(tab.key);
        if (record == null) return;
        boolean stayedLongEnough = tab.openedAt > 0L
                && SystemClock.elapsedRealtime() - tab.openedAt >= 20_000L
                && (tab.playerReady || tab.playbackResourceSeen || tab.playerIframeSeen);
        if (!tab.sessionPlaybackSeen && !stayedLongEnough) return;
        record.captureLastWatched();
        store.update(record);
        Log.i("SidiPlayerChoice", "LAST_WATCHED_SAVED key=" + record.key
                + " line=" + record.lastChoiceLine());
        tab.sessionPlaybackSeen = false;
    }

    private void capturePlayerState(BrowserTab tab) {
        if (tab == null || tab.webView == null) return;
        tab.webView.evaluateJavascript(PlayerMediaController.buildStateScript(), value -> {
            try {
                Object decoded = new JSONTokener(value).nextValue();
                String json = decoded instanceof String ? (String) decoded : value;
                JSONObject o = new JSONObject(json);
                MovieRecord record = store.get(tab.key);
                if (record == null) return;
                boolean changed = false;
                long position = o.optLong("position", 0);
                long duration = o.optLong("duration", 0);
                if (position > 2 && duration > 60 && duration < 12 * 3600L && position < duration
                        && Math.abs(position - record.positionSeconds) >= 5) {
                    record.positionSeconds = position;
                    changed = true;
                }
                if (duration > 60 && duration < 12 * 3600L && duration != record.durationSeconds) {
                    record.durationSeconds = duration;
                    changed = true;
                }
                if (changed) {
                    tab.sessionPlaybackSeen = true;
                    store.update(record);
                    refreshPlayerToolbar(tab);
                    if (activeTab == null) refreshHome();
                }
            } catch (Exception ignored) {
            }
        });
    }

    private void savePlayhead(BrowserTab tab, long position, long duration) {
        if (tab == null || store == null) return;
        MovieRecord record = store.get(tab.key);
        if (record == null) return;
        if (duration <= 60 || duration >= 12 * 3600L || position <= 2 || position >= duration) return;
        boolean changed = false;
        if (Math.abs(position - record.positionSeconds) >= 5) {
            record.positionSeconds = position;
            changed = true;
        }
        if (duration != record.durationSeconds) {
            record.durationSeconds = duration;
            changed = true;
        }
        if (!changed) return;
        tab.sessionPlaybackSeen = true;
        store.update(record);
        Log.i("SidiPlayhead", "saved key=" + record.key
                + " position=" + record.positionSeconds
                + " duration=" + record.durationSeconds);
        refreshPlayerToolbar(tab);
        if (activeTab == null) refreshHome();
    }

    private static long parsePlayhead(String raw) {
        if (raw == null) return 0L;
        try {
            return Math.max(0L, (long) Double.parseDouble(raw.trim()));
        } catch (NumberFormatException ignored) {
            return 0L;
        }
    }

    private static String playerLabelFromHost(String rawUrl) {
        String s = rawUrl == null ? "" : rawUrl.toLowerCase(Locale.US);
        if (s.contains("stravers")) return "Alloha";
        if (s.contains("shortener") || s.contains("veo")) return "Veoveo";
        if (s.contains("obrut") || s.contains("turbo")) return "Turbo";
        if (s.contains("nextembed") || s.contains("collaps")) return "Collaps";
        return "";
    }

    private boolean applyAutoPlayer(MovieRecord record, int index, String label, String iframeSrc) {
        if (record == null) return false;
        String clean = playerLabelFromHost(iframeSrc);
        if (clean.isEmpty() && MovieRecord.isKnownPlayer(label)) {
            clean = MovieRecord.canonicalizePlayer(label);
        }
        if (record.autoPlayerLabel == null) record.autoPlayerLabel = "";
        if (record.playerLabel == null) record.playerLabel = "";
        boolean changed = false;
        boolean nameChanged = false;
        if (index >= 0 && index != record.autoPlayerIndex) {
            record.autoPlayerIndex = index;
            changed = true;
        }
        if (!clean.isEmpty() && !clean.equals(record.autoPlayerLabel)) {
            record.autoPlayerLabel = clean;
            changed = true;
            nameChanged = true;
        }
        if (index >= 0 && index != record.playerIndex) {
            record.playerIndex = index;
            changed = true;
        }
        if (!clean.isEmpty() && !clean.equals(record.playerLabel)) {
            record.playerLabel = clean;
            changed = true;
            nameChanged = true;
        }
        if (nameChanged) record.autoPlayerAt = System.currentTimeMillis();
        return changed;
    }

    private boolean applyAutoVoiceEpisode(MovieRecord record, String translation, int season,
                                          int episode, boolean live) {
        if (record == null) return false;
        String clean = translation == null ? "" : translation.replace('\n', ' ').replace('\r', ' ').trim();
        if (clean.length() > 80) clean = clean.substring(0, 80);
        if (clean.matches("(?i)^\\d{3,4}p$") || clean.matches("^\\d+$")
                || MovieRecord.isBlankChoice(clean)) clean = "";
        boolean changed = false;
        long now = System.currentTimeMillis();
        if (live) {
            if (!clean.isEmpty() && !clean.equals(record.autoTranslation == null ? "" : record.autoTranslation)) {
                record.autoTranslation = clean;
                record.autoTranslationAt = now;
                changed = true;
            }
            if (season > 0 && season != record.autoSeason) {
                record.autoSeason = season;
                record.autoEpisodeAt = now;
                changed = true;
            }
            if (episode > 0 && episode != record.autoEpisode) {
                record.autoEpisode = episode;
                record.autoEpisodeAt = now;
                changed = true;
            }
        } else {
            if ((record.autoTranslation == null || record.autoTranslation.isEmpty()) && !clean.isEmpty()) {
                record.autoTranslation = clean;
                if (record.autoTranslationAt <= 0L) record.autoTranslationAt = now;
                changed = true;
            }
            if (record.autoSeason <= 0 && season > 0) {
                record.autoSeason = season;
                if (record.autoEpisodeAt <= 0L) record.autoEpisodeAt = now;
                changed = true;
            }
            if (record.autoEpisode <= 0 && episode > 0) {
                record.autoEpisode = episode;
                if (record.autoEpisodeAt <= 0L) record.autoEpisodeAt = now;
                changed = true;
            }
        }
        return changed;
    }

    private void resetPlayerControls(BrowserTab tab) {
        if (tab == null) return;
        tab.controlsBridgeInstalled = false;
        tab.controlsReadInFlight = false;
        tab.controlsMissCount = 0;
        tab.controlsSignature = "";
        tab.controlsState = null;
        if (tab.controlsGroup != null) tab.controlsGroup.setVisibility(View.GONE);
        if (tab.seasonControl != null) tab.seasonControl.setVisibility(View.GONE);
    }

    private void refreshPlayerControls(BrowserTab tab, boolean forceInstall) {
        if (tab == null || tab.webView == null || tab.controlsReadInFlight) return;
        WebView web = tab.webView;
        // 12.0: do not install MutationObserver/setInterval into the player page.
        tab.controlsBridgeInstalled = false;
        tab.controlsReadInFlight = true;
        PlayerControlsBridge.read(web, state -> {
            tab.controlsReadInFlight = false;
            if (tab.webView != web) return;
            if (!state.supported) {
                tab.controlsMissCount++;
                if (tab.controlsMissCount >= 3) {
                    boolean hid = false;
                    if (tab.controlsGroup != null
                            && tab.controlsGroup.getVisibility() != View.GONE) {
                        tab.controlsGroup.setVisibility(View.GONE);
                        hid = true;
                    }
                    if (tab.seasonControl != null
                            && tab.seasonControl.getVisibility() != View.GONE) {
                        tab.seasonControl.setVisibility(View.GONE);
                        hid = true;
                    }
                    if (hid) refreshPlayerToolbar(tab);
                }
                if (tab.controlsMissCount == 1 || tab.controlsMissCount % 12 == 0) {
                    Log.i("SidiControls", "menu probe unsupported url=" + web.getUrl()
                            + " reason=" + state.error);
                }
                return;
            }
            tab.controlsMissCount = 0;
            String signature = state.signature();
            boolean changed = !signature.equals(tab.controlsSignature);
            tab.controlsState = state;
            tab.controlsSignature = signature;
            applyPlayerControlsToToolbar(tab, state);
            syncRecordFromPlayerControls(tab, state);
            if (changed) {
                Log.i("SidiControls", "menus provider=" + state.provider
                        + " translations=" + state.translation.options.size()
                        + " seasons=" + state.season.options.size()
                        + " episodes=" + state.episode.options.size()
                        + " selected=" + state.translation.selectedLabel + "/"
                        + state.season.selectedLabel + "/" + state.episode.selectedLabel
                        + " translationOptions=" + state.translation.options
                        + " seasonOptions=" + state.season.options
                        + " episodeOptions=" + state.episode.options);
            }
        });
    }

    private void applyPlayerControlsToToolbar(BrowserTab tab, PlayerControlsBridge.State state) {
        if (tab == null || state == null) return;
        PlayerControlsBridge.Menu playerMenu = kinoboxPlayerSourceMenu(state);
        boolean playerSources = playerMenu != null && playerMenu.available();
        boolean any = false;
        if (!isKinoboxPlayerSourceMenu(state.translation)) {
            any |= updatePlayerControlButton(tab.translationControl, state.translation,
                    "Озвучка", PlayerControlsBridge.KIND_TRANSLATION);
        } else if (tab.translationControl != null) {
            tab.translationControl.setVisibility(View.GONE);
        }
        if (playerSources) {
            updatePlayerSourceButton(tab.seasonControl, playerMenu);
        } else if (!isKinoboxPlayerSourceMenu(state.season)) {
            updatePlayerControlButton(tab.seasonControl, state.season,
                    "Сезон", PlayerControlsBridge.KIND_SEASON);
            if (tab.seasonControl != null) {
                tab.seasonControl.setTag(PlayerControlsBridge.KIND_SEASON);
                tab.seasonControl.setContentDescription("Выбрать сезон");
            }
        } else if (tab.seasonControl != null) {
            tab.seasonControl.setVisibility(View.GONE);
        }
        if (!isKinoboxPlayerSourceMenu(state.episode)) {
            any |= updatePlayerControlButton(tab.episodeControl, state.episode,
                    "Серия", PlayerControlsBridge.KIND_EPISODE);
        } else if (tab.episodeControl != null) {
            tab.episodeControl.setVisibility(View.GONE);
        }
        if (tab.controlsGroup != null) {
            tab.controlsGroup.setVisibility(any ? View.VISIBLE : View.GONE);
        }
    }

    private void updatePlayerSourceButton(Button button, PlayerControlsBridge.Menu menu) {
        if (button == null) return;
        if (menu == null || !menu.available()) {
            button.setVisibility(View.GONE);
            return;
        }
        int number = playerSourceNumber(menu);
        button.setText((number > 0 ? "Плеер №" + number : "Плеер №") + "  ▾");
        button.setContentDescription("Выбрать плеер");
        button.setTag(menu.kind);
        button.setVisibility(View.VISIBLE);
        button.setEnabled(true);
    }

    private PlayerControlsBridge.Menu kinoboxPlayerSourceMenu(PlayerControlsBridge.State state) {
        if (state == null) return null;
        if (isKinoboxPlayerSourceMenu(state.season)) return state.season;
        if (isKinoboxPlayerSourceMenu(state.translation)) return state.translation;
        if (isKinoboxPlayerSourceMenu(state.episode)) return state.episode;
        return null;
    }

    private boolean isKinoboxPlayerSourceMenu(PlayerControlsBridge.Menu menu) {
        if (menu == null || menu.options.isEmpty()) return false;
        int hits = 0;
        for (String option : menu.options) {
            if (option != null && option.trim().matches("\\d+\\s*::.*")) hits++;
        }
        return hits > 0 && hits * 2 >= menu.options.size();
    }

    private int playerSourceNumber(PlayerControlsBridge.Menu menu) {
        if (menu == null) return 0;
        if (menu.selectedIndex >= 0) return menu.selectedIndex + 1;
        return extractFirstPositiveInt(menu.selectedLabel);
    }

    private boolean updatePlayerControlButton(Button button, PlayerControlsBridge.Menu menu,
                                              String fallback, String kind) {
        if (button == null) return false;
        if (menu == null || !menu.available()) {
            button.setVisibility(View.GONE);
            return false;
        }
        String selected = menu.selectedLabel == null ? "" : menu.selectedLabel.trim();
        if (selected.isEmpty() && menu.selectedIndex >= 0
                && menu.selectedIndex < menu.options.size()) {
            selected = menu.options.get(menu.selectedIndex);
        }
        String label;
        if (PlayerControlsBridge.KIND_TRANSLATION.equals(kind)) {
            label = selected.isEmpty() ? fallback : selected;
        } else if (selected.isEmpty()) {
            label = fallback;
        } else if (selected.toLowerCase(Locale.US).contains(fallback.toLowerCase(Locale.US))) {
            label = selected;
        } else {
            int number = extractFirstPositiveInt(selected);
            label = number > 0 ? fallback + " " + number : fallback + ": " + selected;
        }
        button.setText(label + "  ▾");
        button.setVisibility(View.VISIBLE);
        button.setEnabled(true);
        return true;
    }

    private void syncRecordFromPlayerControls(BrowserTab tab, PlayerControlsBridge.State state) {
        // Озвучка/сезон/серия пишутся из iframe Allplay. Меню Kinobox — это источники, не заметка.
    }

    private String cleanSelectedControlLabel(PlayerControlsBridge.Menu menu, String kind) {
        if (menu == null) return "";
        String value = menu.selectedLabel == null ? "" : menu.selectedLabel.trim();
        if (value.isEmpty() && menu.selectedIndex >= 0 && menu.selectedIndex < menu.options.size()) {
            value = menu.options.get(menu.selectedIndex).trim();
        }
        if (PlayerControlsBridge.KIND_TRANSLATION.equals(kind)) return value;
        int number = extractFirstPositiveInt(value);
        return number > 0 ? String.valueOf(number) : value;
    }

    private int selectedControlNumber(PlayerControlsBridge.Menu menu) {
        return extractFirstPositiveInt(cleanSelectedControlLabel(menu, menu == null ? "" : menu.kind));
    }

    private int extractFirstPositiveInt(String value) {
        if (value == null) return 0;
        java.util.regex.Matcher matcher = java.util.regex.Pattern.compile("\\d{1,4}").matcher(value);
        if (!matcher.find()) return 0;
        try {
            return Math.max(0, Integer.parseInt(matcher.group()));
        } catch (Throwable ignored) {
            return 0;
        }
    }

    private void showPlayerControlDialog(BrowserTab tab, String kind) {
        if (tab == null || tab.webView == null) return;
        PlayerControlsBridge.State state = tab.controlsState;
        PlayerControlsBridge.Menu menu = state == null ? null : state.menu(kind);
        if (menu == null || !menu.available()) {
            refreshPlayerControls(tab, true);
            toast("Список плеера ещё загружается");
            return;
        }
        String title;
        if (isKinoboxPlayerSourceMenu(menu)) title = "Плеер";
        else if (PlayerControlsBridge.KIND_TRANSLATION.equals(kind)) title = "Перевод / озвучка";
        else if (PlayerControlsBridge.KIND_SEASON.equals(kind)) title = "Сезон";
        else title = "Серия";
        String[] options = menu.options.toArray(new String[0]);
        int checked = menu.selectedIndex >= 0 && menu.selectedIndex < options.length
                ? menu.selectedIndex : -1;
        final AlertDialog[] holder = new AlertDialog[1];
        AlertDialog dialog = new AlertDialog.Builder(this)
                .setTitle(title)
                .setSingleChoiceItems(options, checked, (d, which) -> {
                    if (which < 0 || which >= options.length) return;
                    String selected = options[which];
                    if (holder[0] != null) holder[0].dismiss();
                    PlayerControlsBridge.select(tab.webView, kind, which, selected, (sent, reason) -> {
                        if (!sent) {
                            toast("Плеер не принял выбор");
                            Log.w("SidiControls", "selection rejected kind=" + kind
                                    + " option=" + selected + " reason=" + reason);
                            return;
                        }
                        handler.postDelayed(() -> refreshPlayerControls(tab, false), 180L);
                        handler.postDelayed(() -> refreshPlayerControls(tab, false), 700L);
                        handler.postDelayed(() -> refreshPlayerControls(tab, false), 1600L);
                    });
                })
                .setNegativeButton("Отмена", null)
                .create();
        holder[0] = dialog;
        dialog.show();
    }

    private static final String CHOICE_EMPTY = "Не указано";
    private static final String CHOICE_OTHER = "Другое…";

    private static final String[] TRANSLATION_CHOICES = {
            "HD Rezka",
            "TV Shows",
            "Newstudio",
            "Lostfilm",
            "Кубик в Кубе",
            "Amedia",
            "AlexFilm",
            "BaibaKo",
            "Jaskier",
            "Кураж-Бамбей",
            "IdeaFilm",
            "ColdFilm",
            "NewComers",
            "Dubbing Pro",
            "Официальный дубляж",
            "Оригинал",
            "Субтитры"
    };

    private static final String[] PLAYER_CHOICES = {
            "Alloha",
            "Veoveo",
            "Turbo",
            "Collaps"
    };

    private void showEditDialog(MovieRecord record) {
        LinearLayout form = new LinearLayout(this);
        form.setOrientation(LinearLayout.VERTICAL);
        form.setPadding(dp(20), dp(8), dp(20), dp(4));

        EditText note = formField("Заметка", record.note, false);
        note.setMinLines(2);
        note.setMaxLines(4);
        form.addView(fieldBlock("Заметка", note));

        LinearLayout choices = new LinearLayout(this);
        choices.setOrientation(LinearLayout.HORIZONTAL);
        choices.setGravity(Gravity.TOP);

        String shownPlayer = record.shownPlayerLabel();
        String shownVoice = record.shownTranslation();
        int shownSeason = record.shownSeason();
        int shownEpisode = record.shownEpisode();
        Spinner player = choiceSpinner(playerOptions(shownPlayer), shownPlayer,
                "Свой плеер", false);
        Spinner translation = choiceSpinner(translationOptions(shownVoice, null), shownVoice,
                "Свой вариант перевода", false);
        Spinner season = choiceSpinner(numberOptions(shownSeason, null),
                shownSeason > 0 ? String.valueOf(shownSeason) : "",
                "Номер сезона", true);
        Spinner episode = choiceSpinner(numberOptions(shownEpisode, null),
                shownEpisode > 0 ? String.valueOf(shownEpisode) : "",
                "Номер серии", true);

        LinearLayout playerBlock = fieldBlock("Плеер", player);
        LinearLayout translationBlock = fieldBlock("Перевод / озвучка", translation);
        LinearLayout seasonBlock = fieldBlock("Сезон", season);
        LinearLayout episodeBlock = fieldBlock("Серия", episode);

        choices.addView(playerBlock, new LinearLayout.LayoutParams(0,
                ViewGroup.LayoutParams.WRAP_CONTENT, 1.4f));
        LinearLayout.LayoutParams translationParams = new LinearLayout.LayoutParams(0,
                ViewGroup.LayoutParams.WRAP_CONTENT, 1.8f);
        translationParams.setMargins(dp(10), 0, 0, 0);
        choices.addView(translationBlock, translationParams);
        LinearLayout.LayoutParams seasonParams = new LinearLayout.LayoutParams(0,
                ViewGroup.LayoutParams.WRAP_CONTENT, 1f);
        seasonParams.setMargins(dp(10), 0, 0, 0);
        choices.addView(seasonBlock, seasonParams);
        LinearLayout.LayoutParams episodeParams = new LinearLayout.LayoutParams(0,
                ViewGroup.LayoutParams.WRAP_CONTENT, 1f);
        episodeParams.setMargins(dp(10), 0, 0, 0);
        choices.addView(episodeBlock, episodeParams);
        form.addView(choices);

        String current = record.positionSeconds > 0 ? MovieRecord.formatTime(record.positionSeconds) : "не определено";
        TextView position = text("Позиция плеера: " + current + ". Если плеер доступен из WebView, она обновляется автоматически.",
                12, MUTED);
        position.setPadding(0, dp(8), 0, 0);
        form.addView(position);

        ScrollView scroll = new ScrollView(this);
        scroll.addView(form);
        AlertDialog dialog = new AlertDialog.Builder(this)
                .setTitle(record.title)
                .setView(scroll)
                .setNegativeButton("Отмена", null)
                .setPositiveButton("Сохранить", null)
                .create();
        dialog.setOnShowListener(d -> dialog.getButton(AlertDialog.BUTTON_POSITIVE).setOnClickListener(v -> {
            record.note = note.getText().toString().trim();
            long now = System.currentTimeMillis();
            saveNotesPlayer(record, selectedChoice(player), now);
            saveNotesTranslation(record, selectedChoice(translation), now);
            saveNotesEpisode(record, parsePositiveInt(selectedChoice(season)),
                    parsePositiveInt(selectedChoice(episode)), now);
            store.update(record);
            refreshHome();
            refreshPlayerToolbars();
            dialog.dismiss();
        }));
        dialog.show();
    }

    private List<String> playerOptions(String current) {
        List<String> values = new ArrayList<>();
        values.add(CHOICE_EMPTY);
        for (String option : PLAYER_CHOICES) values.add(option);
        String clean = MovieRecord.canonicalizePlayer(current);
        if (!clean.isEmpty() && !containsIgnoreCase(values, clean)) values.add(clean);
        values.add(CHOICE_OTHER);
        return values;
    }

    private void saveNotesPlayer(MovieRecord record, String chosen, long now) {
        String clean = MovieRecord.canonicalizePlayer(chosen);
        if (clean.isEmpty()) {
            record.playerManual = false;
            record.notesPlayerAt = 0L;
            record.notesPlayerLabel = "";
            record.notesPlayerIndex = -1;
            return;
        }
        String auto = MovieRecord.canonicalizePlayer(record.autoPlayerLabel);
        if (!record.playerManual && clean.equalsIgnoreCase(auto)) return;
        record.playerManual = true;
        record.notesPlayerAt = now;
        record.notesPlayerLabel = clean;
        record.notesPlayerIndex = playerIndexForLabel(clean);
    }

    private void saveNotesTranslation(MovieRecord record, String chosen, long now) {
        String clean = chosen == null ? "" : chosen.trim();
        if (clean.isEmpty()) {
            record.translationManual = false;
            record.notesTranslationAt = 0L;
            record.translation = "";
            return;
        }
        if (!record.translationManual && clean.equalsIgnoreCase(
                record.autoTranslation == null ? "" : record.autoTranslation)) return;
        record.translationManual = true;
        record.notesTranslationAt = now;
        record.translation = clean;
    }

    private void saveNotesEpisode(MovieRecord record, int season, int episode, long now) {
        if (season <= 0 && episode <= 0) {
            record.episodeManual = false;
            record.notesEpisodeAt = 0L;
            record.season = 0;
            record.episode = 0;
            return;
        }
        if (!record.episodeManual && season == record.autoSeason && episode == record.autoEpisode) return;
        record.episodeManual = true;
        record.notesEpisodeAt = now;
        record.season = Math.max(0, season);
        record.episode = Math.max(0, episode);
    }

    private static int playerIndexForLabel(String label) {
        String canon = MovieRecord.canonicalizePlayer(label).toLowerCase(Locale.ROOT);
        if (canon.equals("alloha")) return 0;
        if (canon.equals("veoveo")) return 1;
        if (canon.equals("turbo")) return 2;
        if (canon.equals("collaps")) return 3;
        return -1;
    }

    private List<String> translationOptions(String current, PlayerControlsBridge.Menu liveMenu) {
        List<String> values = new ArrayList<>();
        values.add(CHOICE_EMPTY);
        if (liveMenu != null && liveMenu.available()) {
            for (String option : liveMenu.options) {
                String clean = option == null ? "" : option.trim();
                if (!clean.isEmpty() && !containsIgnoreCase(values, clean)) values.add(clean);
            }
        } else {
            for (String option : TRANSLATION_CHOICES) values.add(option);
        }
        String clean = current == null ? "" : current.trim();
        if (!clean.isEmpty() && !containsIgnoreCase(values, clean)) values.add(clean);
        values.add(CHOICE_OTHER);
        return values;
    }

    private List<String> numberOptions(int current, PlayerControlsBridge.Menu liveMenu) {
        List<String> values = new ArrayList<>();
        values.add(CHOICE_EMPTY);
        if (liveMenu != null && liveMenu.available()) {
            for (String option : liveMenu.options) {
                int number = extractFirstPositiveInt(option);
                if (number > 0) {
                    String value = String.valueOf(number);
                    if (!values.contains(value)) values.add(value);
                }
            }
        } else {
            for (int i = 1; i <= 20; i++) values.add(String.valueOf(i));
        }
        if (current > 0 && !values.contains(String.valueOf(current))) values.add(String.valueOf(current));
        values.add(CHOICE_OTHER);
        return values;
    }

    private boolean containsIgnoreCase(List<String> values, String target) {
        for (String value : values) if (value.equalsIgnoreCase(target)) return true;
        return false;
    }

    private Spinner choiceSpinner(List<String> values, String current, String customTitle, boolean numeric) {
        Spinner spinner = new Spinner(this, Spinner.MODE_DROPDOWN);
        spinner.setFocusable(true);
        spinner.setFocusableInTouchMode(true);
        spinner.setPadding(dp(10), 0, dp(8), 0);
        spinner.setBackground(roundedStroke(PANEL_2, BORDER, 10, 1));
        setSpinnerValues(spinner, values, current);
        final boolean[] ready = {false};
        final int[] lastValidPosition = {spinner.getSelectedItemPosition()};
        spinner.setOnItemSelectedListener(new AdapterView.OnItemSelectedListener() {
            @Override public void onItemSelected(AdapterView<?> parent, View view, int position, long id) {
                if (!ready[0]) { ready[0] = true; lastValidPosition[0] = position; return; }
                Object item = spinner.getSelectedItem();
                if (item != null && CHOICE_OTHER.equals(item.toString())) {
                    showCustomChoiceDialog(spinner, customTitle, numeric, lastValidPosition[0]);
                } else {
                    lastValidPosition[0] = position;
                }
            }
            @Override public void onNothingSelected(AdapterView<?> parent) { }
        });
        return spinner;
    }

    private void setSpinnerValues(Spinner spinner, List<String> values, String selected) {
        ArrayAdapter<String> adapter = new ArrayAdapter<String>(this,
                android.R.layout.simple_spinner_item, values) {
            @Override public View getView(int position, View convertView, ViewGroup parent) {
                View view = super.getView(position, convertView, parent);
                if (view instanceof TextView) {
                    TextView text = (TextView) view;
                    text.setTextColor(TEXT);
                    text.setTextSize(15);
                    text.setPadding(dp(10), 0, dp(8), 0);
                }
                return view;
            }
            @Override public View getDropDownView(int position, View convertView, ViewGroup parent) {
                View view = super.getDropDownView(position, convertView, parent);
                if (view instanceof TextView) {
                    TextView text = (TextView) view;
                    text.setTextColor(TEXT);
                    text.setTextSize(16);
                    text.setPadding(dp(16), dp(12), dp(16), dp(12));
                    text.setBackgroundColor(PANEL_2);
                }
                return view;
            }
        };
        adapter.setDropDownViewResource(android.R.layout.simple_spinner_dropdown_item);
        spinner.setAdapter(adapter);
        String clean = selected == null ? "" : selected.trim();
        int selectedIndex = 0;
        if (!clean.isEmpty()) {
            for (int i = 0; i < values.size(); i++) {
                if (values.get(i).equalsIgnoreCase(clean)) { selectedIndex = i; break; }
            }
        }
        spinner.setSelection(selectedIndex, false);
    }

    private void showCustomChoiceDialog(Spinner spinner, String title, boolean numeric, int previous) {
        EditText input = formField(numeric ? "Например: 21" : "Введите название", "", true);
        if (numeric) input.setInputType(android.text.InputType.TYPE_CLASS_NUMBER);
        previous = Math.max(0, previous);
        final int restorePosition = previous;
        AlertDialog custom = new AlertDialog.Builder(this)
                .setTitle(title)
                .setView(input)
                .setNegativeButton("Отмена", (d, w) -> spinner.setSelection(restorePosition))
                .setPositiveButton("Добавить", null)
                .create();
        custom.setOnShowListener(d -> custom.getButton(AlertDialog.BUTTON_POSITIVE).setOnClickListener(v -> {
            String value = input.getText().toString().trim();
            if (numeric && parsePositiveInt(value) <= 0) {
                input.setError("Введите число больше нуля");
                return;
            }
            if (value.isEmpty()) {
                input.setError("Введите значение");
                return;
            }
            List<String> updated = new ArrayList<>();
            for (int i = 0; i < spinner.getAdapter().getCount(); i++) {
                String item = String.valueOf(spinner.getAdapter().getItem(i));
                if (!CHOICE_OTHER.equals(item) && !item.equalsIgnoreCase(value)) updated.add(item);
            }
            updated.add(value);
            updated.add(CHOICE_OTHER);
            setSpinnerValues(spinner, updated, value);
            custom.dismiss();
        }));
        custom.setOnDismissListener(d -> {
            Object item = spinner.getSelectedItem();
            if (item != null && CHOICE_OTHER.equals(item.toString())) spinner.setSelection(restorePosition);
        });
        custom.show();
    }

    private String selectedChoice(Spinner spinner) {
        Object selected = spinner.getSelectedItem();
        if (selected == null) return "";
        String value = selected.toString().trim();
        if (CHOICE_EMPTY.equals(value) || CHOICE_OTHER.equals(value)) return "";
        return value;
    }

    private EditText formField(String hint, String value, boolean singleLine) {
        EditText input = new EditText(this);
        input.setText(value == null ? "" : value);
        input.setHint(hint);
        input.setTextColor(TEXT);
        input.setHintTextColor(Color.rgb(112, 121, 138));
        input.setTextSize(16);
        input.setSingleLine(singleLine);
        input.setPadding(dp(12), dp(10), dp(12), dp(10));
        input.setBackground(rounded(PANEL_2, 10));
        return input;
    }

    private EditText numberField(int value) {
        EditText input = formField("0", value > 0 ? String.valueOf(value) : "", true);
        input.setInputType(android.text.InputType.TYPE_CLASS_NUMBER);
        return input;
    }

    private LinearLayout fieldBlock(String label, View input) {
        LinearLayout block = new LinearLayout(this);
        block.setOrientation(LinearLayout.VERTICAL);
        TextView caption = text(label, 13, MUTED);
        caption.setPadding(0, dp(8), 0, dp(5));
        block.addView(caption);
        block.addView(input, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));
        return block;
    }

    private void dismissSettingsOverlay() {
        if (settingsOverlay == null) return;
        ViewGroup parent = (ViewGroup) settingsOverlay.getParent();
        if (parent != null) parent.removeView(settingsOverlay);
        settingsOverlay = null;
        settingsGrid = null;
        settingsNavRestyle.clear();
        settingsSystemPanel = SYSTEM_PANEL_NONE;
        settingsTimerStatus = null;
        settingsTimerCardSub = null;
        handler.removeCallbacks(settingsTimerRefresher);
        addressDraftFrom = "";
        addressDraftTo = "";
        addressRuleError = "";
        updateFeedDraft = "";
        updateFeedError = "";
        sleepTimerDraft = "";
        sleepTimerError = "";
        if (appRoot != null && recentsOverlay == null) {
            appRoot.setDescendantFocusability(ViewGroup.FOCUS_BEFORE_DESCENDANTS);
        }
    }

    /** Назад из настроек: масштаб, плотность и акцент применяются пересозданием, как и раньше. */
    private void closeSettings() {
        dismissSettingsOverlay();
        if (settingsRecreatePending) {
            settingsRecreatePending = false;
            recreate();
            return;
        }
        if (settingsEntry != null) settingsEntry.requestFocus();
    }

    /** Действие из настроек, которое открывает свой диалог поверх главной. */
    private View.OnClickListener closeSettingsThen(Runnable action) {
        return v -> {
            dismissSettingsOverlay();
            action.run();
        };
    }

    private void showSettingsDialog() {
        showSettingsDialog(0, null);
    }

    /** Настройки макета 13.32: панель сверху, пилюли разделов слева, сетка карточек 3×408 справа. */
    private void showSettingsDialog(int category, String focusTag) {
        showSettingsDialog(category, focusTag, SYSTEM_PANEL_NONE);
    }

    private void showSettingsDialog(int category, String focusTag, int systemPanel) {
        dismissSettingsOverlay();
        settingsSystemPanel = systemPanel;
        settingsCategory = Math.max(0, Math.min(SETTINGS_TITLES.length - 1, category));

        FrameLayout root = new FrameLayout(this);
        root.setBackground(shellBackdrop(true));
        root.setClickable(true);
        root.setClipChildren(phonePlayerSurface());

        LinearLayout top = new LinearLayout(this);
        top.setOrientation(LinearLayout.HORIZONTAL);
        top.setGravity(Gravity.CENTER_VERTICAL);
        top.setClipChildren(false);
        FrameLayout back = shCircleButton(R.drawable.ic_v2_arrow_left, btn(64), btn(28));
        back.setTag("settings:back");
        back.setContentDescription("Назад на главную");
        back.setOnClickListener(v -> closeSettings());
        top.addView(back, new LinearLayout.LayoutParams(btn(64), btn(64)));
        TextView title = shDisplay("Настройки", phonePlayerSurface() ? 30 : 58, 800, SH_INK);
        title.setLetterSpacing(-0.03f);
        LinearLayout.LayoutParams titleLp = new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f);
        titleLp.leftMargin = u(24);
        top.addView(title, titleLp);
        if (!phonePlayerSurface()) {
            top.addView(settingsAppBlock(), new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.WRAP_CONTENT, u(84)));
        }
        FrameLayout.LayoutParams topLp = new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, phonePlayerSurface() ? u(56) : u(84));
        topLp.leftMargin = shellSide();
        topLp.rightMargin = shellSide();
        topLp.topMargin = phonePlayerSurface() ? u(12) : u(44);
        root.addView(top, topLp);

        LinearLayout nav = new LinearLayout(this);
        nav.setOrientation(phonePlayerSurface() ? LinearLayout.HORIZONTAL : LinearLayout.VERTICAL);
        nav.setClipChildren(false);
        settingsNavRestyle.clear();
        settingsNavIds = new int[SETTINGS_TITLES.length];
        for (int i = 0; i < SETTINGS_TITLES.length; i++) {
            View item = settingsNavItem(i);
            settingsNavIds[i] = item.getId();
            LinearLayout.LayoutParams itemLp = phonePlayerSurface()
                    ? new LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, u(48))
                    : new LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, u(92));
            if (phonePlayerSurface()) itemLp.rightMargin = u(8);
            else itemLp.bottomMargin = u(10);
            nav.addView(item, itemLp);
        }
        if (phonePlayerSurface()) {
            HorizontalScrollView navScroll = new HorizontalScrollView(this);
            navScroll.setHorizontalScrollBarEnabled(false);
            navScroll.setOverScrollMode(View.OVER_SCROLL_NEVER);
            navScroll.addView(nav, new HorizontalScrollView.LayoutParams(
                    ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT));
            FrameLayout.LayoutParams navLp = new FrameLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
            navLp.leftMargin = shellSide();
            navLp.rightMargin = shellSide();
            navLp.topMargin = u(76);
            root.addView(navScroll, navLp);
        } else {
            FrameLayout.LayoutParams navLp = new FrameLayout.LayoutParams(u(450), ViewGroup.LayoutParams.WRAP_CONTENT);
            navLp.leftMargin = u(72);
            navLp.topMargin = u(196);
            root.addView(nav, navLp);
        }

        settingsGrid = new LinearLayout(this);
        settingsGrid.setOrientation(LinearLayout.VERTICAL);
        settingsGrid.setClipChildren(!phonePlayerSurface());
        if (phonePlayerSurface()) {
            ScrollView gridScroll = new ScrollView(this);
            gridScroll.setVerticalScrollBarEnabled(false);
            gridScroll.setClipChildren(true);
            gridScroll.setClipToPadding(true);
            gridScroll.addView(settingsGrid, new ScrollView.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));
            FrameLayout.LayoutParams gridLp = new FrameLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT);
            gridLp.leftMargin = shellSide();
            gridLp.rightMargin = shellSide();
            gridLp.topMargin = u(132);
            gridLp.bottomMargin = u(16);
            root.addView(gridScroll, gridLp);
        } else {
            FrameLayout.LayoutParams gridLp = new FrameLayout.LayoutParams(u(1272), ViewGroup.LayoutParams.WRAP_CONTENT);
            gridLp.leftMargin = u(576);
            gridLp.topMargin = u(196);
            root.addView(settingsGrid, gridLp);
        }
        renderSettingsGrid();

        LinearLayout hints = new LinearLayout(this);
        hints.setOrientation(LinearLayout.HORIZONTAL);
        hints.addView(settingsHint("OK", "изменить"));
        hints.addView(settingsHint("← →", "значение"));
        hints.addView(settingsHint("Назад", "на главную"));
        FrameLayout.LayoutParams hintsLp = new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, u(48), Gravity.BOTTOM | Gravity.START);
        hintsLp.leftMargin = shellSide();
        hintsLp.bottomMargin = phonePlayerSurface() ? u(10) : u(44);
        if (!phonePlayerSurface()) root.addView(hints, hintsLp);

        settingsOverlay = root;
        ViewGroup host = shellRoot != null ? shellRoot : appRoot;
        if (appRoot != null && host != appRoot) {
            appRoot.setDescendantFocusability(ViewGroup.FOCUS_BLOCK_DESCENDANTS);
        }
        host.addView(root, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        View target = focusTag == null ? null : root.findViewWithTag(focusTag);
        if (target == null) target = root.findViewWithTag("nav:" + settingsCategory);
        if (target != null) target.requestFocus();
    }

    private ShellUi.Surface settingsGlass(float radius) {
        return new ShellUi.Surface().radius(radius)
                .fill(shellDay ? SH_GLASS : ShellUi.alpha(0xFFFFFF, 0.075f)).stroke(SH_EDGE, hair());
    }

    private View settingsAppBlock() {
        LinearLayout app = new LinearLayout(this);
        app.setOrientation(LinearLayout.HORIZONTAL);
        app.setGravity(Gravity.CENTER_VERTICAL);
        app.setClipChildren(false);
        app.setPadding(u(12), 0, u(12), 0);
        app.setBackground(settingsGlass(-1f));
        app.addView(brandTile(60f, 19f, false), new LinearLayout.LayoutParams(u(60), u(60)));
        LinearLayout texts = new LinearLayout(this);
        texts.setOrientation(LinearLayout.VERTICAL);
        texts.addView(shText("Сиди и смотри", 23, 700, SH_INK), new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT));
        TextView version = shText("Версия " + shortAppVersion(), 19, 400, SH_MUTE);
        LinearLayout.LayoutParams versionLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        versionLp.topMargin = u(3);
        texts.addView(version, versionLp);
        LinearLayout.LayoutParams textsLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        textsLp.leftMargin = u(16);
        app.addView(texts, textsLp);

        FrameLayout telegram = shCircleButton(R.drawable.ic_v2_telegram, btn(60), btn(28));
        telegram.setTag("settings:telegram");
        telegram.setContentDescription("Telegram");
        telegram.setOnClickListener(v -> openTelegram());
        LinearLayout.LayoutParams telegramLp = new LinearLayout.LayoutParams(btn(60), btn(60));
        telegramLp.leftMargin = u(28);
        app.addView(telegram, telegramLp);

        TextView update = shText(UpdateManager.hasAvailableUpdate(this) ? "Обновить" : "Проверить обновления",
                22, 700, Color.WHITE);
        update.setTag("settings:update");
        update.setGravity(Gravity.CENTER);
        update.setPadding(btn(30), 0, btn(30), 0);
        shFocusable(update);
        Runnable restyle = () -> {
            ShellUi.Surface bg = shHot(-1f);
            if (update.isFocused()) {
                bg.ring(0f, u(5), ShellUi.alpha(0xFFFFFF, 0.85f))
                        .glow(ShellUi.alpha(SH_HOT[0], 0.55f), u(40), u(12));
            }
            update.setBackground(bg);
        };
        restyle.run();
        shOnFocus(update, restyle, 1f);
        final boolean[] checking = {false};
        update.setOnClickListener(v -> {
            if (checking[0]) return;
            if (UpdateManager.hasAvailableUpdate(this)) {
                dismissSettingsOverlay();
                UpdateManager.startAvailableUpdate(this);
                return;
            }
            checking[0] = true;
            update.setText("Проверяю…");
            UpdateManager.check(this, true, available -> {
                checking[0] = false;
                setUpdateAvailable(available);
                update.setText(available ? "Обновить" : "Проверить обновления");
            });
        });
        LinearLayout.LayoutParams updateLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, btn(60));
        updateLp.leftMargin = u(12);
        app.addView(update, updateLp);
        return app;
    }

    private int settingsIconInk(int index) {
        if (index == 0 || !shellDay) return SETTINGS_ICON_INK[index];
        int[] day = {0xFFFFFFFF, 0xFF5B3FE0, 0xFF0A86B0, 0xFFB8600F, 0xFF138A55};
        return day[index];
    }

    private FrameLayout settingsIconCircle(int index, int iconRes, int size, int iconSize) {
        FrameLayout circle = new FrameLayout(this);
        circle.setBackground(index == 0
                ? new ShellUi.Surface().radius(-1f).gradient(135f, SH_HOT)
                : new ShellUi.Surface().radius(-1f).fill(SETTINGS_ICON_BG[index]));
        circle.addView(shIcon(iconRes, settingsIconInk(index)),
                new FrameLayout.LayoutParams(iconSize, iconSize, Gravity.CENTER));
        return circle;
    }

    /** Пункт раздела: фокус сразу выбирает раздел, OK уводит в его карточки. */
    private View settingsNavItem(int index) {
        LinearLayout item = new LinearLayout(this);
        item.setId(View.generateViewId());
        item.setTag("nav:" + index);
        item.setOrientation(LinearLayout.HORIZONTAL);
        item.setGravity(Gravity.CENTER_VERTICAL);
        item.setPadding(phonePlayerSurface() ? u(10) : u(18), 0,
                phonePlayerSurface() ? u(10) : u(18), 0);
        item.setClipChildren(false);
        shFocusable(item);
        item.setContentDescription(SETTINGS_TITLES[index]);
        int circleSize = phonePlayerSurface() ? u(32) : u(58);
        int circleIconSize = phonePlayerSurface() ? u(16) : u(28);
        FrameLayout circle = settingsIconCircle(index, SETTINGS_ICONS[index], circleSize, circleIconSize);
        ImageView circleIcon = (ImageView) circle.getChildAt(0);
        item.addView(circle, new LinearLayout.LayoutParams(circleSize, circleSize));
        TextView label = shText(SETTINGS_TITLES[index], phonePlayerSurface() ? 18 : 26, 700,
                ShellUi.alpha(SH_INK, 0.78f));
        LinearLayout.LayoutParams labelLp = phonePlayerSurface()
                ? new LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT,
                ViewGroup.LayoutParams.WRAP_CONTENT)
                : new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f);
        labelLp.leftMargin = phonePlayerSurface() ? u(8) : u(20);
        item.addView(label, labelLp);
        Runnable restyle = () -> {
            boolean selected = settingsCategory == index;
            boolean focused = item.isFocused();
            ShellUi.Surface bg = new ShellUi.Surface().radius(-1f);
            if (selected) {
                bg.fill(SH_ON).glow(ShellUi.alpha(0x7A5CFF, 0.4f), u(50), u(18));
                if (focused) bg.ring(0f, u(6), SH_RING);
            } else if (focused) {
                bg.fill(SH_GLASS_HI);
            }
            item.setBackground(bg);
            // На белой пилюле выбранного раздела тонированный круг теряется — как у «Оформления» в макете.
            if (selected) {
                circle.setBackground(new ShellUi.Surface().radius(-1f).gradient(135f, SH_HOT));
                circleIcon.setColorFilter(Color.WHITE, PorterDuff.Mode.SRC_IN);
            } else if (index == 0) {
                circle.setBackground(new ShellUi.Surface().radius(-1f).fill(ShellUi.alpha(0xFF2E83, 0.22f)));
                circleIcon.setColorFilter(shellDay ? 0xFFD0306E : 0xFFFF8FBA, PorterDuff.Mode.SRC_IN);
            } else {
                circle.setBackground(new ShellUi.Surface().radius(-1f).fill(SETTINGS_ICON_BG[index]));
                circleIcon.setColorFilter(settingsIconInk(index), PorterDuff.Mode.SRC_IN);
            }
            label.setTextColor(selected ? SH_ON_INK : ShellUi.alpha(SH_INK, 0.78f));
        };
        settingsNavRestyle.add(restyle);
        restyle.run();
        item.setOnFocusChangeListener((v, focused) -> {
            if (focused) selectSettingsCategory(index);
            else restyle.run();
            invalidateShell();
        });
        item.setOnClickListener(v -> {
            selectSettingsCategory(index);
            focusFirstSettingsControl();
        });
        return item;
    }

    private void selectSettingsCategory(int index) {
        boolean changed = settingsCategory != index;
        settingsCategory = index;
        if (changed) renderSettingsGrid();
        for (Runnable restyle : settingsNavRestyle) restyle.run();
    }

    private void focusFirstSettingsControl() {
        if (settingsGrid == null) return;
        ArrayList<View> focusables = settingsGrid.getFocusables(View.FOCUS_FORWARD);
        if (!focusables.isEmpty()) focusables.get(0).requestFocus();
    }

    private View settingsHint(String key, String value) {
        LinearLayout pill = new LinearLayout(this);
        pill.setOrientation(LinearLayout.HORIZONTAL);
        pill.setGravity(Gravity.CENTER_VERTICAL);
        pill.setPadding(u(20), 0, u(20), 0);
        pill.setBackground(settingsGlass(-1f));
        pill.addView(shText(key, 20, 700, SH_INK));
        TextView text = shText(value, 20, 400, SH_MUTE);
        LinearLayout.LayoutParams textLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        textLp.leftMargin = u(10);
        pill.addView(text, textLp);
        pill.setLayoutParams(new LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, u(48)));
        ((LinearLayout.LayoutParams) pill.getLayoutParams()).rightMargin = u(16);
        return pill;
    }

    private void renderSettingsGrid() {
        if (settingsGrid == null) return;
        handler.removeCallbacks(settingsTimerRefresher);
        settingsTimerStatus = null;
        settingsTimerCardSub = null;
        settingsGrid.removeAllViews();
        int half = phonePlayerSurface() ? 0 : (u(1272) - u(24)) / 2;
        switch (settingsCategory) {
            case 0: {
                LinearLayout first = settingsRow();
                addSettingsCard(first, themeCard(), 2 * u(408) + u(24));
                addSettingsCard(first, accentCard(), u(408));
                LinearLayout second = settingsRow();
                addSettingsCard(second, scaleCard(true), u(408));
                addSettingsCard(second, scaleCard(false), u(408));
                addSettingsCard(second, densityCard(), u(408));
                LinearLayout third = settingsRow();
                addSettingsCard(third, settingsToggleCard("toggle:motion", "Уменьшить анимации", null,
                        reduceMotion, on -> {
                            reduceMotion = on;
                            uiPrefs().edit().putBoolean(KEY_REDUCE_MOTION, on).apply();
                        }), u(408));
                addSettingsCard(third, settingsToggleCard("toggle:favorites", "Хочу посмотреть на главной", null,
                        isHomeFavoritesEnabled(), on -> {
                            uiPrefs().edit().putBoolean(KEY_HOME_FAVORITES, on).apply();
                            applyHomeSectionVisibility();
                        }), u(408));
                addSettingsCard(third, settingsToggleCard("toggle:history", "История на главной", null,
                        isHomeHistoryEnabled(), on -> {
                            uiPrefs().edit().putBoolean(KEY_HOME_HISTORY, on).apply();
                            applyHomeSectionVisibility();
                        }), u(408));
                break;
            }
            case 1: {
                addSettingsCard(settingsRow(), settingsToggleCard("toggle:voice", "Помнить озвучку",
                        "Озвучка запоминается для каждого фильма", isRememberVoiceEnabled(),
                        on -> uiPrefs().edit().putBoolean(KEY_REMEMBER_VOICE, on).apply()), u(1272));
                addSettingsCard(settingsRow(), addressRulesCard(), u(1272));
                break;
            }
            case 2: {
                LinearLayout row = settingsRow();
                addSettingsCard(row, settingsActionCard("action:qr-export", 2, R.drawable.ic_v2_qr,
                        "Экспорт QR настроек", "Оформление, главная, плеер и правила ad-block",
                        closeSettingsThen(this::showSettingsQrExportDialog)), half);
                addSettingsCard(row, settingsActionCard("action:qr-import", 2, R.drawable.ic_v2_qr,
                        "Импорт QR настроек", "Перенести настройки с другого устройства",
                        closeSettingsThen(this::showSettingsQrImportDialog)), half);
                break;
            }
            case 3: {
                boolean diagnosticsOpen = settingsSystemPanel == SYSTEM_PANEL_DIAGNOSTICS;
                boolean timerOpen = settingsSystemPanel == SYSTEM_PANEL_TIMER;
                LinearLayout first = settingsRow();
                addSettingsCard(first, settingsActionCard("action:diagnostics", 3, R.drawable.ic_v2_cpu,
                        "Диагностический отчёт", diagnosticsCardSubtitle(),
                        v -> toggleSystemPanel(SYSTEM_PANEL_DIAGNOSTICS), diagnosticsOpen), half);
                View sleepCard = settingsActionCard("action:sleep", 3, R.drawable.ic_v2_history,
                        "Таймер сна", sleepTimerStatusText(), v -> toggleSystemPanel(SYSTEM_PANEL_TIMER), timerOpen);
                settingsTimerCardSub = sleepCard.findViewWithTag("action:sleep:sub");
                addSettingsCard(first, sleepCard, half);
                if (diagnosticsOpen) addSettingsCard(settingsRow(), diagnosticsPanel(), u(1272));
                if (timerOpen) addSettingsCard(settingsRow(), sleepTimerPanel(), u(1272));
                if (sleepTimerEndsAt > 0L) handler.postDelayed(settingsTimerRefresher, 15_000L);
                LinearLayout second = settingsRow();
                addSettingsCard(second, settingsActionCard("action:backup-send", 3, R.drawable.ic_v2_cpu,
                        "Резервная копия фильмов", "Передать историю и «Хочу посмотреть»",
                        closeSettingsThen(this::showTransferDataDialog)), half);
                addSettingsCard(second, settingsActionCard("action:backup-receive", 3, R.drawable.ic_v2_cpu,
                        "Импорт резервной копии", "Получить копию с другого устройства",
                        closeSettingsThen(this::showReceiveDataDialog)), half);
                // UPDATE_SOURCES_CARD: встроенные репозитории + свои URL update.json.
                addSettingsCard(settingsRow(), updateSourcesCard(), u(1272));
                break;
            }
            default: {
                LinearLayout row = settingsRow();
                addSettingsCard(row, settingsActionCard("action:clear-history", 4, R.drawable.ic_v2_history,
                        "Очистить недавние", "Удалить историю просмотра",
                        v -> confirmClearHistory()), half);
                addSettingsCard(row, settingsActionCard("action:clear-favorites", 4, R.drawable.ic_v2_heart,
                        "Очистить «Хочу посмотреть»", "Снять отметки со всех фильмов",
                        v -> confirmClearFavorites()), half);
                break;
            }
        }
        // Влево из первой карточки ряда — в выбранный раздел, а не в ближайший по геометрии.
        int navId = settingsCategory < settingsNavIds.length ? settingsNavIds[settingsCategory] : View.NO_ID;
        for (int i = 0; i < settingsGrid.getChildCount(); i++) {
            View row = settingsGrid.getChildAt(i);
            if (!(row instanceof ViewGroup) || ((ViewGroup) row).getChildCount() == 0) continue;
            ArrayList<View> focusables = ((ViewGroup) row).getChildAt(0).getFocusables(View.FOCUS_FORWARD);
            if (!focusables.isEmpty()) focusables.get(0).setNextFocusLeftId(navId);
        }
    }

    private LinearLayout settingsRow() {
        LinearLayout row = new LinearLayout(this);
        row.setOrientation(phonePortraitUi() ? LinearLayout.VERTICAL : LinearLayout.HORIZONTAL);
        row.setClipChildren(false);
        LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        if (settingsGrid.getChildCount() > 0) lp.topMargin = phonePlayerSurface() ? u(12) : u(24);
        settingsGrid.addView(row, lp);
        return row;
    }

    private void addSettingsCard(LinearLayout row, View card, int width) {
        LinearLayout.LayoutParams lp;
        if (phonePortraitUi()) {
            lp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
            if (row.getChildCount() > 0) lp.topMargin = u(12);
        } else if (phoneLandscapeUi()) {
            lp = new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.MATCH_PARENT, 1f);
            if (row.getChildCount() > 0) lp.leftMargin = u(12);
        } else {
            lp = new LinearLayout.LayoutParams(width, ViewGroup.LayoutParams.MATCH_PARENT);
            if (row.getChildCount() > 0) lp.leftMargin = u(24);
        }
        row.addView(card, lp);
    }

    private LinearLayout settingsCardBase() {
        LinearLayout card = new LinearLayout(this);
        card.setOrientation(LinearLayout.VERTICAL);
        card.setClipChildren(false);
        card.setPadding(u(28), u(26), u(28), u(26));
        card.setBackground(settingsGlass(u(30)));
        return card;
    }

    /** Заголовок карточки: слева название 27/700, справа подпись 21/600 по базовой линии. */
    private TextView[] settingsHeading(LinearLayout card, String title, String side) {
        LinearLayout head = new LinearLayout(this);
        head.setOrientation(LinearLayout.HORIZONTAL);
        head.setBaselineAligned(true);
        TextView name = shText(title, phonePlayerSurface() ? 20 : 27, 700, SH_INK);
        if (phonePlayerSurface()) {
            name.setSingleLine(false);
            name.setMaxLines(2);
        }
        head.addView(name, new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        TextView note = null;
        if (side != null) {
            note = shText(side, phonePlayerSurface() ? 16 : 21, 600, SH_MUTE);
            head.addView(note);
        }
        card.addView(head, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));
        return new TextView[]{name, note};
    }

    /** Карточка в фокусе по макету: белая, 1.03, кольцо 6px и розовое свечение 0 24 70. */
    private void styleSettingsCard(View card, boolean focused) {
        card.setBackground(focused
                ? new ShellUi.Surface().radius(u(30)).fill(SH_ON)
                        .ring(0f, u(6), shellDay ? SH_RING : ShellUi.alpha(0xFFFFFF, 0.2f))
                        .glow(ShellUi.alpha(SH_HOT[0], 0.5f), u(70), u(24))
                : settingsGlass(u(30)));
    }

    private View themeCard() {
        String[] modes = {"night", "day", "system"};
        String[] labels = {"Ночь", "День", "Системная"};
        String current = getThemeMode();
        String currentLabel = labels[0];
        for (int i = 0; i < modes.length; i++) if (modes[i].equals(current)) currentLabel = labels[i];
        LinearLayout card = settingsCardBase();
        settingsHeading(card, "Тема", currentLabel);
        LinearLayout tiles = new LinearLayout(this);
        tiles.setOrientation(LinearLayout.HORIZONTAL);
        tiles.setClipChildren(false);
        for (int i = 0; i < modes.length; i++) {
            LinearLayout.LayoutParams lp = phonePlayerSurface()
                    ? new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
                    : new LinearLayout.LayoutParams(u(240), ViewGroup.LayoutParams.WRAP_CONTENT);
            if (i > 0) lp.leftMargin = phonePlayerSurface() ? u(8) : u(22);
            tiles.addView(themeTile(modes[i], labels[i], modes[i].equals(current)), lp);
        }
        LinearLayout.LayoutParams tilesLp = new LinearLayout.LayoutParams(
                phonePlayerSurface() ? ViewGroup.LayoutParams.MATCH_PARENT
                        : ViewGroup.LayoutParams.WRAP_CONTENT,
                ViewGroup.LayoutParams.WRAP_CONTENT);
        tilesLp.topMargin = u(22);
        card.addView(tiles, tilesLp);
        return card;
    }

    private View themeTile(String mode, String label, boolean selected) {
        LinearLayout tile = new LinearLayout(this);
        tile.setOrientation(LinearLayout.VERTICAL);
        tile.setClipChildren(false);
        tile.setTag("theme:" + mode);
        shFocusable(tile);
        tile.setContentDescription("Тема: " + label);

        FrameLayout frame = new FrameLayout(this);
        frame.setClipChildren(false);
        FrameLayout preview = new FrameLayout(this);
        int b2;
        int b3;
        if ("day".equals(mode)) {
            preview.setBackground(new ShellUi.Surface().radius(u(20)).gradient(135f, 0xFFFFFFFF, 0xFFEDE9FF));
            b2 = 0xFFC9BCFF;
            b3 = 0xFFE3DDFA;
        } else if ("system".equals(mode)) {
            preview.setBackground(new ShellUi.Surface().radius(u(20)).gradient(135f,
                    new int[]{0xFF1A1240, 0xFF1A1240, 0xFFF4F1FF, 0xFFF4F1FF}, new float[]{0f, 0.5f, 0.5f, 1f}));
            b2 = 0x8C7A5CFF;
            b3 = 0xFFD7CEFF;
        } else {
            preview.setBackground(new ShellUi.Surface().radius(u(20)).gradient(135f, 0xFF1A1240, 0xFF0B0820));
            b2 = 0x8C7A5CFF;
            b3 = 0x24FFFFFF;
        }
        preview.setClipToOutline(true);
        preview.setClipChildren(true);
        preview.setForeground(new ShellUi.Surface().radius(u(20)).stroke(ShellUi.alpha(0xFFFFFF, 0.14f), hair()));
        addPreviewBlock(preview, 16, 18, 60, 10, 6, 0xFFFF2E83);
        addPreviewBlock(preview, 16, 44, 120, 70, 10, b2);
        addPreviewBlock(preview, 146, 44, 76, 70, 10, b3);
        fitThemePreview(preview);
        frame.addView(preview, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        if (selected) {
            FrameLayout ok = new FrameLayout(this);
            ok.setBackground(shHot(-1f));
            ok.addView(shIcon(R.drawable.ic_v2_check, Color.WHITE),
                    new FrameLayout.LayoutParams(u(20), u(20), Gravity.CENTER));
            FrameLayout.LayoutParams okLp = new FrameLayout.LayoutParams(u(34), u(34), Gravity.TOP | Gravity.END);
            okLp.topMargin = u(10);
            okLp.rightMargin = u(10);
            frame.addView(ok, okLp);
        }
        tile.addView(frame, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, phonePlayerSurface() ? u(92) : u(148)));
        if (phonePlayerSurface()) {
            frame.addOnLayoutChangeListener((v, l, t, r, b, ol, ot, or, ob) -> {
                int width = r - l;
                if (width <= 0) return;
                int height = Math.max(u(72), Math.round(width * 148f / 240f));
                ViewGroup.LayoutParams lp = v.getLayoutParams();
                if (lp != null && lp.height != height) {
                    lp.height = height;
                    v.setLayoutParams(lp);
                }
            });
        }
        TextView caption = shText(label, phonePlayerSurface() ? 16 : 22, 600, selected ? SH_INK : SH_MUTE);
        caption.setGravity(Gravity.CENTER_HORIZONTAL);
        if (phonePlayerSurface()) {
            caption.setSingleLine(false);
            caption.setMaxLines(2);
        }
        LinearLayout.LayoutParams captionLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        captionLp.topMargin = u(8);
        tile.addView(caption, captionLp);

        Runnable restyle = () -> {
            boolean focused = tile.isFocused();
            ShellUi.Surface ring = new ShellUi.Surface().radius(u(20));
            if (focused) {
                ring.ring(0f, u(4), SH_BG).ring(u(4), u(8), SH_INK)
                        .glow(ShellUi.alpha(SH_HOT[0], 0.45f), u(40), u(12));
            } else if (selected) {
                ring.ring(0f, u(4), SH_BG).ring(u(4), u(8), SH_HOT[0]);
            }
            frame.setBackground(ring);
            caption.setTextColor(selected || focused ? SH_INK : SH_MUTE);
        };
        restyle.run();
        shOnFocus(tile, restyle, 1f);
        tile.setOnClickListener(v -> {
            if (!mode.equals(getThemeMode())) setThemeMode(mode);
        });
        return tile;
    }

    private void addPreviewBlock(FrameLayout preview, float x, float y, float w, float h, float radius, int color) {
        View block = new View(this);
        block.setTag(new Object[]{x, y, w, h, radius, color});
        block.setBackground(new ShellUi.Surface().radius(u(radius)).fill(color));
        FrameLayout.LayoutParams lp = new FrameLayout.LayoutParams(u(w), u(h));
        lp.leftMargin = u(x);
        lp.topMargin = u(y);
        preview.addView(block, lp);
    }

    /** Макет превью темы 240×148 подгоняется под фактическую ширину плитки. */
    private void fitThemePreview(FrameLayout preview) {
        preview.addOnLayoutChangeListener((v, l, t, r, b, ol, ot, or, ob) -> {
            int width = r - l;
            int height = b - t;
            if (width <= 0 || height <= 0) return;
            float sx = width / 240f;
            float sy = height / 148f;
            for (int i = 0; i < preview.getChildCount(); i++) {
                View child = preview.getChildAt(i);
                Object tag = child.getTag();
                if (!(tag instanceof Object[])) continue;
                Object[] design = (Object[]) tag;
                if (design.length < 6) continue;
                FrameLayout.LayoutParams lp = (FrameLayout.LayoutParams) child.getLayoutParams();
                int nextW = Math.max(1, Math.round(((Float) design[2]) * sx));
                int nextH = Math.max(1, Math.round(((Float) design[3]) * sy));
                int nextL = Math.round(((Float) design[0]) * sx);
                int nextT = Math.round(((Float) design[1]) * sy);
                if (lp.width != nextW || lp.height != nextH
                        || lp.leftMargin != nextL || lp.topMargin != nextT) {
                    lp.width = nextW;
                    lp.height = nextH;
                    lp.leftMargin = nextL;
                    lp.topMargin = nextT;
                    child.setLayoutParams(lp);
                }
                child.setBackground(new ShellUi.Surface()
                        .radius(Math.max(1f, ((Float) design[4]) * Math.min(sx, sy)))
                        .fill((Integer) design[5]));
            }
        });
    }

    private View accentCard() {
        String[] labels = {"мягкий", "обычный", "яркий"};
        LinearLayout card = settingsCardBase();
        settingsHeading(card, "Сила акцента", accentStrengthLabel());
        LinearLayout dots = new LinearLayout(this);
        dots.setOrientation(LinearLayout.HORIZONTAL);
        dots.setClipChildren(false);
        int current = Math.max(0, Math.min(2, accentStrength));
        for (int i = 0; i < labels.length; i++) {
            LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
            if (i > 0) lp.leftMargin = u(26);
            dots.addView(accentDot(i, labels[i], i == current), lp);
        }
        LinearLayout.LayoutParams dotsLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        dotsLp.topMargin = u(30);
        card.addView(dots, dotsLp);
        return card;
    }

    private View accentDot(int index, String label, boolean selected) {
        LinearLayout item = new LinearLayout(this);
        item.setOrientation(LinearLayout.VERTICAL);
        item.setGravity(Gravity.CENTER_HORIZONTAL);
        item.setClipChildren(false);
        item.setTag("accent:" + index);
        shFocusable(item);
        item.setContentDescription("Сила акцента: " + label);
        View dot = new View(this);
        item.addView(dot, new LinearLayout.LayoutParams(u(76), u(76)));
        TextView caption = shText(label, 20, 600, selected ? SH_INK : SH_MUTE);
        LinearLayout.LayoutParams captionLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        captionLp.topMargin = u(12);
        item.addView(caption, captionLp);
        Runnable restyle = () -> {
            boolean focused = item.isFocused();
            ShellUi.Surface bg = new ShellUi.Surface().radius(-1f).gradient(135f, ACCENT_SWATCHES[index]);
            if (selected) bg.ring(0f, u(4), shellDay ? 0xFFFFFFFF : 0xFF1A1340).ring(u(4), u(8), SH_INK);
            else if (focused) bg.ring(0f, u(4), shellDay ? 0xFFFFFFFF : 0xFF1A1340).ring(u(4), u(8), SH_HOT[0]);
            if (focused) bg.glow(ShellUi.alpha(ACCENT_SWATCHES[index][0], 0.6f), u(36), u(10));
            dot.setBackground(bg);
            caption.setTextColor(selected || focused ? SH_INK : SH_MUTE);
        };
        restyle.run();
        shOnFocus(item, restyle, 1.06f);
        item.setOnClickListener(v -> setShellAccent(index));
        return item;
    }

    private void setShellAccent(int value) {
        if (accentStrength == value) return;
        accentStrength = value;
        uiPrefs().edit().putInt(KEY_ACCENT_STRENGTH, value).apply();
        applyThemePalette();
        applyShellPalette();
        settingsRecreatePending = true;
        showSettingsDialog(settingsCategory, "accent:" + value);
    }

    /** «+» и «−» сразу меняют размер внутри карточки. Остальной экран обновится при выходе. */
    private View scaleCard(boolean textScale) {
        LinearLayout card = settingsCardBase();
        card.setTag(textScale ? "scale:text" : "scale:buttons");
        String titleText = textScale ? "Масштаб текста" : "Масштаб кнопок";
        TextView[] head = settingsHeading(card, titleText, textScale ? "Аа" : null);

        LinearLayout big = new LinearLayout(this);
        big.setOrientation(LinearLayout.HORIZONTAL);
        big.setGravity(Gravity.CENTER_VERTICAL);
        big.setClipChildren(false);
        FrameLayout minus = scaleStepButton(textScale ? "scale:text:minus" : "scale:buttons:minus",
                textScale ? "Уменьшить масштаб текста" : "Уменьшить масштаб кнопок",
                R.drawable.ic_v2_minus);
        ImageView minusIcon = (ImageView) minus.getChildAt(0);
        FrameLayout plus = scaleStepButton(textScale ? "scale:text:plus" : "scale:buttons:plus",
                textScale ? "Увеличить масштаб текста" : "Увеличить масштаб кнопок",
                R.drawable.ic_v2_plus);
        ImageView plusIcon = (ImageView) plus.getChildAt(0);
        float scale = textScale ? uiTextScale : uiButtonScale;
        TextView value = shDisplay(Math.round(scale * 100) + "%", 64, 800, SH_INK);
        value.setLetterSpacing(-0.03f);
        fitScaleValue(value);
        big.addView(minus, new LinearLayout.LayoutParams(btn(60), btn(60)));
        LinearLayout.LayoutParams valueLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        valueLp.leftMargin = u(22);
        valueLp.rightMargin = u(22);
        big.addView(value, valueLp);
        big.addView(plus, new LinearLayout.LayoutParams(btn(60), btn(60)));
        LinearLayout.LayoutParams bigLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        bigLp.topMargin = u(18);
        card.addView(big, bigLp);
        String hint = textScale ? "от 85 до 135 %" : "кнопки плеера и вкладки";
        TextView preview = shText(hint, 21, 400, SH_MUTE);
        LinearLayout.LayoutParams previewLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        previewLp.topMargin = u(14);
        card.addView(preview, previewLp);

        Runnable restyle = () -> {
            boolean focused = card.hasFocus();
            styleSettingsCard(card, focused);
            head[0].setTextColor(focused ? SH_ON_INK : SH_INK);
            if (head[1] != null) head[1].setTextColor(focused ? SH_ON_SUB : SH_MUTE);
            value.setTextColor(focused ? SH_ON_INK : SH_INK);
            preview.setTextColor(focused ? SH_ON_SUB : SH_MUTE);
            int idle = focused ? SH_ON_CHIP : ShellUi.alpha(SH_INK, 0.14f);
            int idleInk = focused ? SH_ON_INK : SH_INK;
            styleScaleStep(minus, minusIcon, minus.isFocused(), idle, idleInk);
            styleScaleStep(plus, plusIcon, plus.isFocused(), idle, idleInk);
            invalidateShell();
        };
        restyle.run();
        minus.setOnFocusChangeListener((v, focused) -> restyle.run());
        plus.setOnFocusChangeListener((v, focused) -> restyle.run());
        Runnable applyScale = () -> {
            float now = textScale ? uiTextScale : uiButtonScale;
            value.setText(Math.round(now * 100) + "%");
            if (textScale) {
                head[0].setTextSize(TypedValue.COMPLEX_UNIT_PX, textPx(27));
                head[0].setTypeface(ShellUi.font(this, ShellUi.INTER, 700, 27));
                if (head[1] != null) {
                    head[1].setTextSize(TypedValue.COMPLEX_UNIT_PX, textPx(21));
                    head[1].setTypeface(ShellUi.font(this, ShellUi.INTER, 600, 21));
                }
                preview.setTextSize(TypedValue.COMPLEX_UNIT_PX, textPx(21));
                preview.setTypeface(ShellUi.font(this, ShellUi.INTER, 400, 21));
            } else {
                resizeScaleStep(minus, minusIcon);
                resizeScaleStep(plus, plusIcon);
            }
            fitScaleValue(value);
            card.requestLayout();
            invalidateShell();
        };
        minus.setOnClickListener(v -> bumpShellScale(textScale, -0.05f, applyScale));
        plus.setOnClickListener(v -> bumpShellScale(textScale, 0.05f, applyScale));
        return card;
    }

    private FrameLayout scaleStepButton(String tag, String description, int iconRes) {
        FrameLayout button = new FrameLayout(this);
        button.setTag(tag);
        button.setContentDescription(description);
        button.setClipChildren(false);
        shFocusable(button);
        button.addView(shIcon(iconRes, SH_INK), new FrameLayout.LayoutParams(btn(26), btn(26), Gravity.CENTER));
        return button;
    }

    private void styleScaleStep(FrameLayout button, ImageView icon, boolean hot, int idleFill, int idleInk) {
        button.setBackground(hot ? shHot(-1f) : new ShellUi.Surface().radius(-1f).fill(idleFill));
        icon.setColorFilter(hot ? Color.WHITE : idleInk, PorterDuff.Mode.SRC_IN);
    }

    private void resizeScaleStep(FrameLayout button, ImageView icon) {
        ViewGroup.LayoutParams lp = button.getLayoutParams();
        lp.width = btn(60);
        lp.height = btn(60);
        button.setLayoutParams(lp);
        ViewGroup.LayoutParams iconLp = icon.getLayoutParams();
        iconLp.width = btn(26);
        iconLp.height = btn(26);
        icon.setLayoutParams(iconLp);
    }

    private void bumpShellScale(boolean textScale, float delta, Runnable applied) {
        float current = textScale ? uiTextScale : uiButtonScale;
        float next = clampFloat(Math.round((current + delta) * 20f) / 20f, 0.85f, 1.35f);
        if (next == current) return;
        if (textScale) {
            uiTextScale = next;
            uiPrefs().edit().putFloat(KEY_TEXT_SCALE, next).apply();
        } else {
            uiButtonScale = next;
            uiPrefs().edit().putFloat(KEY_BUTTON_SCALE, next).apply();
        }
        settingsRecreatePending = true;
        applied.run();
    }

    /** «135%» помещается рядом с кнопками максимального размера, меньший масштаб заметно меньше. */
    private void fitScaleValue(TextView value) {
        int reserved = Math.round(u(60) * 1.35f) * 2 + u(44);
        int available = u(408 - 56) - reserved;
        float maxPx = 64f * shellScale * 1.35f;
        value.setTypeface(ShellUi.font(this, ShellUi.MEDEO, 800, 64));
        value.setTextSize(TypedValue.COMPLEX_UNIT_PX, maxPx);
        float width = value.getPaint().measureText("135%");
        if (available > 0 && width > available) maxPx *= available / width;
        value.setTextSize(TypedValue.COMPLEX_UNIT_PX, maxPx * (uiTextScale / 1.35f));
    }

    private View densityCard() {
        String[] values = {"dense", "normal", "comfortable"};
        String[] labels = {"плотный", "обычный", "свободный"};
        LinearLayout card = settingsCardBase();
        settingsHeading(card, "Плотность списка", null);
        LinearLayout segments = new LinearLayout(this);
        segments.setOrientation(LinearLayout.HORIZONTAL);
        segments.setPadding(u(6), u(6), u(6), u(6));
        segments.setBackground(new ShellUi.Surface().radius(-1f)
                .fill(shellDay ? ShellUi.alpha(SH_INK, 0.06f) : ShellUi.alpha(0x000000, 0.25f)));
        List<Runnable> restyles = new ArrayList<>();
        for (int i = 0; i < values.length; i++) {
            String value = values[i];
            TextView segment = shText(labels[i], 19, 600, SH_MUTE);
            segment.setGravity(Gravity.CENTER);
            // CSS lets «свободный» overflow its 12px padding; Android would ellipsize it instead.
            segment.setPadding(u(8), 0, u(8), 0);
            segment.setTag("density:" + value);
            shFocusable(segment);
            Runnable restyle = () -> {
                boolean selected = value.equals(listDensity);
                boolean focused = segment.isFocused();
                if (focused) segment.setBackground(shHot(-1f));
                else if (selected) segment.setBackground(new ShellUi.Surface().radius(-1f).fill(SH_ON));
                else segment.setBackground(null);
                segment.setTextColor(focused ? Color.WHITE : (selected ? SH_ON_INK : SH_MUTE));
            };
            restyles.add(restyle);
            restyle.run();
            shOnFocus(segment, restyle, 1f);
            segment.setOnClickListener(v -> {
                if (value.equals(listDensity)) return;
                listDensity = value;
                uiPrefs().edit().putString(KEY_LIST_DENSITY, value).apply();
                settingsRecreatePending = true;
                for (Runnable r : restyles) r.run();
            });
            LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.MATCH_PARENT, 1f);
            if (i > 0) lp.leftMargin = u(2);
            segments.addView(segment, lp);
        }
        LinearLayout.LayoutParams segLp = new LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, u(64));
        segLp.topMargin = u(30);
        card.addView(segments, segLp);
        return card;
    }

    private View settingsToggleCard(String tag, String label, String subtitle, boolean on, ShellToggle apply) {
        LinearLayout card = new LinearLayout(this);
        card.setOrientation(LinearLayout.HORIZONTAL);
        card.setGravity(Gravity.CENTER_VERTICAL);
        card.setClipChildren(false);
        card.setPadding(u(28), u(18), u(28), u(18));
        card.setMinimumHeight(u(120));
        card.setTag(tag);
        shFocusable(card);
        card.setContentDescription(label);
        LinearLayout texts = new LinearLayout(this);
        texts.setOrientation(LinearLayout.VERTICAL);
        TextView name = shText(label, 25, 700, SH_INK);
        name.setSingleLine(false);
        name.setMaxLines(2);
        if (subtitle == null) name.setMaxWidth(u(260));
        texts.addView(name);
        TextView sub = null;
        if (subtitle != null) {
            sub = shText(subtitle, 21, 400, SH_MUTE);
            sub.setSingleLine(false);
            sub.setMaxLines(2);
            LinearLayout.LayoutParams subLp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
            subLp.topMargin = u(6);
            texts.addView(sub, subLp);
        }
        card.addView(texts, new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        FrameLayout track = new FrameLayout(this);
        View knob = new View(this);
        FrameLayout.LayoutParams knobLp = new FrameLayout.LayoutParams(u(34), u(34), Gravity.CENTER_VERTICAL);
        knobLp.leftMargin = u(5);
        track.addView(knob, knobLp);
        LinearLayout.LayoutParams trackLp = new LinearLayout.LayoutParams(u(76), u(44));
        trackLp.leftMargin = u(20);
        card.addView(track, trackLp);

        final boolean[] state = {on};
        final TextView subView = sub;
        Runnable restyle = () -> {
            boolean focused = card.isFocused();
            styleSettingsCard(card, focused);
            name.setTextColor(focused ? SH_ON_INK : SH_INK);
            if (subView != null) subView.setTextColor(focused ? SH_ON_SUB : SH_MUTE);
            int ink = focused ? SH_ON_INK : SH_INK;
            track.setBackground(state[0] ? shHot(-1f)
                    : new ShellUi.Surface().radius(-1f).fill(ShellUi.alpha(ink, 0.18f)));
            ShellUi.Surface knobBg = new ShellUi.Surface().radius(-1f).fill(Color.WHITE);
            if (!state[0] && (focused != shellDay)) knobBg.stroke(ShellUi.alpha(0x140F2E, 0.14f), hair());
            knob.setBackground(knobBg);
            knob.setTranslationX(state[0] ? u(32) : 0f);
        };
        restyle.run();
        shOnFocus(card, restyle, 1.03f);
        card.setOnClickListener(v -> {
            state[0] = !state[0];
            apply.set(state[0]);
            restyle.run();
        });
        return card;
    }

    private View settingsActionCard(String tag, int category, int iconRes, String title, String subtitle,
                                    View.OnClickListener click) {
        return settingsActionCard(tag, category, iconRes, title, subtitle, click, false);
    }

    /** expanded — под карточкой открыта её панель: шеврон смотрит вниз, рамка в цвет акцента. */
    private View settingsActionCard(String tag, int category, int iconRes, String title, String subtitle,
                                    View.OnClickListener click, boolean expanded) {
        LinearLayout card = new LinearLayout(this);
        card.setOrientation(LinearLayout.HORIZONTAL);
        card.setGravity(Gravity.CENTER_VERTICAL);
        card.setClipChildren(false);
        card.setPadding(u(24), u(22), u(28), u(22));
        card.setMinimumHeight(u(132));
        card.setTag(tag);
        shFocusable(card);
        card.setContentDescription(title);
        card.addView(settingsIconCircle(category, iconRes, u(64), u(30)), new LinearLayout.LayoutParams(u(64), u(64)));
        LinearLayout texts = new LinearLayout(this);
        texts.setOrientation(LinearLayout.VERTICAL);
        TextView name = shText(title, 27, 700, SH_INK);
        texts.addView(name);
        TextView sub = shText(subtitle == null ? "" : subtitle, 21, 400, SH_MUTE);
        sub.setTag(tag + ":sub");
        sub.setSingleLine(false);
        sub.setMaxLines(2);
        LinearLayout.LayoutParams subLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        subLp.topMargin = u(6);
        texts.addView(sub, subLp);
        LinearLayout.LayoutParams textsLp = new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f);
        textsLp.leftMargin = u(22);
        card.addView(texts, textsLp);
        ImageView chevron = shIcon(R.drawable.ic_v2_chevron_right, SH_MUTE);
        if (expanded) chevron.setRotation(90f);
        LinearLayout.LayoutParams chevronLp = new LinearLayout.LayoutParams(u(28), u(28));
        chevronLp.leftMargin = u(16);
        card.addView(chevron, chevronLp);
        Runnable restyle = () -> {
            boolean focused = card.isFocused();
            styleSettingsCard(card, focused);
            if (expanded && !focused) {
                card.setBackground(new ShellUi.Surface().radius(u(30))
                        .fill(shellDay ? SH_GLASS : ShellUi.alpha(0xFFFFFF, 0.075f))
                        .stroke(ShellUi.alpha(SH_HOT[0], 0.85f), u(3)));
            }
            name.setTextColor(focused ? SH_ON_INK : SH_INK);
            sub.setTextColor(focused ? SH_ON_SUB : SH_MUTE);
            chevron.setColorFilter(focused ? SH_ON_INK : SH_MUTE, PorterDuff.Mode.SRC_IN);
        };
        restyle.run();
        shOnFocus(card, restyle, 1.03f);
        card.setOnClickListener(click);
        return card;
    }

    private interface TextSink {
        void set(String value);
    }

    /** Перерисовать карточки раздела, не теряя фокус: tag задаёт цель, иначе — текущий элемент. */
    private void refreshSettingsGrid(String focusTag) {
        if (settingsGrid == null || settingsOverlay == null) return;
        View focus = getCurrentFocus();
        boolean focusInGrid = focus != null && isInside(focus, settingsGrid);
        String tag = focusTag;
        if (tag == null && focusInGrid && focus.getTag() instanceof String) tag = (String) focus.getTag();
        renderSettingsGrid();
        View target = tag == null ? null : settingsGrid.findViewWithTag(tag);
        if (target != null) target.requestFocus();
        else if (focusInGrid) focusFirstSettingsControl();
        invalidateShell();
    }

    /** Пилюля внутри карточки: выбор (selected — белая с галочкой) или действие (primary — градиент). */
    private LinearLayout settingsPill(String tag, String label, boolean selected, boolean primary) {
        LinearLayout pill = new LinearLayout(this);
        pill.setOrientation(LinearLayout.HORIZONTAL);
        pill.setGravity(Gravity.CENTER);
        pill.setPadding(u(26), 0, u(26), 0);
        pill.setClipChildren(false);
        pill.setTag(tag);
        shFocusable(pill);
        pill.setContentDescription(label);
        ImageView check = null;
        if (selected) {
            check = shIcon(R.drawable.ic_v2_check, SH_HOT[0]);
            LinearLayout.LayoutParams checkLp = new LinearLayout.LayoutParams(u(22), u(22));
            checkLp.rightMargin = u(10);
            pill.addView(check, checkLp);
        }
        TextView text = shText(label, 22, 600, SH_INK);
        text.setMaxWidth(u(560));
        pill.addView(text);
        final ImageView checkView = check;
        Runnable restyle = () -> {
            boolean focused = pill.isFocused();
            ShellUi.Surface bg;
            int ink;
            if (primary || focused) {
                bg = shHot(-1f);
                if (focused) {
                    bg.ring(0f, u(4), shellDay ? SH_INK : ShellUi.alpha(0xFFFFFF, 0.85f))
                            .glow(ShellUi.alpha(SH_HOT[0], 0.5f), u(36), u(10));
                }
                ink = Color.WHITE;
            } else if (selected) {
                bg = new ShellUi.Surface().radius(-1f).fill(SH_ON);
                ink = SH_ON_INK;
            } else {
                bg = new ShellUi.Surface().radius(-1f)
                        .fill(ShellUi.alpha(SH_INK, shellDay ? 0.06f : 0.08f)).stroke(SH_EDGE, hair());
                ink = SH_INK;
            }
            pill.setBackground(bg);
            text.setTextColor(ink);
            if (checkView != null) checkView.setColorFilter(focused ? Color.WHITE : SH_HOT[0], PorterDuff.Mode.SRC_IN);
        };
        restyle.run();
        shOnFocus(pill, restyle, 1f);
        return pill;
    }

    private FrameLayout settingsIconPill(String tag, int iconRes, String description) {
        FrameLayout button = new FrameLayout(this);
        button.setTag(tag);
        shFocusable(button);
        button.setClipChildren(false);
        button.setContentDescription(description);
        ImageView icon = shIcon(iconRes, SH_INK);
        button.addView(icon, new FrameLayout.LayoutParams(u(24), u(24), Gravity.CENTER));
        Runnable restyle = () -> {
            boolean focused = button.isFocused();
            ShellUi.Surface bg = focused ? shHot(-1f).ring(0f, u(4), shellDay ? SH_INK : ShellUi.alpha(0xFFFFFF, 0.85f))
                    : new ShellUi.Surface().radius(-1f).fill(ShellUi.alpha(SH_INK, shellDay ? 0.06f : 0.08f))
                            .stroke(SH_EDGE, hair());
            button.setBackground(bg);
            icon.setColorFilter(focused ? Color.WHITE : SH_INK, PorterDuff.Mode.SRC_IN);
        };
        restyle.run();
        shOnFocus(button, restyle, 1f);
        return button;
    }

    /** Поле ввода в оформлении поиска: стеклянная пилюля, в фокусе — светлее и с обводкой. */
    private EditText settingsField(String tag, String hint, String value, boolean numeric, TextSink draft) {
        EditText field = new EditText(this, null, 0, R.style.SidiSearchEdit);
        field.setTag(tag);
        field.setSingleLine(true);
        field.setText(value);
        field.setHint(hint);
        field.setTextColor(SH_INK);
        field.setHintTextColor(ShellUi.alpha(SH_INK, 0.5f));
        field.setTextSize(TypedValue.COMPLEX_UNIT_PX, textPx(24));
        field.setTypeface(ShellUi.font(this, ShellUi.INTER, 500, 24));
        field.setIncludeFontPadding(false);
        field.setGravity(Gravity.CENTER_VERTICAL | Gravity.START);
        field.setPadding(u(26), 0, u(26), 0);
        field.setHighlightColor(ShellUi.alpha(SH_HOT[0], 0.35f));
        field.setInputType(numeric ? android.text.InputType.TYPE_CLASS_NUMBER
                : android.text.InputType.TYPE_CLASS_TEXT | android.text.InputType.TYPE_TEXT_VARIATION_URI);
        clearFieldChrome(field);
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.LOLLIPOP) field.setBackgroundTintList(null);
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
            GradientDrawable cursor = new GradientDrawable();
            cursor.setColor(SH_HOT[0]);
            cursor.setSize(Math.max(2, u(3)), u(28));
            field.setTextCursorDrawable(cursor);
        }
        int idleFill = shellDay ? SH_GLASS : ShellUi.alpha(0xFFFFFF, 0.07f);
        Runnable restyle = () -> {
            boolean focused = field.hasFocus();
            field.setBackground(new ShellUi.Surface().radius(-1f)
                    .fill(focused ? SH_GLASS_HI : idleFill)
                    .stroke(focused ? ShellUi.alpha(SH_INK, 0.55f) : SH_EDGE, focused ? u(3) : hair()));
            invalidateShell();
        };
        restyle.run();
        field.setOnFocusChangeListener((v, focused) -> restyle.run());
        field.addTextChangedListener(new android.text.TextWatcher() {
            @Override
            public void beforeTextChanged(CharSequence s, int start, int count, int after) {
            }

            @Override
            public void onTextChanged(CharSequence s, int start, int before, int count) {
            }

            @Override
            public void afterTextChanged(android.text.Editable s) {
                draft.set(s.toString());
            }
        });
        return field;
    }

    private void hideKeyboardFor(View view) {
        try {
            InputMethodManager input = (InputMethodManager) getSystemService(Context.INPUT_METHOD_SERVICE);
            if (input != null && view != null) input.hideSoftInputFromWindow(view.getWindowToken(), 0);
        } catch (Throwable ignored) {
        }
    }

    /** Пилюли переносятся по строкам, как flex-wrap: ширина каждой известна после measure. */
    private LinearLayout settingsFlow(List<View> items, int maxWidth, int height, int gap) {
        LinearLayout rows = new LinearLayout(this);
        rows.setOrientation(LinearLayout.VERTICAL);
        rows.setClipChildren(false);
        LinearLayout row = null;
        int used = 0;
        int widthSpec = View.MeasureSpec.makeMeasureSpec(0, View.MeasureSpec.UNSPECIFIED);
        int heightSpec = View.MeasureSpec.makeMeasureSpec(height, View.MeasureSpec.EXACTLY);
        for (View item : items) {
            item.measure(widthSpec, heightSpec);
            int width = item.getMeasuredWidth();
            if (row == null || used + gap + width > maxWidth) {
                row = new LinearLayout(this);
                row.setOrientation(LinearLayout.HORIZONTAL);
                row.setClipChildren(false);
                LinearLayout.LayoutParams rowLp = new LinearLayout.LayoutParams(
                        ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
                if (rows.getChildCount() > 0) rowLp.topMargin = gap;
                rows.addView(row, rowLp);
                used = 0;
            }
            LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, height);
            if (row.getChildCount() > 0) {
                lp.leftMargin = gap;
                used += gap;
            }
            row.addView(item, lp);
            used += width;
        }
        return rows;
    }

    /** «Плеер» → подмена адреса: все правила списком from → to, новое правило в той же карточке. */
    private View addressRulesCard() {
        // ADDRESS_RULES_COMBINED: список подмен и форма нового правила живут в одной карточке.
        LinearLayout card = settingsCardBase();
        String activeLabel = playerUrlRules.activeRuleLabel();
        settingsHeading(card, "Подмена адреса", phonePlayerSurface() ? null : activeLabel);
        if (phonePlayerSurface()) {
            TextView active = settingsWrapText(activeLabel, 16, 600, SH_MUTE);
            LinearLayout.LayoutParams activeLp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
            activeLp.topMargin = u(6);
            card.addView(active, activeLp);
        }
        TextView note = settingsWrapText(
                "Меняет часть ссылки перед открытием плеера. Открытый плеер перезагрузится.",
                21, 400, SH_MUTE);
        LinearLayout.LayoutParams noteLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        noteLp.topMargin = u(8);
        card.addView(note, noteLp);

        String activeId = playerUrlRules.activeRuleId();
        LinearLayout list = new LinearLayout(this);
        list.setOrientation(LinearLayout.VERTICAL);
        list.setClipChildren(false);
        list.addView(addressRuleRow("", "без подмены", "открывать исходную ссылку",
                activeId.isEmpty(), false), addressRuleRowLp(false));
        for (PlayerUrlRules.Rule rule : playerUrlRules.allRules()) {
            list.addView(addressRuleRow(rule.id, PlayerUrlRules.substitutionLabel(rule),
                    rule.builtIn ? "встроенное правило" : "своё правило",
                    rule.id.equals(activeId), !rule.builtIn), addressRuleRowLp(true));
        }
        LinearLayout.LayoutParams listLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        listLp.topMargin = u(16);
        card.addView(list, listLp);
        fillAddressNewRuleForm(card);
        return card;
    }

    private LinearLayout.LayoutParams addressRuleRowLp(boolean spaced) {
        LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        if (spaced) lp.topMargin = u(8);
        return lp;
    }

    private TextView settingsWrapText(String value, float css, int weight, int color) {
        TextView text = shText(value, css, weight, color);
        text.setSingleLine(false);
        text.setMaxLines(4);
        text.setEllipsize(null);
        return text;
    }

    private View addressRuleRow(String id, String substitution, String kind, boolean selected, boolean custom) {
        LinearLayout row = new LinearLayout(this);
        row.setOrientation(LinearLayout.HORIZONTAL);
        row.setGravity(Gravity.CENTER_VERTICAL);
        row.setClipChildren(false);

        LinearLayout pill = new LinearLayout(this);
        pill.setOrientation(LinearLayout.HORIZONTAL);
        pill.setGravity(Gravity.CENTER_VERTICAL);
        pill.setPadding(u(18), u(12), u(18), u(12));
        pill.setClipChildren(false);
        pill.setTag("rule:" + id);
        shFocusable(pill);
        pill.setContentDescription(substitution + ", " + kind);
        ImageView check = null;
        if (selected) {
            check = shIcon(R.drawable.ic_v2_check, SH_HOT[0]);
            LinearLayout.LayoutParams checkLp = new LinearLayout.LayoutParams(u(22), u(22));
            checkLp.rightMargin = u(10);
            pill.addView(check, checkLp);
        }
        LinearLayout texts = new LinearLayout(this);
        texts.setOrientation(LinearLayout.VERTICAL);
        TextView title = settingsWrapText(substitution, phonePlayerSurface() ? 18 : 22, 700, SH_INK);
        title.setMaxLines(2);
        TextView sub = settingsWrapText(kind, phonePlayerSurface() ? 14 : 18, 400, SH_MUTE);
        sub.setMaxLines(1);
        texts.addView(title, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));
        LinearLayout.LayoutParams subLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        subLp.topMargin = u(3);
        texts.addView(sub, subLp);
        pill.addView(texts, new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        final ImageView checkView = check;
        final TextView titleView = title;
        final TextView subView = sub;
        Runnable restyle = () -> {
            boolean focused = pill.isFocused();
            ShellUi.Surface bg;
            int ink;
            int mute;
            if (focused) {
                bg = shHot(-1f);
                bg.ring(0f, u(4), shellDay ? SH_INK : ShellUi.alpha(0xFFFFFF, 0.85f))
                        .glow(ShellUi.alpha(SH_HOT[0], 0.5f), u(36), u(10));
                ink = Color.WHITE;
                mute = ShellUi.alpha(0xFFFFFF, 0.82f);
            } else if (selected) {
                bg = new ShellUi.Surface().radius(u(22)).fill(SH_ON);
                ink = SH_ON_INK;
                mute = ShellUi.alpha(SH_ON_INK, 0.62f);
            } else {
                bg = new ShellUi.Surface().radius(u(22))
                        .fill(ShellUi.alpha(SH_INK, shellDay ? 0.06f : 0.08f)).stroke(SH_EDGE, hair());
                ink = SH_INK;
                mute = SH_MUTE;
            }
            pill.setBackground(bg);
            titleView.setTextColor(ink);
            subView.setTextColor(mute);
            if (checkView != null) checkView.setColorFilter(focused ? Color.WHITE : SH_HOT[0], PorterDuff.Mode.SRC_IN);
        };
        restyle.run();
        shOnFocus(pill, restyle, 1f);
        pill.setOnClickListener(v -> {
            String before = playerUrlRules.activeRuleId();
            playerUrlRules.setActiveRule(id);
            if (!before.equals(playerUrlRules.activeRuleId())) reloadActivePlayerForReplacementRule();
            refreshSettingsGrid("rule:" + id);
        });
        row.addView(pill, new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        if (!custom) return row;
        FrameLayout remove = settingsIconPill("rule-del:" + id, R.drawable.ic_v2_x, "Удалить правило " + substitution);
        remove.setOnClickListener(v -> {
            String before = playerUrlRules.activeRuleId();
            if (!playerUrlRules.deleteCustomRule(id)) return;
            if (!before.equals(playerUrlRules.activeRuleId())) reloadActivePlayerForReplacementRule();
            refreshSettingsGrid("rule:" + playerUrlRules.activeRuleId());
        });
        int removeSize = phonePlayerSurface() ? u(48) : u(60);
        LinearLayout.LayoutParams removeLp = new LinearLayout.LayoutParams(removeSize, removeSize);
        removeLp.leftMargin = u(8);
        row.addView(remove, removeLp);
        return row;
    }

    private void fillAddressNewRuleForm(LinearLayout card) {
        View divider = new View(this);
        divider.setBackgroundColor(SH_EDGE);
        LinearLayout.LayoutParams dividerLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, Math.max(1, u(1)));
        dividerLp.topMargin = u(20);
        card.addView(divider, dividerLp);
        TextView formTitle = shText("Новое правило", phonePlayerSurface() ? 18 : 22, 700, SH_INK);
        LinearLayout.LayoutParams titleLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        titleLp.topMargin = u(22);
        card.addView(formTitle, titleLp);
        TextView formNote = settingsWrapText("Добавленное правило сразу станет активным.",
                phonePlayerSurface() ? 14 : 18, 400, SH_MUTE);
        LinearLayout.LayoutParams formNoteLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        formNoteLp.topMargin = u(4);
        card.addView(formNote, formNoteLp);

        boolean stack = phonePortraitUi();
        LinearLayout form = new LinearLayout(this);
        form.setOrientation(stack ? LinearLayout.VERTICAL : LinearLayout.HORIZONTAL);
        form.setGravity(stack ? Gravity.START : Gravity.CENTER_VERTICAL);
        form.setClipChildren(false);
        EditText from = settingsField("rule-new:from", "Что заменить", addressDraftFrom, false,
                value -> addressDraftFrom = value);
        from.setImeOptions(EditorInfo.IME_ACTION_NEXT);
        EditText to = settingsField("rule-new:to", "На что заменить", addressDraftTo, false,
                value -> addressDraftTo = value);
        to.setImeOptions(EditorInfo.IME_ACTION_DONE);
        LinearLayout add = settingsPill("rule-new:add", "Добавить", false, true);
        if (stack) {
            form.addView(from, new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, u(56)));
            LinearLayout.LayoutParams toLp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, u(56));
            toLp.topMargin = u(10);
            form.addView(to, toLp);
            LinearLayout.LayoutParams addLp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, u(56));
            addLp.topMargin = u(10);
            form.addView(add, addLp);
        } else {
            form.addView(from, new LinearLayout.LayoutParams(0, u(64), 1f));
            ImageView arrow = shIcon(R.drawable.ic_v2_chevron_right, SH_MUTE);
            LinearLayout.LayoutParams arrowLp = new LinearLayout.LayoutParams(u(28), u(28));
            arrowLp.leftMargin = u(14);
            arrowLp.rightMargin = u(14);
            form.addView(arrow, arrowLp);
            form.addView(to, new LinearLayout.LayoutParams(0, u(64), 1f));
            LinearLayout.LayoutParams addLp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.WRAP_CONTENT, u(64));
            addLp.leftMargin = u(18);
            form.addView(add, addLp);
        }
        LinearLayout.LayoutParams formLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        formLp.topMargin = u(12);
        card.addView(form, formLp);
        boolean error = !addressRuleError.isEmpty();
        TextView hint = settingsWrapText(error ? addressRuleError
                        : "Например: kinopoisk.ru → kino.win. OK на поле открывает клавиатуру.",
                21, error ? 600 : 400, error ? SH_HOT[0] : SH_MUTE);
        LinearLayout.LayoutParams hintLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        hintLp.topMargin = u(12);
        card.addView(hint, hintLp);

        Runnable submit = () -> {
            hideKeyboardFor(card);
            String a = from.getText().toString().trim();
            String b = to.getText().toString().trim();
            if (a.isEmpty()) {
                addressRuleError = "Введите, что заменить";
                refreshSettingsGrid("rule-new:from");
                return;
            }
            if (b.isEmpty()) {
                addressRuleError = "Введите, на что заменить";
                refreshSettingsGrid("rule-new:to");
                return;
            }
            try {
                PlayerUrlRules.Rule rule = playerUrlRules.addCustomRule(a, b);
                addressDraftFrom = "";
                addressDraftTo = "";
                addressRuleError = "";
                reloadActivePlayerForReplacementRule();
                refreshSettingsGrid("rule:" + rule.id);
            } catch (Throwable failure) {
                addressRuleError = "Не удалось сохранить правило";
                refreshSettingsGrid("rule-new:add");
            }
        };
        add.setOnClickListener(v -> submit.run());
        to.setOnEditorActionListener((v, actionId, event) -> {
            if (actionId != EditorInfo.IME_ACTION_DONE) return false;
            submit.run();
            return true;
        });
    }

    private View updateSourcesCard() {
        LinearLayout card = settingsCardBase();
        settingsHeading(card, "Источники обновлений", phonePlayerSurface() ? null : "update.json");
        TextView note = settingsWrapText(
                "При проверке опрашиваются все источники; ставится версия с самым большим номером.",
                21, 400, SH_MUTE);
        LinearLayout.LayoutParams noteLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        noteLp.topMargin = u(8);
        card.addView(note, noteLp);

        LinearLayout list = new LinearLayout(this);
        list.setOrientation(LinearLayout.VERTICAL);
        list.setClipChildren(false);
        list.addView(updateFeedRow(null, "nicemanfromniceplace/sidi-i-smotri",
                "встроенный источник"), addressRuleRowLp(false));
        list.addView(updateFeedRow(null, "freemoviesforfreepeople/sidi-i-smotri-updates",
                "встроенный источник"), addressRuleRowLp(true));
        for (String feed : UpdateManager.extraUpdateUrls(this)) {
            list.addView(updateFeedRow(feed, UpdateManager.updateFeedLabel(feed),
                    "свой источник"), addressRuleRowLp(true));
        }
        LinearLayout.LayoutParams listLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        listLp.topMargin = u(16);
        card.addView(list, listLp);
        fillUpdateFeedForm(card);
        return card;
    }

    private View updateFeedRow(String feedUrl, String title, String kind) {
        boolean removable = feedUrl != null && !feedUrl.isEmpty();
        LinearLayout row = new LinearLayout(this);
        row.setOrientation(LinearLayout.HORIZONTAL);
        row.setGravity(Gravity.CENTER_VERTICAL);
        row.setClipChildren(false);

        LinearLayout pill = new LinearLayout(this);
        pill.setOrientation(LinearLayout.HORIZONTAL);
        pill.setGravity(Gravity.CENTER_VERTICAL);
        pill.setPadding(u(18), u(12), u(18), u(12));
        pill.setClipChildren(false);
        if (removable) pill.setTag("update-feed:" + feedUrl.hashCode());
        shFocusable(pill);
        pill.setContentDescription(title + ", " + kind);
        LinearLayout texts = new LinearLayout(this);
        texts.setOrientation(LinearLayout.VERTICAL);
        TextView titleView = settingsWrapText(title, phonePlayerSurface() ? 18 : 22, 700, SH_INK);
        titleView.setMaxLines(2);
        TextView sub = settingsWrapText(kind, phonePlayerSurface() ? 14 : 18, 400, SH_MUTE);
        sub.setMaxLines(1);
        texts.addView(titleView, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));
        LinearLayout.LayoutParams subLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        subLp.topMargin = u(3);
        texts.addView(sub, subLp);
        pill.addView(texts, new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        Runnable restyle = () -> pill.setBackground(pill.isFocused()
                ? new ShellUi.Surface().radius(-1f).fill(SH_GLASS_HI).stroke(ShellUi.alpha(SH_INK, 0.55f), u(3))
                : new ShellUi.Surface().radius(-1f).fill(ShellUi.alpha(SH_INK, shellDay ? 0.04f : 0.06f))
                        .stroke(SH_EDGE, hair()));
        restyle.run();
        shOnFocus(pill, restyle, 1f);

        row.addView(pill, new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        if (removable) {
            final String storedFeed = feedUrl;
            FrameLayout remove = settingsIconPill("update-feed-del:" + storedFeed.hashCode(), R.drawable.ic_v2_x,
                    "Удалить источник " + title);
            remove.setOnClickListener(v -> {
                UpdateManager.removeExtraUpdateUrl(this, storedFeed);
                refreshSettingsGrid("update-feed:new");
            });
            LinearLayout.LayoutParams removeLp = new LinearLayout.LayoutParams(u(56), u(56));
            removeLp.leftMargin = u(10);
            row.addView(remove, removeLp);
        }
        return row;
    }

    private void fillUpdateFeedForm(LinearLayout card) {
        View divider = new View(this);
        divider.setBackgroundColor(SH_EDGE);
        LinearLayout.LayoutParams dividerLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, Math.max(1, u(1)));
        dividerLp.topMargin = u(20);
        card.addView(divider, dividerLp);
        TextView formTitle = shText("Свой репозиторий", phonePlayerSurface() ? 18 : 22, 700, SH_INK);
        LinearLayout.LayoutParams titleLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        titleLp.topMargin = u(22);
        card.addView(formTitle, titleLp);

        boolean stack = phonePortraitUi();
        LinearLayout form = new LinearLayout(this);
        form.setOrientation(stack ? LinearLayout.VERTICAL : LinearLayout.HORIZONTAL);
        form.setGravity(stack ? Gravity.START : Gravity.CENTER_VERTICAL);
        form.setClipChildren(false);
        EditText field = settingsField("update-feed:new", "github.com/владелец/репо или ссылка update.json",
                updateFeedDraft, false, value -> updateFeedDraft = value);
        field.setImeOptions(EditorInfo.IME_ACTION_DONE);
        LinearLayout add = settingsPill("update-feed:add", "Добавить", false, true);
        if (stack) {
            form.addView(field, new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, u(56)));
            LinearLayout.LayoutParams addLp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, u(56));
            addLp.topMargin = u(10);
            form.addView(add, addLp);
        } else {
            form.addView(field, new LinearLayout.LayoutParams(0, u(64), 1f));
            LinearLayout.LayoutParams addLp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.WRAP_CONTENT, u(64));
            addLp.leftMargin = u(18);
            form.addView(add, addLp);
        }
        LinearLayout.LayoutParams formLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        formLp.topMargin = u(12);
        card.addView(form, formLp);

        boolean error = !updateFeedError.isEmpty();
        TextView hint = settingsWrapText(error ? updateFeedError
                        : "Можно вставить github.com/владелец/репо — будет взят main/update.json.",
                21, error ? 600 : 400, error ? SH_HOT[0] : SH_MUTE);
        LinearLayout.LayoutParams hintLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        hintLp.topMargin = u(12);
        card.addView(hint, hintLp);

        Runnable submit = () -> {
            hideKeyboardFor(card);
            String raw = field.getText().toString().trim();
            if (raw.isEmpty()) {
                updateFeedError = "Введите адрес репозитория";
                refreshSettingsGrid("update-feed:new");
                return;
            }
            try {
                if (!UpdateManager.addExtraUpdateUrl(this, raw)) {
                    updateFeedError = "Такой источник уже добавлен";
                    refreshSettingsGrid("update-feed:add");
                    return;
                }
                updateFeedDraft = "";
                updateFeedError = "";
                refreshSettingsGrid("update-feed:add");
            } catch (IllegalArgumentException badUrl) {
                updateFeedError = badUrl.getMessage() != null ? badUrl.getMessage()
                        : "Не удалось разобрать адрес";
                refreshSettingsGrid("update-feed:new");
            }
        };
        add.setOnClickListener(v -> submit.run());
        field.setOnEditorActionListener((v, actionId, event) -> {
            if (actionId != EditorInfo.IME_ACTION_DONE) return false;
            submit.run();
            return true;
        });
    }

    private void toggleSystemPanel(int panel) {
        boolean open = settingsSystemPanel != panel;
        settingsSystemPanel = open ? panel : SYSTEM_PANEL_NONE;
        String focus = panel == SYSTEM_PANEL_DIAGNOSTICS ? "action:diagnostics" : "action:sleep";
        if (open && panel == SYSTEM_PANEL_DIAGNOSTICS && activeDiagnosticsResult == null
                && diagnosticsState != DIAGNOSTICS_COLLECTING) {
            startInlineDiagnostics();
        }
        if (open && panel == SYSTEM_PANEL_TIMER) {
            sleepTimerError = "";
            focus = "timer:" + (sleepTimerEndsAt > 0L && isSleepPreset(sleepTimerSetMinutes) ? sleepTimerSetMinutes : 15);
        }
        refreshSettingsGrid(focus);
    }

    /** Назад при открытой панели «Системы» сворачивает её и возвращает фокус на вызвавшую карточку. */
    private boolean collapseSystemPanel() {
        if (settingsOverlay == null || settingsCategory != 3 || settingsSystemPanel == SYSTEM_PANEL_NONE) return false;
        View focus = getCurrentFocus();
        if (focus == null || settingsGrid == null || !isInside(focus, settingsGrid)) return false;
        int panel = settingsSystemPanel;
        settingsSystemPanel = SYSTEM_PANEL_NONE;
        refreshSettingsGrid(panel == SYSTEM_PANEL_DIAGNOSTICS ? "action:diagnostics" : "action:sleep");
        return true;
    }

    private String diagnosticsCardSubtitle() {
        if (diagnosticsState == DIAGNOSTICS_COLLECTING) return "Собираю отчёт…";
        if (activeDiagnosticsResult != null) return "Отчёт готов: QR-код и ссылка";
        if (diagnosticsState == DIAGNOSTICS_FAILED) return "Не удалось собрать — OK, чтобы повторить";
        return "Собрать отчёт для разбора проблем";
    }

    private void startInlineDiagnostics() {
        final int generation = ++diagnosticsGeneration;
        diagnosticsState = DIAGNOSTICS_COLLECTING;
        diagnosticsError = "";
        DiagnosticsManager.collectAndServe(this, new DiagnosticsManager.Callback() {
            @Override
            public void onSuccess(DiagnosticsManager.Result result) {
                if (isFinishing() || (Build.VERSION.SDK_INT >= 17 && isDestroyed())
                        || generation != diagnosticsGeneration) {
                    result.stop();
                    return;
                }
                if (activeDiagnosticsResult != null) activeDiagnosticsResult.stop();
                activeDiagnosticsResult = result;
                diagnosticsState = DIAGNOSTICS_IDLE;
                onInlineDiagnosticsChanged(true);
            }

            @Override
            public void onError(String message, Throwable error) {
                if (isFinishing() || (Build.VERSION.SDK_INT >= 17 && isDestroyed())
                        || generation != diagnosticsGeneration) return;
                Log.e("SidiDiagnostics", message, error);
                diagnosticsState = DIAGNOSTICS_FAILED;
                diagnosticsError = message + "\n" + (error == null ? "Неизвестная ошибка" : error.getMessage());
                onInlineDiagnosticsChanged(false);
            }
        });
    }

    private void onInlineDiagnosticsChanged(boolean ready) {
        if (settingsOverlay != null && settingsCategory == 3) {
            refreshSettingsGrid(null);
        } else {
            toast(ready ? "Диагностический отчёт готов: Настройки → Система"
                    : "Не удалось собрать диагностический отчёт");
        }
    }

    private View diagnosticsPanel() {
        LinearLayout card = settingsCardBase();
        DiagnosticsManager.Result result = activeDiagnosticsResult;
        if (diagnosticsState == DIAGNOSTICS_COLLECTING) {
            settingsHeading(card, "Собираю отчёт…", "несколько секунд");
            LinearLayout row = new LinearLayout(this);
            row.setOrientation(LinearLayout.HORIZONTAL);
            row.setGravity(Gravity.CENTER_VERTICAL);
            ProgressBar spinner = new ProgressBar(this);
            spinner.setIndeterminate(true);
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.LOLLIPOP) {
                spinner.setIndeterminateTintList(android.content.res.ColorStateList.valueOf(SH_HOT[0]));
            }
            row.addView(spinner, new LinearLayout.LayoutParams(u(48), u(48)));
            TextView text = shText("Системный лог, сведения о WebView, плеере и устройстве", 22, 400, SH_INK_SOFT);
            LinearLayout.LayoutParams textLp = new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f);
            textLp.leftMargin = u(20);
            row.addView(text, textLp);
            LinearLayout.LayoutParams rowLp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
            rowLp.topMargin = u(22);
            card.addView(row, rowLp);
            return card;
        }
        if (result == null) {
            settingsHeading(card, "Не удалось собрать отчёт", null);
            TextView message = shText(diagnosticsError.isEmpty() ? "Неизвестная ошибка" : diagnosticsError,
                    22, 400, SH_INK_SOFT);
            message.setSingleLine(false);
            message.setMaxLines(3);
            LinearLayout.LayoutParams messageLp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
            messageLp.topMargin = u(12);
            card.addView(message, messageLp);
            LinearLayout retry = settingsPill("diag:retry", "Повторить", false, true);
            retry.setOnClickListener(v -> {
                startInlineDiagnostics();
                refreshSettingsGrid("action:diagnostics");
            });
            LinearLayout.LayoutParams retryLp = new LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, u(60));
            retryLp.topMargin = u(20);
            card.addView(retry, retryLp);
            return card;
        }

        settingsHeading(card, "Отчёт готов", "ссылка работает, пока отчёт не остановлен");
        LinearLayout body = new LinearLayout(this);
        body.setOrientation(LinearLayout.HORIZONTAL);
        body.setClipChildren(false);
        FrameLayout qrFrame = new FrameLayout(this);
        qrFrame.setBackground(new ShellUi.Surface().radius(u(22)).fill(Color.WHITE));
        qrFrame.setPadding(u(12), u(12), u(12), u(12));
        ImageView qr = new ImageView(this);
        qr.setScaleType(ImageView.ScaleType.FIT_CENTER);
        try {
            qr.setImageBitmap(createQrBitmap(result.downloadUrl, u(216)));
        } catch (Exception error) {
            Log.e("SidiDiagnostics", "QR generation failed", error);
        }
        qrFrame.addView(qr, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        body.addView(qrFrame, new LinearLayout.LayoutParams(u(240), u(240)));

        LinearLayout right = new LinearLayout(this);
        right.setOrientation(LinearLayout.VERTICAL);
        right.setClipChildren(false);
        int statusInk = result.fullSystemLog
                ? (shellDay ? 0xFF138A55 : 0xFF7FF0B4) : (shellDay ? 0xFFB8600F : 0xFFFFC27F);
        TextView status = shText(result.fullSystemLog ? "Полный лог" : "Частичный лог", 20, 700, statusInk);
        status.setGravity(Gravity.CENTER);
        status.setPadding(u(16), 0, u(16), 0);
        status.setBackground(new ShellUi.Surface().radius(-1f).fill(ShellUi.alpha(statusInk, 0.16f)));
        right.addView(status, new LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, u(38)));
        TextView instruction = shText("Отсканируйте QR-код или откройте ссылку на телефоне и скачайте архив. "
                        + "Отправьте его в " + TELEGRAM_LOG_URL + ".",
                22, 400, SH_INK_SOFT);
        instruction.setSingleLine(false);
        instruction.setMaxLines(3);
        instruction.setLineSpacing(0f, 1.12f);
        LinearLayout.LayoutParams instructionLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        instructionLp.topMargin = u(14);
        right.addView(instruction, instructionLp);
        TextView url = shText(result.downloadUrl, 22, 600, SH_INK);
        url.setEllipsize(TextUtils.TruncateAt.MIDDLE);
        url.setGravity(Gravity.CENTER_VERTICAL);
        url.setPadding(u(22), 0, u(22), 0);
        url.setBackground(new ShellUi.Surface().radius(-1f)
                .fill(shellDay ? SH_GLASS : ShellUi.alpha(0xFFFFFF, 0.07f)).stroke(SH_EDGE, hair()));
        LinearLayout.LayoutParams urlLp = new LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, u(52));
        urlLp.topMargin = u(14);
        right.addView(url, urlLp);

        LinearLayout actions = new LinearLayout(this);
        actions.setOrientation(LinearLayout.HORIZONTAL);
        actions.setClipChildren(false);
        LinearLayout copy = settingsPill("diag:copy", "Скопировать ссылку", false, true);
        copy.setOnClickListener(v -> {
            ClipboardManager clipboard = (ClipboardManager) getSystemService(Context.CLIPBOARD_SERVICE);
            clipboard.setPrimaryClip(ClipData.newPlainText("Сиди и смотри — диагностика", result.downloadUrl));
            toast("Ссылка скопирована");
        });
        actions.addView(copy, new LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, u(60)));
        LinearLayout again = settingsPill("diag:again", "Собрать заново", false, false);
        again.setOnClickListener(v -> {
            if (activeDiagnosticsResult != null) activeDiagnosticsResult.stop();
            activeDiagnosticsResult = null;
            startInlineDiagnostics();
            refreshSettingsGrid("action:diagnostics");
        });
        LinearLayout.LayoutParams againLp = new LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, u(60));
        againLp.leftMargin = u(14);
        actions.addView(again, againLp);
        LinearLayout stop = settingsPill("diag:stop", "Остановить", false, false);
        stop.setOnClickListener(v -> {
            result.stop();
            if (activeDiagnosticsResult == result) activeDiagnosticsResult = null;
            diagnosticsState = DIAGNOSTICS_IDLE;
            settingsSystemPanel = SYSTEM_PANEL_NONE;
            refreshSettingsGrid("action:diagnostics");
        });
        LinearLayout.LayoutParams stopLp = new LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, u(60));
        stopLp.leftMargin = u(14);
        actions.addView(stop, stopLp);
        LinearLayout.LayoutParams actionsLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        actionsLp.topMargin = u(18);
        right.addView(actions, actionsLp);
        LinearLayout.LayoutParams rightLp = new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f);
        rightLp.leftMargin = u(32);
        body.addView(right, rightLp);
        LinearLayout.LayoutParams bodyLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        bodyLp.topMargin = u(20);
        card.addView(body, bodyLp);
        return card;
    }

    private static boolean isSleepPreset(int minutes) {
        return minutes == 15 || minutes == 30 || minutes == 45 || minutes == 60;
    }

    private String sleepTimerStatusText() {
        if (sleepTimerEndsAt <= 0L) return "Выключен";
        long remaining = Math.max(0L, sleepTimerEndsAt - SystemClock.elapsedRealtime());
        long minutes = Math.max(1L, (remaining + 59_999L) / 60_000L);
        return "Осталось " + minutes + " мин";
    }

    private View sleepTimerPanel() {
        LinearLayout card = settingsCardBase();
        TextView[] head = settingsHeading(card, "Таймер сна", sleepTimerStatusText());
        settingsTimerStatus = head[1];
        boolean active = sleepTimerEndsAt > 0L;
        LinearLayout presets = new LinearLayout(this);
        presets.setOrientation(LinearLayout.HORIZONTAL);
        presets.setClipChildren(false);
        int[] options = {15, 30, 45, 60};
        for (int i = 0; i < options.length; i++) {
            int minutes = options[i];
            LinearLayout pill = settingsPill("timer:" + minutes, minutes + " мин",
                    active && sleepTimerSetMinutes == minutes, false);
            pill.setOnClickListener(v -> startSleepTimerFromSettings(minutes, "timer:" + minutes));
            LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, u(60));
            if (i > 0) lp.leftMargin = u(14);
            presets.addView(pill, lp);
        }
        if (active) {
            LinearLayout off = settingsPill("timer:off", "Отключить", false, false);
            off.setOnClickListener(v -> {
                cancelSleepTimer(false);
                sleepTimerError = "";
                refreshSettingsGrid("timer:15");
            });
            LinearLayout.LayoutParams offLp = new LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, u(60));
            offLp.leftMargin = u(14);
            presets.addView(off, offLp);
        }
        LinearLayout.LayoutParams presetsLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        presetsLp.topMargin = u(22);
        card.addView(presets, presetsLp);

        LinearLayout custom = new LinearLayout(this);
        custom.setOrientation(LinearLayout.HORIZONTAL);
        custom.setGravity(Gravity.CENTER_VERTICAL);
        custom.setClipChildren(false);
        custom.addView(shText("Своё время", 22, 600, SH_INK_SOFT));
        EditText minutesField = settingsField("timer:custom", "1–1440 мин", sleepTimerDraft, true,
                value -> sleepTimerDraft = value);
        minutesField.setImeOptions(EditorInfo.IME_ACTION_DONE);
        LinearLayout.LayoutParams fieldLp = new LinearLayout.LayoutParams(u(240), u(64));
        fieldLp.leftMargin = u(20);
        custom.addView(minutesField, fieldLp);
        LinearLayout start = settingsPill("timer:start", "Запустить", false, true);
        LinearLayout.LayoutParams startLp = new LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, u(64));
        startLp.leftMargin = u(14);
        custom.addView(start, startLp);
        boolean error = !sleepTimerError.isEmpty();
        TextView note = shText(error ? sleepTimerError
                        : "По истечении плеер встанет на паузу, вкладка останется открытой. За минуту до конца — предупреждение.",
                21, error ? 600 : 400, error ? SH_HOT[0] : SH_MUTE);
        note.setSingleLine(false);
        note.setMaxLines(2);
        LinearLayout.LayoutParams noteLp = new LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f);
        noteLp.leftMargin = u(24);
        custom.addView(note, noteLp);
        LinearLayout.LayoutParams customLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        customLp.topMargin = u(20);
        card.addView(custom, customLp);

        Runnable submit = () -> {
            hideKeyboardFor(minutesField);
            int value;
            try {
                value = Integer.parseInt(minutesField.getText().toString().trim());
            } catch (Throwable ignored) {
                value = -1;
            }
            if (value < 1 || value > 1440) {
                sleepTimerError = "Введите число от 1 до 1440 минут";
                refreshSettingsGrid("timer:custom");
                return;
            }
            sleepTimerDraft = "";
            startSleepTimerFromSettings(value, "timer:start");
        };
        start.setOnClickListener(v -> submit.run());
        minutesField.setOnEditorActionListener((v, actionId, event) -> {
            if (actionId != EditorInfo.IME_ACTION_DONE) return false;
            submit.run();
            return true;
        });
        return card;
    }

    private void startSleepTimerFromSettings(int minutes, String focusTag) {
        sleepTimerError = "";
        setSleepTimerMinutes(minutes);
        refreshSettingsGrid(focusTag);
    }

    private LinearLayout.LayoutParams settingsCardButtonParams() {
        LinearLayout.LayoutParams params = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(46));
        params.setMargins(0, 0, 0, dp(12));
        return params;
    }

    private Button settingsButton(String title, String subtitle) {
        Button button = smallButton(title);
        button.setGravity(Gravity.CENTER_VERTICAL | Gravity.START);
        button.setTextSize(13);
        button.setPadding(dp(14), 0, dp(14), 0);
        button.setMaxLines(1);
        return button;
    }

    private String playerUrlFor(MovieRecord record) {
        if (record == null || record.sourceUrl == null || record.sourceUrl.trim().isEmpty()) return "";
        return playerUrlRules == null ? record.playerUrl() : playerUrlRules.apply(record.sourceUrl);
    }

    private boolean isStraversUrl(String rawUrl) {
        if (rawUrl == null || rawUrl.isEmpty()) return false;
        try {
            String host = Uri.parse(rawUrl).getHost();
            if (host == null) return false;
            host = host.toLowerCase(Locale.US);
            return host.equals("stravers.live") || host.endsWith(".stravers.live");
        } catch (Throwable ignored) {
            return false;
        }
    }

    private boolean isSafePlayerRetryUrl(String rawUrl) {
        if (rawUrl == null || rawUrl.isEmpty()) return false;
        if (isDirectPlayerPage(rawUrl) || isVillybizyUrl(rawUrl)) return true;
        try {
            String host = Uri.parse(rawUrl).getHost();
            if (host != null) {
                host = host.toLowerCase(Locale.US);
                if (host.startsWith("bulkikim.")) return true;
                if (playerUrlRules != null && playerUrlRules.isKnownMirrorHost(host)) return true;
            }
        } catch (Throwable ignored) {
        }
        MovieRecord record = activeTab == null ? null : store.get(activeTab.key);
        return record != null && isAllowedPlayerMainFrameNavigation(playerUrlFor(record), rawUrl);
    }

    private void probePlayerIframe(BrowserTab tab, WebView web) {
        if (tab == null || web == null || tab.webView != web) return;
        String js = "(function(){try{var f=document.querySelector('iframe[src*=\\\"stravers.live\\\"]');return f?(f.src||f.getAttribute('src')||''):'';}catch(e){return '';}})();";
        try {
            web.evaluateJavascript(js, value -> {
                if (tab.webView != web || value == null) return;
                try {
                    Object decoded = new JSONTokener(value).nextValue();
                    String src = decoded instanceof String ? (String) decoded : "";
                    if (src.isEmpty()) return;
                    if (!tab.playerIframeSeen) {
                        tab.playerIframeSeen = true;
                        Log.i("SidiPlayer", "PLAYER_IFRAME_CREATED " + src);
                    }
                    markPlayerReady(tab, web, "iframe", src);
                } catch (Throwable ignored) {
                }
            });
        } catch (Throwable ignored) {
        }
    }

    private void applySavedAdRules(WebView web) {
        if (web == null || adRemovalStore == null) return;
        String current = web.getUrl();
        if (current == null || current.isEmpty()) return;
        String host;
        try {
            host = Uri.parse(current).getHost();
        } catch (Throwable ignored) {
            return;
        }
        if (host == null || host.isEmpty()) return;
        List<AdRemovalStore.Rule> rules = adRemovalStore.forHost(host);
        if (rules.isEmpty()) return;
        JSONArray encoded = new JSONArray();
        for (AdRemovalStore.Rule rule : rules) {
            JSONObject o = new JSONObject();
            try {
                o.put("id", rule.id);
                o.put("selector", rule.selector);
                o.put("tag", rule.tag);
                o.put("href", rule.href);
                o.put("text", rule.text);
                encoded.put(o);
            } catch (Throwable ignored) {}
        }
        String js = "(function(){try{var rules=" + encoded + ";" +
                "function playerUrl(u){u=String(u||'').toLowerCase();return /stravers\\.live|bulkikim|villybizy|alloha|kodik|voidboost|videocdn|collaps|hdvb|nextembed\\.ws|shortener2\\.link|videotoday\\.site|obrut\\.show/.test(u);}" +
                "function prot(e){if(!e)return true;var t=(e.tagName||'').toLowerCase();if(t==='html'||t==='body'||t==='video'||t==='audio')return true;" +
                "try{if(e.matches('.kinobox,.kinobox__iframeWrapper,.kinobox_iframe_container')){var fs=e.querySelectorAll('iframe[src]');for(var wi=0;wi<fs.length;wi++){if(playerUrl(fs[wi].src||fs[wi].getAttribute('src')||''))return true;}return false;}}catch(x){}" +
                "if(t==='iframe'){return playerUrl(e.src||e.getAttribute('src')||'');}try{if(e.closest('video,audio'))return true;var fs=e.querySelectorAll('iframe[src]');for(var fi=0;fi<fs.length;fi++){if(playerUrl(fs[fi].src||fs[fi].getAttribute('src')||''))return true;}}catch(x){}return false;}" +
                "function hide(e,id){if(!e||prot(e))return 0;e.setAttribute('data-sidi-manual-hidden','1');e.setAttribute('data-sidi-manual-rule',id||'');e.style.setProperty('display','none','important');e.style.setProperty('visibility','hidden','important');e.style.setProperty('pointer-events','none','important');return 1;}" +
                "function norm(v){return String(v||'').replace(/\\s+/g,' ').trim();}" +
                "function hrefOf(a){try{return new URL(a.getAttribute('href')||a.href||'',location.href).href;}catch(x){return a.href||'';}}" +
                "function fixedAncestor(e){var n=e,best=e,i=0;while(n&&n!==document.body&&i<5){if(prot(n))break;try{var c=getComputedStyle(n),r=n.getBoundingClientRect(),area=r.width*r.height,screen=innerWidth*innerHeight;if((c.position==='fixed'||c.position==='sticky')&&r.width>20&&r.height>20&&area<screen*0.8)return n;if(r.width>20&&r.height>20&&area<screen*0.55)best=n;}catch(x){}n=n.parentElement;i++;}return best;}" +
                "function apply(){var total=0;rules.forEach(function(r){var hit=0;try{document.querySelectorAll(r.selector).forEach(function(e){hit+=hide(e,r.id);});}catch(x){}" +
                "if(!hit&&r.href){try{document.querySelectorAll('a[href]').forEach(function(a){if(hrefOf(a)===r.href){var e=fixedAncestor(a);hit+=hide(e,r.id);}});}catch(x){}}" +
                "if(!hit&&r.text&&r.text.length>=4){try{var tags=r.tag?document.getElementsByTagName(r.tag):document.querySelectorAll('a,button,div,span');for(var i=0;i<tags.length&&i<2500;i++){var e=tags[i];if(norm(e.innerText)===r.text){hit+=hide(fixedAncestor(e),r.id);if(hit)break;}}}catch(x){}}total+=hit;});return total;}" +
                "var total=apply();" +
                "return total;}catch(e){return -1;}})();";
        try {
            final String ruleHost = host;
            final int ruleCount = rules.size();
            web.evaluateJavascript(js, result -> Log.i("SidiAdPicker",
                    "MANUAL_AD_RULES_APPLIED host=" + ruleHost + " rules=" + ruleCount + " hidden=" + result));
        } catch (Throwable ignored) {}
    }


    private void startAdRemovalMode(BrowserTab tab) {
        if (tab == null || tab.webView == null) {
            toast("Сначала откройте фильм или сериал");
            return;
        }
        for (BrowserTab t : tabs) {
            if (t.adPickerButton != null) t.adPickerButton.setText("Убрать рекламу");
        }
        adRemovalMode = true;
        adPickerPromptOpen = false;
        if (tab.adPickerButton != null) {
            tab.adPickerButton.setText(pendingPermanentAdRule ? "Неотключ.…" : "Режим…");
        }
        // 13.14: no full-screen bm0 overlay (broke Play). Localized hit-catchers over ad candidates.
        activateAdPickerRuntime(tab.webView, "mode-start");
        autoHideKnownAdPopups(tab.webView, "mode-start");
        handler.removeCallbacks(adPickerPollRunnable);
        handler.postDelayed(adPickerPollRunnable, 700L);
        if (WebViewFeature.isFeatureSupported(WebViewFeature.DOCUMENT_START_SCRIPT)) {
            Log.i("SidiAdPicker", "PICKER_INSTALL result=\"document-start+hit-catchers+no-auto-propose\"");
            toast("Режим выбора: кликни по жёлтой рамке на баннере. Авто-выбор выключен (плеер не трогаем).");
            return;
        }
        String js = "(function(){try{" +
                "if(window.__sidiAdPickerCancel)window.__sidiAdPickerCancel();" +
                "var root=document.documentElement||document.body;if(!root)return 'error:no-root';" +
                "var box=document.createElement('div');box.id='__sidi_ad_picker_box_133';box.style.cssText='position:fixed;display:none;pointer-events:none;z-index:2147483646;border:4px solid #ffcc00;background:rgba(255,204,0,.08);box-sizing:border-box';" +
                "var ov=document.createElement('div');ov.id='__sidi_ad_picker_overlay_133';ov.style.cssText='position:fixed;left:0;top:0;width:100vw;height:100vh;z-index:2147483647;background:rgba(0,0,0,.01);cursor:crosshair;pointer-events:auto';root.appendChild(box);root.appendChild(ov);" +
                "var current=null;" +
                "function playerUrl(u){u=String(u||'').toLowerCase();return /stravers\\.live|bulkikim|villybizy|alloha|kodik|voidboost|videocdn|collaps|hdvb|nextembed\\.ws|shortener2\\.link|videotoday\\.site|obrut\\.show/.test(u);}" +
                "function adUrl(u){u=String(u||'').toLowerCase();return /moviead55|buzzoola|vqserve|timing-js-menu|ussp\\.io|showjet|skcrtxr|ad[sx]?\\.|advert|banner|promo|telegram/.test(u);}" +
                "function protectedNode(e){if(!e)return true;var t=(e.tagName||'').toLowerCase();if(t==='html'||t==='body'||t==='video'||t==='audio')return true;try{if(e.matches('.kinobox,.kinobox__iframeWrapper,.kinobox_iframe_container')){var fs=e.querySelectorAll('iframe[src]');for(var wi=0;wi<fs.length;wi++){if(playerUrl(fs[wi].src||fs[wi].getAttribute('src')||''))return true;}return false;}}catch(x){}if(t==='iframe'){var src=e.src||e.getAttribute('src')||'';if(adUrl(src))return false;return playerUrl(src);}try{if(e.closest('video,audio'))return true;var fs=e.querySelectorAll('iframe[src]');for(var fi=0;fi<fs.length;fi++){if(playerUrl(fs[fi].src||fs[fi].getAttribute('src')||''))return true;}}catch(x){}return false;}" +
                "function under(x,y){var old=ov.style.pointerEvents;ov.style.pointerEvents='none';box.style.display='none';var a=[];try{a=document.elementsFromPoint?document.elementsFromPoint(x,y):[document.elementFromPoint(x,y)];}catch(z){}ov.style.pointerEvents=old||'auto';for(var i=0;i<a.length;i++){var e=a[i];if(e&&e!==ov&&e!==box)return e;}return null;}" +
                "function visualAt(x,y,raw){try{var all=(document.body||document.documentElement).querySelectorAll('*'),best=null,bestScore=-1e9,screen=Math.max(1,innerWidth*innerHeight),lim=Math.min(all.length,5000);for(var i=0;i<lim;i++){var e=all[i];if(!e||e===ov||e===box)continue;var tag=String(e.tagName||'').toLowerCase();if(!tag||/^(html|body|script|style|meta|link|video|audio|source)$/.test(tag))continue;var r=e.getBoundingClientRect();if(!r||r.width<18||r.height<18||x<r.left||x>r.right||y<r.top||y>r.bottom)continue;var c=getComputedStyle(e);if(!c||c.display==='none'||c.visibility==='hidden'||parseFloat(c.opacity||'1')<.02)continue;var area=r.width*r.height;if(area>screen*.96)continue;var meta=String((e.id||'')+' '+(e.className||'')).toLowerCase(),adish=/ad|advert|banner|promo|popup|overlay|preroll|vast|vpaid|sponsor|allplay|creative/.test(meta),pn=c.pointerEvents==='none',pos=c.position==='fixed'||c.position==='sticky'||c.position==='absolute';var ext='';try{var a=e.closest&&e.closest('a[href]');if(!a&&e.querySelector)a=e.querySelector('a[href]');ext=a&&a.href&&!playerUrl(a.href)?a.href:'';}catch(z){}var hasVideo=false;try{hasVideo=!!(e.querySelector&&e.querySelector('video,audio'));}catch(z){}if(hasVideo&&!adish&&!ext)continue;if(protectedNode(e)&&!adish&&!ext&&!pn)continue;var zi=parseInt(c.zIndex,10);if(!isFinite(zi))zi=0;var score=(adish?5200:0)+(ext?3800:0)+(pn?2600:0)+(pos?1400:0)+Math.min(1400,Math.max(0,zi)/4);var frac=area/screen;if(frac>.025&&frac<.82)score+=900-Math.abs(frac-.30)*700;if(raw&&e===raw)score-=1200;if(score>bestScore){best=e;bestScore=score;}}return best?choose(best):choose(raw);}catch(z){return choose(raw);}}" +
                "function choose(e){if(!e)return null;try{var known=e.closest('#movie_video,#tgWrapper,#TopAdMb,.adDown,.topAdPad,.adlook-pc-wrapper,.adlook-mob-wrapper,.adlk-sticky,.adlk-content,.adlk-player-host,[id^=ad-element],[class^=rb-adman-]');if(known&&!protectedNode(known))return known;}catch(x){}if(protectedNode(e))return null;var screen=innerWidth*innerHeight,startArea=0;try{var sr=e.getBoundingClientRect();startArea=Math.max(1,sr.width*sr.height);}catch(x){}var n=e,best=e,bestArea=startArea,i=0;while(n&&n!==document.body&&i<8){if(n!==e&&protectedNode(n))break;try{var c=getComputedStyle(n),r=n.getBoundingClientRect(),area=r.width*r.height;if(r.width>20&&r.height>20&&area<screen*.72){if((c.position==='fixed'||c.position==='sticky')&&area>startArea*1.15)return n;if(area>bestArea&&area<=Math.max(startArea*18,screen*.48)){best=n;bestArea=area;}}}catch(x){}n=n.parentElement;i++;}return best;}" +
                "function show(e){current=e;if(!e){box.style.display='none';return;}try{var r=e.getBoundingClientRect();box.style.left=Math.max(0,r.left)+'px';box.style.top=Math.max(0,r.top)+'px';box.style.width=Math.max(2,r.width)+'px';box.style.height=Math.max(2,r.height)+'px';box.style.display='block';}catch(x){box.style.display='none';}}" +
                "function cssEsc(v){try{return CSS.escape(v);}catch(x){return String(v).replace(/[^a-zA-Z0-9_-]/g,'\\\\$&');}}" +
                "function attr(name,val){return '['+name+'='+JSON.stringify(String(val))+']';}" +
                "function selector(e){if(e.id&&e.id.length<100)return '#'+cssEsc(e.id);if((e.tagName||'').toLowerCase()==='iframe'&&e.getAttribute('src')){var q='iframe'+attr('src',e.getAttribute('src'));try{if(document.querySelectorAll(q).length<=2)return q;}catch(x){}}var attrs=['data-testid','data-id','data-ad','aria-label','title'];for(var ai=0;ai<attrs.length;ai++){var av=e.getAttribute&&e.getAttribute(attrs[ai]);if(av&&av.length<120){var q=e.tagName.toLowerCase()+attr(attrs[ai],av);try{if(document.querySelectorAll(q).length<=4)return q;}catch(x){}}}if(e.tagName==='A'&&e.getAttribute('href')){var q='a'+attr('href',e.getAttribute('href'));try{if(document.querySelectorAll(q).length<=4)return q;}catch(x){}}var parts=[],n=e,depth=0;while(n&&n.nodeType===1&&depth<7&&n!==document.body){var part=n.tagName.toLowerCase();var cs=[];try{Array.prototype.forEach.call(n.classList,function(c){if(cs.length<3&&c.length<40&&/^[a-zA-Z_-][a-zA-Z0-9_-]*$/.test(c)&&!/[0-9a-f]{8,}/i.test(c))cs.push(c);});}catch(x){}if(cs.length)part+='.'+cs.map(cssEsc).join('.');else if(n.parentElement){var same=Array.prototype.filter.call(n.parentElement.children,function(x){return x.tagName===n.tagName;});if(same.length>1)part+=':nth-of-type('+(same.indexOf(n)+1)+')';}parts.unshift(part);try{if(document.querySelectorAll(parts.join(' > ')).length===1)break;}catch(x){}n=n.parentElement;depth++;}return parts.join(' > ');}" +
                "function hrefFor(e){try{if((e.tagName||'').toLowerCase()==='iframe')return new URL(e.getAttribute('src')||e.src||'',location.href).href;var a=e.tagName==='A'?e:e.querySelector('a[href]');return a?new URL(a.getAttribute('href')||a.href||'',location.href).href:'';}catch(x){return '';}}" +
                "function move(ev){var raw=under(ev.clientX,ev.clientY),e=visualAt(ev.clientX,ev.clientY,raw);show(e);ev.preventDefault();}" +
                "function down(ev){ev.preventDefault();ev.stopPropagation();if(ev.stopImmediatePropagation)ev.stopImmediatePropagation();}" +
                "function click(ev){ev.preventDefault();ev.stopPropagation();if(ev.stopImmediatePropagation)ev.stopImmediatePropagation();var raw=under(ev.clientX,ev.clientY),e=visualAt(ev.clientX,ev.clientY,raw);show(e);if(!e){try{SidiAdPicker.rejected('protected:'+String((under(ev.clientX,ev.clientY)||{}).tagName||''));}catch(x){}return false;}var sel=selector(e);if(!sel)return false;var token='p'+Date.now().toString(36)+Math.random().toString(36).slice(2);e.setAttribute('data-sidi-picker-token',token);var txt=String(e.innerText||e.getAttribute('title')||e.getAttribute('aria-label')||'').replace(/\\s+/g,' ').trim().slice(0,160);try{SidiAdPicker.candidate((location.hostname||'')+' selector='+sel+' tag='+(e.tagName||'')+' pe='+(getComputedStyle(e).pointerEvents||''));}catch(x){}try{SidiAdPicker.pick(location.hostname||'',sel,token,e.tagName||'',hrefFor(e),txt);}catch(x){}return false;}" +
                "ov.addEventListener('mousemove',move,true);ov.addEventListener('pointermove',move,true);ov.addEventListener('mousedown',down,true);ov.addEventListener('pointerdown',down,true);ov.addEventListener('click',click,true);ov.addEventListener('contextmenu',down,true);" +
                "window.__sidiAdPickerCancel=function(){try{ov.remove();box.remove();}catch(x){}window.__sidiAdPickerCancel=null;return true;};" +
                "return 'installed-overlay';}catch(e){return 'error:'+String(e&&e.message||e);}})();";
        try {
            tab.webView.evaluateJavascript(js, value -> {
                Log.i("SidiAdPicker", "PICKER_INSTALL result=" + value);
                if (value != null && value.contains("error:")) {
                    stopAdRemovalMode(tab, false);
                    toast("Не удалось включить выбор рекламы");
                }
            });
            toast("Режим выбора включён: наведи на рекламу и нажми OK. Переход по баннеру заблокирован.");
        } catch (Throwable error) {
            stopAdRemovalMode(tab, false);
            toast("Не удалось включить выбор рекламы");
        }
    }


    private void stopAdRemovalMode(BrowserTab tab, boolean notify) {
        adRemovalMode = false;
        adPickerPromptOpen = false;
        pendingPermanentAdRule = false;
        handler.removeCallbacks(adPickerPollRunnable);
        for (BrowserTab t : tabs) {
            if (t.adPickerButton != null) t.adPickerButton.setText("Убрать рекламу");
        }
        if (tab != null && tab.webView != null) {
            injectPlayerSafeLayout(tab.webView);
            restorePlayerViewport(tab.webView);
        }
        WebView web = tab == null ? null : tab.webView;
        if (web != null) {
            try {
                web.evaluateJavascript("(function(){try{" +
                        "if(window.__sidiAdPickerCancel)window.__sidiAdPickerCancel();" +
                        "if(window.__sidiPickerHitStop)window.__sidiPickerHitStop();" +
                        "return true;}catch(e){return false;}})();", null);
            } catch (Throwable ignored) {}
        }
        if (notify) toast("Режим удаления рекламы выключен");
    }

    /**
     * Scan ad candidates, draw yellow frame, and place localized hit-catchers over them
     * (so cross-origin iframe banners receive clicks in the parent frame). Never covers Stravers.
     */
    private void activateAdPickerRuntime(WebView web, String reason) {
        if (web == null) return;
        final String why = reason == null ? "" : reason;
        String js = "(function(){try{" +
                "var reason=" + JSONObject.quote(why) + ";" +
                "try{SidiAdPicker.candidate('runtime-activate:'+reason+' host='+(location.hostname||''));}catch(x){}" +
                "function playerUrl(u){u=String(u||'').toLowerCase();return /stravers\\.live|bulkikim|villybizy|alloha|kodik|voidboost|videocdn|collaps|hdvb|nextembed\\.ws|shortener2\\.link|videotoday\\.site|obrut\\.show/.test(u);}" +
                "function adHost(u){u=String(u||'').toLowerCase();return /traffaret|adriver|moviead55|buzzoola|video-mech|betweendigital|vqserve|ussp\\.io|showjet|skcrtxr|go\\/bn|prestreamnos|adlook|bidster/.test(u);}" +
                "function isPlayerFrame(e){try{return e&&String(e.tagName||'').toLowerCase()==='iframe'&&playerUrl(e.src||e.getAttribute('src')||'');}catch(x){return false;}}" +
                "function hasPlayer(e){if(!e||!e.querySelector)return false;try{var fs=e.querySelectorAll('iframe[src]');for(var i=0;i<fs.length;i++){if(playerUrl(fs[i].src||''))return true;}}catch(x){}return false;}" +
                "function isPickerChrome(e){try{if(!e)return true;var id=String(e.id||'');if(id.indexOf('__sidi_')===0)return true;if(e.getAttribute&&e.getAttribute('data-sidi-hit'))return true;var cls=String(e.className||'').toLowerCase();if(/kinobox|kbt_|allplay/.test(cls)||/kinobox|kbt_|allplay/.test(id))return true;if(e.closest&&e.closest('.kinobox,.kinobox__iframeWrapper,.kinobox_iframe_container,.kinobox_loader,[id^=__sidi_]'))return true;}catch(x){}return false;}" +
                /* 13.17: clear ad iframe is never protected even if visually near player; hasPlayer only for true player descendants */
                "function protectedNode(e){if(!e)return true;if(isPickerChrome(e))return true;var t=(e.tagName||'').toLowerCase();if(t==='iframe'){var src=e.src||e.getAttribute('src')||'';if(adHost(src))return false;if(playerUrl(src))return true;}if(hasPlayer(e)&&t!=='iframe')return true;if(t==='html'||t==='body'||t==='video'||t==='audio')return true;try{if(e.closest('video,audio'))return true;}catch(x){}return false;}" +
                "function overlayRoot(e){var n=e,best=e,screen=Math.max(1,innerWidth*innerHeight),i=0;while(n&&n!==document.body&&i<8){if(n!==e&&protectedNode(n))break;try{var c=getComputedStyle(n),r=n.getBoundingClientRect(),a=r.width*r.height,cls=String((n.id||'')+' '+(n.className||'')).toLowerCase();var adish=/ad|advert|banner|promo|popup|overlay|preroll|vast|vpaid|bn_|bn-/.test(cls);var close=!!(n.querySelector&&n.querySelector('[class*=close],[class*=cross],[aria-label*=close],[aria-label*=закры]'));if(r.width>24&&r.height>24&&a<screen*.95&&(adish||close||(c.position==='fixed'||c.position==='sticky'||c.position==='absolute')))best=n;}catch(x){}n=n.parentElement;i++;}return best;}" +
                "function esc(v){try{return CSS.escape(v);}catch(x){return String(v).replace(/[^a-zA-Z0-9_-]/g,'\\\\$&');}}" +
                "function attr(n,v){return '['+n+'=\\\"'+String(v).replace(/\\\\/g,'\\\\\\\\').replace(/\\\"/g,'\\\\\\\"')+'\\\"]';}" +
                "function selector(e){try{if(!e)return '';if(e.id&&e.id.length<100)return '#'+esc(e.id);if((e.tagName||'').toLowerCase()==='iframe'&&e.getAttribute('src')){var q='iframe'+attr('src',e.getAttribute('src'));if(document.querySelectorAll(q).length<=3)return q;}var cls=[];try{Array.prototype.forEach.call(e.classList,function(c){if(cls.length<2&&/ad|banner|popup|overlay|vpaid|vast|promo/i.test(c))cls.push(c);});}catch(z){}if(cls.length)return e.tagName.toLowerCase()+'.'+cls.map(esc).join('.');var id=e.id||'';var m=id.match(/^([A-Za-z]{4,8})[0-9]{12,}$/);if(m)return '[id^=\\\"'+esc(m[1])+'\\\"]';}catch(x){}return e?(e.tagName||'').toLowerCase():'';}" +
                "function hrefFor(e){try{if((e.tagName||'').toLowerCase()==='iframe')return new URL(e.getAttribute('src')||e.src||'',location.href).href;var a=e.querySelector&&e.querySelector('a[href]');return a?a.href:'';}catch(x){return '';}}" +
                "function visible(e){try{var c=getComputedStyle(e),r=e.getBoundingClientRect();if(!r||r.width<20||r.height<20)return false;if(c.display==='none'||c.visibility==='hidden'||parseFloat(c.opacity||'1')<.05)return false;return true;}catch(x){return false;}}" +
                "var screen=Math.max(1,innerWidth*innerHeight),best=null,bestScore=-1,cands=[];" +
                "function consider(e,bonus){if(!e||protectedNode(e)||isPickerChrome(e)||e.getAttribute('data-sidi-manual-hidden'))return;try{if(!visible(e))return;var r=e.getBoundingClientRect(),c=getComputedStyle(e);var area=r.width*r.height;if(area>screen*.97)return;var src=(e.tagName||'').toLowerCase()==='iframe'?(e.src||e.getAttribute('src')||''):'';var meta=String((e.id||'')+' '+(e.className||'')+' '+src).toLowerCase();if(/kinobox|kbt_|allplay|__sidi_/.test(meta))return;var adish=/ad|advert|banner|promo|popup|overlay|preroll|vast|vpaid|traffaret|adriver|moviead55|buzzoola|bn_|bn-/.test(meta)||adHost(src);var randomId=/^[A-Za-z]{5}[0-9]{10,22}$/.test(String(e.id||''));var pos=c.position==='fixed'||c.position==='sticky'||c.position==='absolute';var zi=parseInt(c.zIndex,10)||0;var corner=(r.left<120&&r.bottom>innerHeight*0.45)||(r.right>innerWidth-120&&r.bottom>innerHeight*0.45);if(!adish&&!adHost(src)&&!randomId)return;var score=(bonus||0)+(adish||randomId?5000:0)+(adHost(src)?4500:0)+(pos?2000:0)+(corner?2000:0)+Math.min(2000,zi)+(area/screen>0.08?1500:(area/screen>0.012?1100:0));var root=e;if(!randomId){root=overlayRoot(e);if(root&&(protectedNode(root)||isPickerChrome(root)||hasPlayer(root)))root=e;}if(protectedNode(root)||isPickerChrome(root)||hasPlayer(root)||isPlayerFrame(root))return;cands.push({e:root||e,score:score,sel:selector(root||e),clearAd:!!(adHost(src)||randomId||/#movie_video|#tgWrapper|topAdPad|rmp-/.test(meta))});if(score>bestScore){best=root||e;bestScore=score;}}catch(x){}}" +
                "try{document.querySelectorAll('iframe[src]').forEach(function(f){if(isPlayerFrame(f)||!adHost(f.src||f.getAttribute('src')||''))return;consider(f,5000);});}catch(x){}" +
                "try{document.querySelectorAll('#movie_video,#tgWrapper,#TopAdMb,.topAdPad,.rmp-vpaid-container,.rmp-ad-container,.rmp-ad-overlay').forEach(function(e){consider(e,3500);});}catch(x){}" +
                "try{document.querySelectorAll('[id]').forEach(function(e){if(/^[A-Za-z]{5}[0-9]{10,22}$/.test(e.id||''))consider(e,4800);});}catch(x){}" +
                "try{var all=document.querySelectorAll('div,section,aside');for(var i=0;i<all.length&&i<3000;i++){var e=all[i],c=getComputedStyle(e);if(c.position!=='fixed'&&c.position!=='sticky'&&c.position!=='absolute')continue;consider(e,700);}}catch(x){}" +
                "cands.sort(function(a,b){return b.score-a.score;});" +
                "var uniq=[],seen={};cands.forEach(function(c){if(!c.e||seen[c.sel])return;seen[c.sel]=1;uniq.push(c);});cands=uniq;" +
                "if(reason!=='poll'){for(var i=0;i<Math.min(8,cands.length);i++){try{SidiAdPicker.candidate('scan#'+i+' score='+Math.round(cands[i].score)+' sel='+cands[i].sel+' host='+(location.hostname||''));}catch(x){}}}" +
                /* yellow box — highlight only, never selectable as a rule target */
                "var box=document.getElementById('__sidi_picker_hl_1314');" +
                "if(!box){box=document.createElement('div');box.id='__sidi_picker_hl_1314';box.style.cssText='position:fixed;display:none;pointer-events:none;z-index:2147483646;border:4px solid #ffcc00;background:rgba(255,204,0,.12);box-sizing:border-box';(document.documentElement||document.body).appendChild(box);}" +
                "function showHl(e){if(!e||isPickerChrome(e)){box.style.display='none';return;}try{var r=e.getBoundingClientRect();box.style.left=Math.max(0,r.left)+'px';box.style.top=Math.max(0,r.top)+'px';box.style.width=Math.max(2,r.width)+'px';box.style.height=Math.max(2,r.height)+'px';box.style.display='block';}catch(x){box.style.display='none';}}" +
                "if(best&&!isPickerChrome(best)&&!hasPlayer(best))showHl(best);else box.style.display='none';" +
                /* localized hit-catchers ONLY over clear ad iframes / random-id overlays — never player */
                "var layer=document.getElementById('__sidi_picker_hits_1314');" +
                "if(!layer){layer=document.createElement('div');layer.id='__sidi_picker_hits_1314';layer.style.cssText='position:fixed;left:0;top:0;width:0;height:0;z-index:2147483645;pointer-events:none';(document.documentElement||document.body).appendChild(layer);}" +
                "while(layer.firstChild)layer.removeChild(layer.firstChild);" +
                "function propose(e,sel,src){if(!e||!sel||isPickerChrome(e)||hasPlayer(e)||protectedNode(e)){try{SidiAdPicker.candidate('propose-skip unsafe sel='+sel);}catch(z){}return;}var token='h'+Date.now().toString(36)+Math.random().toString(36).slice(2);try{e.setAttribute('data-sidi-picker-token',token);}catch(z){}var txt=String(e.innerText||e.getAttribute('title')||e.getAttribute('aria-label')||'').replace(/\\s+/g,' ').trim().slice(0,160);try{SidiAdPicker.candidate(src+' sel='+sel+' tag='+(e.tagName||''));}catch(z){}try{SidiAdPicker.pick(location.hostname||'',sel,token,e.tagName||'',hrefFor(e),txt);}catch(z){}" +
                "var tries=0,t=setInterval(function(){tries++;var d=0;try{d=SidiAdPicker.decision(token);}catch(z){}if(d===1){clearInterval(t);try{e.style.setProperty('display','none','important');e.style.setProperty('visibility','hidden','important');e.style.setProperty('pointer-events','none','important');e.setAttribute('data-sidi-manual-hidden','1');}catch(z){}try{var st=document.getElementById('__sidi_manual_css_1310');if(!st){st=document.createElement('style');st.id='__sidi_manual_css_1310';(document.head||document.documentElement).appendChild(st);}st.sheet.insertRule(sel+'{display:none!important;visibility:hidden!important;pointer-events:none!important}',st.sheet.cssRules.length);}catch(z){}showHl(null);try{SidiAdPicker.candidate('hit-hide-ok sel='+sel);}catch(z){}}else if(d===-1||tries>300){clearInterval(t);}},100);}" +
                "cands.sort(function(a,b){return (b.score||0)-(a.score||0);});var placed=0;for(var hi=0;hi<cands.length&&placed<1;hi++){var c=cands[hi];if(!c.e||!c.clearAd||c.score<4000||protectedNode(c.e)||isPickerChrome(c.e)||isPlayerFrame(c.e)||hasPlayer(c.e))continue;var isRid=/^[A-Za-z]{5}[0-9]{10,22}$/.test(String(c.e.id||''));var isAdIframe=(String(c.e.tagName||'').toLowerCase()==='iframe');if(!isRid&&!isAdIframe)continue;try{var r=c.e.getBoundingClientRect();if(r.width<24||r.height<24||r.width*r.height>screen*0.85)continue;var hit=document.createElement('div');hit.setAttribute('data-sidi-hit','1');hit.style.cssText='position:fixed;left:'+r.left+'px;top:'+r.top+'px;width:'+r.width+'px;height:'+r.height+'px;z-index:2147483645;pointer-events:auto;cursor:crosshair;background:rgba(255,204,0,0.08);outline:2px solid #fc0;';hit.title='Клик = убрать рекламу';(function(target,sel,score){hit.addEventListener('click',function(ev){ev.preventDefault();ev.stopPropagation();if(ev.stopImmediatePropagation)ev.stopImmediatePropagation();showHl(target);propose(target,sel,'hit-click score='+Math.round(score));},true);hit.addEventListener('pointerdown',function(ev){ev.preventDefault();ev.stopPropagation();},true);})(c.e,c.sel,c.score);layer.appendChild(hit);placed++;}catch(z){}}" +
                "window.__sidiPickerHitStop=function(){try{if(layer&&layer.parentNode)layer.parentNode.removeChild(layer);}catch(z){}try{if(box)box.style.display='none';}catch(z){}window.__sidiLastProposedSel=null;return true;};" +
                /* 13.15/13.16: NEVER auto-propose dialog (player false positives). Auto-HIDE only clear random-id / ad-iframe. */
                "var autoHid=0;cands.forEach(function(c){if(!c.clearAd||!c.e||protectedNode(c.e)||isPickerChrome(c.e)||hasPlayer(c.e)||isPlayerFrame(c.e))return;try{var rid=String(c.e.id||'');c.e.setAttribute('data-sidi-known-ad','picker-clear');c.e.style.cssText='display:none!important;visibility:hidden!important;pointer-events:none!important;opacity:0!important;width:0!important;height:0!important;';if(/^[A-Za-z]{5}[0-9]{10,22}$/.test(rid)||c.clearAd){try{if(c.e.parentNode)c.e.parentNode.removeChild(c.e);}catch(z){}}autoHid++;try{SidiAdPicker.candidate('auto-hide-clear sel='+c.sel);}catch(z){}}catch(z){}});" +
                "if(autoHid)showHl(null);" +
                "try{SidiAdPicker.candidate('no-auto-propose reason='+reason+' cands='+cands.length+' hits='+placed+' autoHid='+autoHid+' best='+Math.round(bestScore));}catch(x){}" +
                "if(!cands.length){try{SidiAdPicker.candidate('scan-empty host='+(location.hostname||''));}catch(x){}}" +
                "return 'scanned:'+cands.length+':hits='+placed+':autoHid='+autoHid+':best='+Math.round(bestScore)+':no-auto';" +
                "}catch(e){try{SidiAdPicker.rejected('runtime-error:'+String(e&&e.message||e));}catch(x){}return 'error';}})();";
        try {
            web.evaluateJavascript(js, value -> Log.i("SidiAdPicker", "PICKER_RUNTIME reason=" + why + " result=" + value));
        } catch (Throwable error) {
            Log.w("SidiAdPicker", "PICKER_RUNTIME_FAILED reason=" + why, error);
        }
    }

    private void pickAdAtNormalizedPoint(WebView web, float nx, float ny) {
        if (web == null) return;
        String js = "(function(){try{" +
                "var x=Math.round((" + nx + ")*innerWidth),y=Math.round((" + ny + ")*innerHeight);" +
                "try{SidiAdPicker.candidate('fullscreen-point x='+x+' y='+y+' host='+(location.hostname||''));}catch(z){}" +
                "function playerUrl(u){u=String(u||'').toLowerCase();return /stravers\\.live|bulkikim|villybizy|alloha|kodik|voidboost|videocdn|collaps|hdvb|nextembed\\.ws|shortener2\\.link|videotoday\\.site|obrut\\.show/.test(u);}" +
                "function adHost(u){u=String(u||'').toLowerCase();return /traffaret|adriver|moviead55|buzzoola|video-mech|betweendigital|vqserve|go\\/bn/.test(u);}" +
                "function known(e){try{return e&&e.closest?e.closest('#movie_video,#tgWrapper,.topAdPad,.rmp-vpaid-container,.rmp-ad-container,iframe[src*=traffaret],iframe[src*=adriver],iframe[src*=moviead55],[class*=popup],[class*=banner]'):null;}catch(x){return null;}}" +
                "function protectedNode(e){if(!e)return true;if(known(e))return false;var t=(e.tagName||'').toLowerCase();if(t==='html'||t==='body'||t==='video'||t==='audio')return true;if(t==='iframe'){var s=e.src||'';return adHost(s)?false:playerUrl(s);}try{if(e.closest('video,audio'))return true;}catch(x){}return false;}" +
                "var raw=document.elementFromPoint(x,y);" +
                "var e=known(raw)||raw;" +
                "while(e&&e!==document.body&&protectedNode(e))e=e.parentElement;" +
                "if(!e||protectedNode(e)){try{SidiAdPicker.rejected('fullscreen-no-ad:'+String((raw&&raw.tagName)||''));}catch(z){}return 'none';}" +
                "function esc(v){try{return CSS.escape(v);}catch(x){return String(v);}}" +
                "var sel=e.id?'#'+esc(e.id):((e.tagName||'').toLowerCase()==='iframe'&&e.getAttribute('src')?('iframe[src=\\\"'+String(e.getAttribute('src')).replace(/\\\"/g,'\\\\\\\"')+'\\\"]'):(e.tagName||'').toLowerCase());" +
                "var token='g'+Date.now().toString(36)+Math.random().toString(36).slice(2);e.setAttribute('data-sidi-picker-token',token);" +
                "var href='';try{href=(e.tagName||'').toLowerCase()==='iframe'?(e.src||''):'';}catch(z){}" +
                "try{SidiAdPicker.candidate('fullscreen-hit sel='+sel+' tag='+(e.tagName||''));}catch(z){}" +
                "try{SidiAdPicker.pick(location.hostname||'',sel,token,e.tagName||'',href,'');}catch(z){}" +
                "return sel;}catch(e){try{SidiAdPicker.rejected('fullscreen-error');}catch(z){}return 'error';}})();";
        try {
            web.evaluateJavascript(js, value -> Log.i("SidiAdPicker", "PICKER_FULLSCREEN_POINT result=" + value));
        } catch (Throwable ignored) {}
    }

    private void hideResumeAdContainers(WebView web) {
        if (web == null || adBlocker == null || !adBlocker.isPostPlaybackAdSuppress()) return;
        String js = "(function(){try{var n=0;['.rmp-vpaid-container','.rmp-ad-container','.rmp-ad-overlay','.rmp-vast-container','[class*=vpaid]','[class*=preroll]'].forEach(function(q){document.querySelectorAll(q).forEach(function(e){try{e.style.setProperty('display','none','important');e.style.setProperty('visibility','hidden','important');e.style.setProperty('pointer-events','none','important');n++;}catch(x){}});});return n;}catch(e){return -1;}})();";
        try {
            web.evaluateJavascript(js, value -> Log.i("SidiAdBlock", "AD_RESUME_DOM_HIDE hidden=" + value));
        } catch (Throwable ignored) {}
        autoHideKnownAdPopups(web, "resume-pause");
    }

    /** Auto-hide known popup/banner iframes without requiring «Убрать рекламу». Never touches Stravers/obrut player. */
    private void autoHideKnownAdPopups(WebView web, String reason) {
        if (web == null) return;
        ensureAlwaysOnAdPoll();
        String js = "(function(){try{" +
                "var hidden=0;function hideBox(e){if(!e||e.getAttribute('data-sidi-known-ad'))return;try{if(e.classList&&e.classList.contains('allplay__video'))return;if(e.querySelector&&e.querySelector('video.allplay__video'))return;e.setAttribute('data-sidi-known-ad','1');e.style.setProperty('display','none','important');e.style.setProperty('visibility','hidden','important');e.style.setProperty('pointer-events','none','important');hidden++;}catch(x){}}" +
                "['iframe[src*=\"aj2635\"]','iframe[src*=\"moviead55\"]','iframe[src*=\"buzzoola\"]','iframe[src*=\"atddmn\"]','iframe[src*=\"alloviewroll\"]','.rmp-ad-container','.rmp-ad-overlay','.rmp-vast-container','.rmp-vpaid-container','#movie_video','div.topAdPad','#tgWrapper'].forEach(function(q){try{document.querySelectorAll(q).forEach(hideBox);}catch(x){}});" +
                "return hidden;}catch(e){return -1;}})();";
        // The full-document sweep used to follow this return and was parsed on every poll.
        // Keep its markers in source; do not evaluate them.
        if (retiredDomSweepMarkers == null) retiredDomSweepMarkers = "function playerUrl(u){u=String(u||'').toLowerCase();return /stravers\\.live|bulkikim|villybizy|alloha|kodik|voidboost|videocdn|collaps|hdvb|nextembed\\.ws|shortener2\\.link|videotoday\\.site|obrut\\.show/.test(u);}" +
                "function adUrl(u){u=String(u||'').toLowerCase();return /moviead55|buzzoola|video-mech|vqserve|traffaret|adriver|betweendigital|prestreamnos|ussp\\.io|showjet|skcrtxr|adlook|bidster|moe\\.video|alloviewroll|kinoad\\.click|ufouxbwn|wily-adv|cinemalook|aj2635/.test(u);}" +
                "function isPlayerIframe(e){try{if(!e||String(e.tagName||'').toLowerCase()!=='iframe')return false;return playerUrl(e.src||e.getAttribute('src')||'');}catch(x){return false;}}" +
                "function isKinoboxShell(e){try{if(!e||!e.matches)return false;return e.matches('.kinobox,.kinobox__iframeWrapper,.kinobox_iframe_container,.kinobox_loader,[class*=\\\"kinobox\\\"],[class*=\\\"kbt_\\\"],[class*=\\\"allplay\\\"]');}catch(x){return false;}}" +
                "function protectedPlayer(e){try{if(!e)return true;if(isPlayerIframe(e))return true;if(isKinoboxShell(e))return true;var tx=String(e.textContent||'');if(/Продолжить просмотр|Вы остановились/.test(tx)&&tx.length<400)return true;var t=String(e.tagName||'').toLowerCase();if(t==='video'||t==='audio'){var p=e.parentElement;if(p&&(isKinoboxShell(p)||(p.closest&&p.closest('.kinobox,.kinobox_iframe_container'))))return true;}}catch(x){}return false;}" +
                "function hide(e,why){if(!e||protectedPlayer(e))return 0;try{if(e.querySelector&&e.querySelector('iframe[src*=stravers],iframe[src*=obrut],iframe[src*=alloha],iframe[src*=kodik],iframe[src*=voidboost]')&&!adLike(e))return 0;var rid=String(e.id||'');var forceRid=/^[A-Za-z]{5}[0-9]{10,22}$/.test(rid)||/^(nTgQB|odPgP|mTTEi|nGRXI|dcXeb|Acquk|UDkzH|KfvQY)/.test(rid);e.setAttribute('data-sidi-known-ad',why||'1');try{e.style.setProperty('display','none','important');e.style.setProperty('visibility','hidden','important');e.style.setProperty('pointer-events','none','important');e.style.setProperty('opacity','0','important');e.style.setProperty('width','0','important');e.style.setProperty('height','0','important');e.style.setProperty('overflow','hidden','important');e.style.setProperty('left','-99999px','important');e.style.setProperty('position','fixed','important');}catch(z){}try{e.setAttribute('hidden','true');}catch(z){}if(forceRid||why==='auto-random-id'||why==='auto-prefix'||why==='auto-close-popup'||why==='auto-close-root'||why==='auto-ona-overlay'||String(why||'').indexOf('moviead')>=0||String(why||'').indexOf('picker-clear')>=0){try{if(e.parentNode)e.parentNode.removeChild(e);}catch(z){}}return 1;}catch(x){return 0;}}" +
                "function hasClose(e){try{if(!e||!e.querySelector)return false;if(e.querySelector('[class*=close],[class*=cross],[class*=dismiss],[class*=Close],[aria-label*=close],[aria-label*=закры],[aria-label*=Close],[title*=close],[title*=закры],[title*=Close]'))return true;var nodes=e.querySelectorAll('div,span,button,a,i,svg');var lim=Math.min(nodes.length,80);for(var i=0;i<lim;i++){var n=nodes[i],t=String(n.textContent||'').replace(/\\s+/g,'');if(!t||t.length>3)continue;if(!/^(×|✕|✖|x|X|Х|х|╳)$/.test(t))continue;var r=n.getBoundingClientRect();if(r.width>=14&&r.width<=120&&r.height>=14&&r.height<=120)return true;} }catch(x){}return false;}" +
                "function adLike(e){try{var meta=String((e.id||'')+' '+(e.className||'')).toLowerCase();if(/ad|advert|banner|promo|popup|overlay|preroll|vast|vpaid|traffaret|adriver|bn_|bn-|moviead|buzzoola/.test(meta))return true;if(/^[A-Za-z]{5}[0-9]{10,22}$/.test(String(e.id||'')))return true;if(hasClose(e))return true;var hit=false;try{e.querySelectorAll('iframe[src]').forEach(function(f){var s=f.src||f.getAttribute('src')||'';if(adUrl(s)&&!playerUrl(s))hit=true;});}catch(z){}return hit;}catch(x){return false;}}" +
                "function isBannerRandomId(e){try{var v=e.id||'';if(!/^[A-Za-z]{5}[0-9]{10,22}$/.test(v)&&!/^(nTgQB|odPgP|mTTEi|nGRXI|dcXeb)/.test(v))return false;if(protectedPlayer(e)||isPlayerIframe(e)||isKinoboxShell(e))return false;return true;}catch(x){return false;}}" +
                "function isClosePopup(e){try{if(!e||protectedPlayer(e)||e.getAttribute('data-sidi-known-ad'))return false;var c=getComputedStyle(e);var pos=c.position==='fixed'||c.position==='sticky'||c.position==='absolute';var z=parseInt(c.zIndex||'0',10)||0;if(!(pos||z>=100))return false;var r=e.getBoundingClientRect(),screen=Math.max(1,innerWidth*innerHeight),a=r.width*r.height;if(r.width<48||r.height<40||a<48*40||a>screen*0.97)return false;if(!hasClose(e)&&!adLike(e))return false;if(e.querySelector&&e.querySelector('iframe[src*=\\\"stravers\\\"],iframe[src*=\\\"obrut\\\"]')&&!adLike(e))return false;return true;}catch(x){return false;}}" +
                "function sweep(){var n=0,screen=Math.max(1,innerWidth*innerHeight);" +
                /* Ad iframes: hide even when nested under kinobox — moviead55 is never the main player. */
                "try{document.querySelectorAll('iframe[src]').forEach(function(f){var s=f.src||f.getAttribute('src')||'';if(playerUrl(s)||!adUrl(s)||isPlayerIframe(f))return;n+=hide(f,'auto-iframe');var p=f.parentElement,i=0;while(p&&p!==document.body&&i<5){try{if(protectedPlayer(p)&&!adLike(p))break;var c=getComputedStyle(p),r=p.getBoundingClientRect();var pos=c.position==='fixed'||c.position==='sticky'||c.position==='absolute';var a=r.width*r.height;if((pos||adLike(p)||hasClose(p))&&a<screen*0.97&&a>40*30){n+=hide(p,'auto-iframe-wrap');break;}}catch(z){}p=p.parentElement;i++;}});}catch(x){}" +
                "try{['#movie_video','div.topAdPad','#tgWrapper','.rmp-vpaid-container','.rmp-ad-container','.rmp-ad-overlay','.rmp-vast-container','[id^=ad-element]','.adlook-pc-wrapper','.adlook-mob-wrapper','.adlk-sticky'].forEach(function(q){document.querySelectorAll(q).forEach(function(e){n+=hide(e,q);});});}catch(x){}" +
                "try{document.querySelectorAll('[id]').forEach(function(e){if(isBannerRandomId(e))n+=hide(e,'auto-random-id');});}catch(x){}" +
                "try{document.querySelectorAll('[id^=nTgQB],[id^=odPgP],[id^=mTTEi],[id^=nGRXI],[id^=dcXeb]').forEach(function(e){if(!protectedPlayer(e))n+=hide(e,'auto-prefix');});}catch(x){}" +
                "try{document.querySelectorAll('div,section,aside').forEach(function(e){try{if(e.getAttribute('data-sidi-known-ad')||protectedPlayer(e))return;var tx=String(e.innerText||e.textContent||'');if(!tx||tx.length>80)return;if(!/(она|Реклама|реклама)/.test(tx))return;if(!hasClose(e)&&tx.indexOf('\u00d7')<0&&tx.indexOf('\u2715')<0)return;var c=getComputedStyle(e),pos=c.position==='fixed'||c.position==='sticky'||c.position==='absolute';var z=parseInt(c.zIndex||'0',10)||0;if(pos||z>=50||adLike(e))n+=hide(e,'auto-ona-overlay');}catch(z){}});}catch(x){}" +
                "try{document.querySelectorAll('div,section,aside,span,button,a').forEach(function(e){if(isClosePopup(e))n+=hide(e,'auto-close-popup');});}catch(x){}" +"try{var marks=[];document.querySelectorAll('div,span,button,a,i').forEach(function(n){var t=String(n.textContent||'').replace(/\\s+/g,'');if(!/^(×|✕|✖|x|X|Х|х|╳)$/.test(t))return;var r=n.getBoundingClientRect();if(r.width<12||r.width>140||r.height<12||r.height>140)return;marks.push(n);});marks.forEach(function(mark){var p=mark,best=null,i=0,screen=Math.max(1,innerWidth*innerHeight);while(p&&p!==document.body&&i<8){try{if(protectedPlayer(p))break;var txt=String(p.textContent||'');if(/Продолжить просмотр|Вы остановились|продолжить просмотр/i.test(txt))break;var c=getComputedStyle(p),r=p.getBoundingClientRect(),a=r.width*r.height;var pos=c.position==='fixed'||c.position==='sticky'||c.position==='absolute';var z=parseInt(c.zIndex||'0',10)||0;if((pos||z>=50)&&a>20*20&&a<screen*0.98)best=p;if(adLike(p)||hasClose(p))best=p;}catch(z){}p=p.parentElement;i++;}if(best)n+=hide(best,'auto-close-root');else n+=hide(mark,'auto-close-mark');});}catch(x){}" +
                "try{var nodes=document.querySelectorAll('div,section,aside');for(var i=0;i<nodes.length&&i<2600;i++){var e=nodes[i];if(e.getAttribute('data-sidi-known-ad')||protectedPlayer(e))continue;var c=getComputedStyle(e);if(c.position!=='fixed'&&c.position!=='sticky'&&c.position!=='absolute')continue;var r=e.getBoundingClientRect(),a=r.width*r.height;if(r.width<50||r.height<36||a<50*36||a>screen*0.97)continue;var meta=String((e.id||'')+' '+(e.className||'')).toLowerCase();var adish=/ad|advert|banner|promo|popup|overlay|preroll|vast|vpaid|traffaret|adriver|bn_|bn-|moviead/.test(meta);var close=hasClose(e);var corner=(r.left<120&&r.bottom>innerHeight*0.45)||(r.right>innerWidth-120&&r.bottom>innerHeight*0.45);var center=r.left>innerWidth*0.15&&r.right<innerWidth*0.95&&r.top>40;var hasMedia=!!e.querySelector('iframe,img,a[target=_blank],video');if((adish||(close&&(a>screen*0.012||corner||center))||(corner&&hasMedia&&a>screen*0.01))&&!e.querySelector('iframe[src*=stravers],iframe[src*=obrut],iframe[src*=alloha],iframe[src*=kodik],iframe[src*=voidboost]'))n+=hide(e,adish?'auto-overlay':(close?'auto-close':'auto-corner'));}}catch(x){}return n;}" +
                "var n=sweep();" +
                "if(!window.__sidiAutoAdObs1321){window.__sidiAutoAdObs1321=true;var pending=false;" +
                "new MutationObserver(function(){if(pending)return;pending=true;setTimeout(function(){pending=false;try{sweep();}catch(z){}},120);})" +
                ".observe(document.documentElement||document,{childList:true,subtree:true,attributes:true,attributeFilter:['style','class','id']});" +
                "try{if(!window.__sidiAutoAdTick1321){window.__sidiAutoAdTick1321=setInterval(function(){try{sweep();}catch(z){}},550);}}catch(z){}}" +
                "return n;}catch(e){return -1;}})();";
        if (retiredDomSweepMarkers == null) return;
        try {
            final String why = reason == null ? "" : reason;
            web.evaluateJavascript(js, value -> Log.i("SidiAdBlock", "AUTO_AD_HIDDEN reason=" + why + " count=" + value));
        } catch (Throwable ignored) {}
    }

    private void ensureAlwaysOnAdPoll() {
        if (alwaysOnAdPollArmed) return;
        alwaysOnAdPollArmed = true;
        handler.post(alwaysOnAdPollRunnable);
    }

    private void restorePlayerViewport(WebView web) {
        if (web == null) return;
        String js = "(function(){try{var wrap=document.querySelector('.kinobox__iframeWrapper,.kinobox_iframe_container');" +
                "var frame=null;document.querySelectorAll('iframe[src]').forEach(function(f){var s=(f.src||'').toLowerCase();if(/stravers\\.live|alloha|kodik|voidboost|videocdn|collaps|hdvb|obrut\\.show|nextembed\\.ws|shortener2\\.link|videotoday\\.site/.test(s))frame=f;});" +
                "if(!wrap&&frame)wrap=frame.parentElement;if(!wrap)return 'no-wrap';" +
                "try{wrap.scrollIntoView({block:'center',inline:'nearest'});}catch(x){}" +
                "var r=wrap.getBoundingClientRect();window.scrollTo({top:Math.max(0,(window.scrollY||0)+r.top-16),behavior:'auto'});" +
                "return JSON.stringify({top:Math.round(r.top),bottom:Math.round(r.bottom),scrollY:Math.round(window.scrollY||0)});}" +
                "catch(e){return 'error:'+String(e&&e.message||e);}})();";
        try {
            web.evaluateJavascript(js, value -> Log.i("SidiPlayerLayout", "PLAYER_VIEWPORT_RESTORE " + value));
        } catch (Throwable ignored) {}
    }

    private boolean isSafeManualSelection(String selector, String tag, String href) {
        if (selector == null) return false;
        String s = selector.trim().toLowerCase(Locale.US);
        String t = tag == null ? "" : tag.trim().toLowerCase(Locale.US);
        String u = href == null ? "" : href.trim().toLowerCase(Locale.US);
        if (s.isEmpty() || s.length() > 500) return false;
        if (s.equals("html") || s.equals("body") || s.equals("video") || s.equals("audio")
                || s.equals("div") || s.equals("span") || s.equals("a") || s.equals("iframe")
                || s.startsWith("video>") || s.startsWith("video ")) return false;
        // Never block player chrome / our picker UI (13.14 wrongly auto-proposed these).
        if (s.contains("kinobox") || s.contains("kbt_") || s.contains("allplay")
                || s.contains("__sidi_") || s.contains("stravers") || s.contains("voidboost")
                || s.contains("kodik")) return false;
        if (AdRemovalStore.isDangerousSelector(selector, tag, href, "")) return false;
        if ("iframe".equals(t)) {
            if (s.equals("iframe")) return false;
            if (u.contains("stravers.live") || u.contains("bulkikim") || u.contains("villybizy")
                    || u.contains("alloha") || u.contains("kodik") || u.contains("voidboost")
                    || u.contains("videocdn") || u.contains("collaps") || u.contains("hdvb")) return false;
            // Clear ad iframe selectors (moviead55/…) allowed; never obrut (Turbo player).
            if (s.contains("obrut") || s.contains("nextembed") || s.contains("shortener2")) return false;
            if (s.contains("iframe[src*=") && isClearAdIframeSelector(s)) return true;
        }
        return true;
    }

    /** True for iframe[src*="…"] needles that are known ad hosts, never Stravers/kinobox/Turbo. */
    private static boolean isClearAdIframeSelector(String selectorLower) {
        if (selectorLower == null) return false;
        if (selectorLower.contains("obrut") || selectorLower.contains("stravers")
                || selectorLower.contains("nextembed") || selectorLower.contains("shortener2")
                || selectorLower.contains("videotoday")) return false;
        return selectorLower.contains("moviead55")
                || selectorLower.contains("buzzoola") || selectorLower.contains("traffaret")
                || selectorLower.contains("adriver") || selectorLower.contains("video-mech")
                || selectorLower.contains("betweendigital") || selectorLower.contains("vqserve")
                || selectorLower.contains("moe.video") || selectorLower.contains("aj2635")
                || selectorLower.contains("prestreamnos");
    }

    /**
     * Map ad-iframe hostname to a stable parent-frame src needle.
     * Never returns Stravers / Alloha / Kodik / Turbo(obrut) needles.
     */
    private static String adFrameSrcNeedle(String frameHost) {
        String h = frameHost == null ? "" : frameHost.trim().toLowerCase(Locale.US);
        if (h.isEmpty()) return "";
        if (h.contains("stravers") || h.contains("bulkikim") || h.contains("villybizy")
                || h.contains("alloha") || h.contains("kodik") || h.contains("voidboost")
                || h.contains("videocdn") || h.contains("collaps") || h.contains("hdvb")
                || h.contains("obrut") || h.contains("nextembed") || h.contains("shortener2")
                || h.contains("videotoday")) {
            return "";
        }
        if (h.contains("moviead55")) return "moviead55";
        if (h.contains("buzzoola")) return "buzzoola";
        if (h.contains("traffaret")) return "traffaret";
        if (h.contains("adriver")) return "adriver";
        if (h.contains("video-mech")) return "video-mech";
        if (h.contains("betweendigital")) return "betweendigital";
        if (h.contains("vqserve")) return "vqserve";
        if (h.contains("moe.video")) return "moe.video";
        if (h.contains("aj2635")) return "aj2635";
        if (h.contains("prestreamnos")) return "prestreamnos";
        if (h.contains("ussp.io")) return "ussp.io";
        if (h.contains("showjet")) return "showjet";
        if (h.contains("skcrtxr")) return "skcrtxr";
        if (h.contains("adlook")) return "adlook";
        if (h.contains("bidster")) return "bidster";
        String[] parts = h.split("\\.");
        if (parts.length >= 2) {
            String base = parts[parts.length - 2] + "." + parts[parts.length - 1];
            if (base.contains("stravers") || base.contains("alloha") || base.contains("kodik")) return "";
            return base;
        }
        return h;
    }

    /** Hide parent-frame iframes matching needle and optional positioned wrappers; never Stravers. */
    private void hideParentAdIframes(WebView web, String needle, String ruleId) {
        if (web == null || needle == null || needle.isEmpty()) return;
        String js = "(function(){try{" +
                "var needle=" + JSONObject.quote(needle.toLowerCase(Locale.US)) + ";" +
                "var ruleId=" + JSONObject.quote(ruleId == null ? "" : ruleId) + ";" +
                "function playerUrl(u){u=String(u||'').toLowerCase();return /stravers\\.live|bulkikim|villybizy|alloha|kodik|voidboost|videocdn|collaps|hdvb|nextembed\\.ws|shortener2\\.link|videotoday\\.site|obrut\\.show/.test(u);}" +
                "function hide(e){try{if(!e)return 0;e.setAttribute('data-sidi-manual-hidden','1');if(ruleId)e.setAttribute('data-sidi-manual-rule',ruleId);" +
                "e.style.setProperty('display','none','important');e.style.setProperty('visibility','hidden','important');e.style.setProperty('pointer-events','none','important');return 1;}catch(x){return 0;}}" +
                "var n=0;document.querySelectorAll('iframe[src]').forEach(function(f){var s=String(f.src||f.getAttribute('src')||'').toLowerCase();" +
                "if(playerUrl(s)||s.indexOf(needle)<0)return;n+=hide(f);var p=f.parentElement,i=0;" +
                "while(p&&p!==document.body&&i<5){try{var c=getComputedStyle(p),r=p.getBoundingClientRect();" +
                "var pos=c.position==='fixed'||c.position==='sticky'||c.position==='absolute';" +
                "var a=r.width*r.height,screen=Math.max(1,innerWidth*innerHeight);" +
                "var rid=String(p.id||'');var randomId=/^[A-Za-z]{5}[0-9]{10,22}$/.test(rid);" +
                "if((pos||randomId)&&a<screen*0.98&&a>40*40){n+=hide(p);break;}}catch(z){}p=p.parentElement;i++;}});" +
                "return n;}catch(e){return -1;}})();";
        try {
            web.evaluateJavascript(js, value -> Log.i("SidiAdPicker",
                    "AD_FRAME_PARENT_HIDE needle=" + needle + " hidden=" + value));
        } catch (Throwable ignored) {
        }
    }

    private final class PlayerChoiceBridge {
        private final BrowserTab ownerTab;
        private final WebView ownerWeb;

        PlayerChoiceBridge(BrowserTab ownerTab, WebView ownerWeb) {
            this.ownerTab = ownerTab;
            this.ownerWeb = ownerWeb;
        }

        @JavascriptInterface
        public void save(int index, String label) {
            runOnUiThread(() -> {
                if (ownerTab.webView != ownerWeb || index < 0 || index > 50) return;
                MovieRecord record = store.get(ownerTab.key);
                if (record == null) return;
                ownerTab.lastManualPlayerChoiceAt = SystemClock.elapsedRealtime();
                ownerTab.playerChoiceRestoredGeneration = ownerTab.playerLoadGeneration;
                if (applyAutoPlayer(record, index, label, "")) {
                    store.update(record);
                    refreshPlayerToolbar(ownerTab);
                    if (activeTab == null) refreshHome();
                }
                Log.i("SidiPlayerChoice", "PLAYER_CHOICE_SAVED key=" + ownerTab.key
                        + " index=" + index + " label=" + record.autoPlayerLabel);
            });
        }

        @JavascriptInterface
        public void observe(int index, String label, String iframeSrc) {
            runOnUiThread(() -> {
                if (ownerTab.webView != ownerWeb) return;
                if (!shouldAcceptKinoboxPlayerObserve(ownerTab, index, iframeSrc)) {
                    Log.i("SidiPlayerChoice", "PLAYER_CHOICE_OBSERVE_IGNORED key=" + ownerTab.key
                            + " index=" + index + " restoreIndex=" + ownerTab.restorePlayerIndex);
                    return;
                }
                MovieRecord record = store.get(ownerTab.key);
                if (record == null) return;
                if (applyAutoPlayer(record, index, label, iframeSrc)) {
                    store.update(record);
                    refreshPlayerToolbar(ownerTab);
                    if (activeTab == null) refreshHome();
                    Log.i("SidiPlayerChoice", "PLAYER_CHOICE_OBSERVED key=" + ownerTab.key
                            + " index=" + record.autoPlayerIndex + " label=" + record.autoPlayerLabel);
                }
            });
        }
    }

    private final class AdPickerBridge {
        private final BrowserTab ownerTab;
        private final WebView ownerWeb;

        AdPickerBridge(BrowserTab ownerTab, WebView ownerWeb) {
            this.ownerTab = ownerTab;
            this.ownerWeb = ownerWeb;
        }

        @JavascriptInterface
        public boolean isActive() {
            return adRemovalMode && ownerTab.webView == ownerWeb;
        }

        @JavascriptInterface
        public int decision(String token) {
            Integer value = token == null ? null : adPickerDecisions.get(token);
            return value == null ? 0 : value;
        }

        @JavascriptInterface
        public String rulesForHost(String host) {
            try {
                String normalized = host == null ? "" : host.toLowerCase(Locale.US).replaceFirst("^www\\.", "");
                JSONArray out = new JSONArray();
                for (AdRemovalStore.Rule rule : adRemovalStore.forHost(normalized)) {
                    JSONObject item = new JSONObject();
                    item.put("id", rule.id);
                    item.put("selector", rule.selector);
                    item.put("tag", rule.tag);
                    item.put("href", rule.href);
                    item.put("text", rule.text);
                    out.put(item);
                }
                return out.toString();
            } catch (Throwable error) {
                return "[]";
            }
        }

        @JavascriptInterface
        public void pick(String host, String selector, String token, String tag, String href, String text) {
            runOnUiThread(() -> {
                if (!adRemovalMode || ownerTab.webView != ownerWeb) return;
                if (adPickerPromptOpen) {
                    adPickerDecisions.put(token, -1);
                    handler.postDelayed(() -> adPickerDecisions.remove(token), 30000L);
                    return;
                }
                if (!isSafeManualSelection(selector, tag, href)) {
                    adPickerDecisions.put(token, -1);
                    toast("Этот элемент нельзя блокировать: он может быть частью плеера");
                    handler.postDelayed(() -> adPickerDecisions.remove(token), 30000L);
                    return;
                }
                adPickerPromptOpen = true;
                String label = text == null ? "" : text.trim();
                if (label.length() > 90) label = label.substring(0, 90) + "…";
                String message = (label.isEmpty() ? "" : label + "\n\n") + selector;
                AlertDialog dialog = new AlertDialog.Builder(MainActivity.this)
                        .setTitle("Удалить этот элемент?")
                        .setMessage(message)
                        .setNegativeButton("Отмена", (d, which) -> {
                            adPickerDecisions.put(token, -1);
                            handler.postDelayed(() -> adPickerDecisions.remove(token), 30000L);
                        })
                        .setPositiveButton("Удалить", (d, which) -> {
                            try {
                                boolean permanent = pendingPermanentAdRule;
                                AdRemovalStore.Rule saved = permanent
                                        ? adRemovalStore.addPermanent(host, selector, tag, href, text)
                                        : adRemovalStore.add(host, selector, tag, href, text);
                                pendingPermanentAdRule = false;
                                Log.i("SidiAdPicker", "MANUAL_AD_RULE_ADDED host=" + saved.host
                                        + " selector=" + saved.selector + " tag=" + saved.tag
                                        + " href=" + saved.href
                                        + " permanent=" + saved.permanent
                                        + " text=" + (saved.text == null ? "" : saved.text.replace('\n', ' ').replace('\r', ' ')));
                                adPickerDecisions.put(token, 1);
                                handler.postDelayed(() -> adPickerDecisions.remove(token), 30000L);
                                applySavedAdRules(ownerWeb);
                                injectPlayerSafeLayout(ownerWeb);
                                restorePlayerViewport(ownerWeb);
                                autoHideKnownAdPopups(ownerWeb, "after-manual");
                                toast(permanent
                                        ? "Неотключаемое правило сохранено"
                                        : "Реклама скрыта. Режим выбора остаётся включён");
                            } catch (Throwable error) {
                                Log.e("SidiAdPicker", "MANUAL_AD_RULE_SAVE_FAILED", error);
                                adPickerDecisions.put(token, -1);
                                toast("Не удалось сохранить правило");
                            }
                        })
                        .create();
                dialog.setOnDismissListener(d -> {
                    adPickerPromptOpen = false;
                    // Dialog can leave focus/layout odd in fullscreen — restore player hit targets.
                    if (ownerTab.webView == ownerWeb) {
                        injectPlayerSafeLayout(ownerWeb);
                        restorePlayerViewport(ownerWeb);
                    }
                });
                dialog.show();
            });
        }

        @JavascriptInterface
        public void candidate(String reason) {
            Log.i("SidiAdPicker", "PICKER_CANDIDATE " + reason);
        }

        @JavascriptInterface
        public void rejected(String reason) {
            Log.i("SidiAdPicker", "PICKER_REJECTED reason=" + reason);
            runOnUiThread(() -> toast("Не удалось выбрать рекламный слой в этой точке"));
        }

        @JavascriptInterface
        public void deferred(String reason) {
            Log.i("SidiAdPicker", "PICKER_DEFER_TO_FRAME reason=" + reason);
        }

        /** Playhead of video.allplay__video inside the Stravers frame. Not the Kinobox page. */
        @JavascriptInterface
        public void playhead(String positionRaw, String durationRaw) {
            if (ownerTab.webView != ownerWeb) return;
            long position = parsePlayhead(positionRaw);
            long duration = parsePlayhead(durationRaw);
            runOnUiThread(() -> {
                if (ownerTab.webView != ownerWeb) return;
                savePlayhead(ownerTab, position, duration);
            });
        }

        /** Live Allplay translation/season/episode, or iframe.src fallback. Never overwrites notes. */
        @JavascriptInterface
        public void choice(String translation, String seasonRaw, String episodeRaw, String source) {
            if (ownerTab.webView != ownerWeb) return;
            final boolean live = source == null || !"src".equals(source);
            final String voice = translation;
            final int seasonIn = (int) parsePlayhead(seasonRaw);
            final int episodeIn = (int) parsePlayhead(episodeRaw);
            runOnUiThread(() -> {
                if (ownerTab.webView != ownerWeb) return;
                MovieRecord record = store.get(ownerTab.key);
                if (record == null) return;
                int season = seasonIn;
                int episode = episodeIn;
                if (live && (season > 0 || episode > 0)
                        && (season != record.autoSeason || episode != record.autoEpisode)) {
                    if (ownerTab.pendingAutoSeason != season || ownerTab.pendingAutoEpisode != episode) {
                        ownerTab.pendingAutoSeason = season;
                        ownerTab.pendingAutoEpisode = episode;
                        ownerTab.pendingAutoHits = 1;
                        season = record.autoSeason;
                        episode = record.autoEpisode;
                    } else if (++ownerTab.pendingAutoHits < 2) {
                        season = record.autoSeason;
                        episode = record.autoEpisode;
                    }
                }
                if (applyAutoVoiceEpisode(record, voice, season, episode, live)) {
                    store.update(record);
                    refreshPlayerToolbar(ownerTab);
                    if (activeTab == null) refreshHome();
                    Log.i("SidiPlayhead", "choice key=" + record.key
                            + " source=" + (live ? "live" : "src")
                            + " translation=" + record.autoTranslation
                            + " season=" + record.autoSeason
                            + " episode=" + record.autoEpisode);
                }
            });
        }

        /**
         * Ad iframe (obrut/moviead55/…) clicked VIDEO before parent overlay exists.
         * Persist a parent-frame iframe[src*=…] rule — never Stravers.
         */
        @JavascriptInterface
        public void blockAdFrame(String frameHost) {
            runOnUiThread(() -> {
                if (!adRemovalMode || ownerTab.webView != ownerWeb) return;
                String needle = adFrameSrcNeedle(frameHost);
                if (needle.isEmpty()) {
                    Log.i("SidiAdPicker", "AD_FRAME_BLOCK_SKIP host=" + frameHost + " reason=not-clear-ad");
                    toast("Этот элемент нельзя блокировать: он может быть частью плеера");
                    return;
                }
                String pageHost = "";
                try {
                    String url = ownerWeb.getUrl();
                    if (url != null) {
                        String h = Uri.parse(url).getHost();
                        pageHost = h == null ? "" : h.toLowerCase(Locale.US).replaceFirst("^www\\.", "");
                    }
                } catch (Throwable ignored) {
                }
                if (pageHost.isEmpty()) {
                    toast("Не удалось определить страницу для правила");
                    return;
                }
                final String pageHostFinal = pageHost;
                final String needleFinal = needle;
                final String frameHostFinal = frameHost == null ? "" : frameHost;
                final String selector = "iframe[src*=\"" + needleFinal + "\"]";
                if (!isSafeManualSelection(selector, "iframe", "https://" + needleFinal + "/")) {
                    Log.i("SidiAdPicker", "AD_FRAME_BLOCK_UNSAFE host=" + frameHostFinal + " sel=" + selector);
                    toast("Этот элемент нельзя блокировать: он может быть частью плеера");
                    return;
                }
                if (adPickerPromptOpen) return;
                adPickerPromptOpen = true;
                String message = "Рекламный iframe\n" + frameHostFinal + "\n\n" + selector;
                AlertDialog dialog = new AlertDialog.Builder(MainActivity.this)
                        .setTitle("Удалить этот элемент?")
                        .setMessage(message)
                        .setNegativeButton("Отмена", (d, which) -> { })
                        .setPositiveButton("Удалить", (d, which) -> {
                            try {
                                boolean permanent = pendingPermanentAdRule;
                                AdRemovalStore.Rule saved = permanent
                                        ? adRemovalStore.addPermanent(pageHostFinal, selector, "iframe", "", "")
                                        : adRemovalStore.add(pageHostFinal, selector, "iframe", "", "");
                                pendingPermanentAdRule = false;
                                Log.i("SidiAdPicker", "MANUAL_AD_RULE_ADDED host=" + saved.host
                                        + " selector=" + saved.selector + " tag=" + saved.tag
                                        + " permanent=" + saved.permanent
                                        + " href= text= via=ad-frame-block frameHost=" + frameHostFinal);
                                hideParentAdIframes(ownerWeb, needleFinal, saved.id);
                                applySavedAdRules(ownerWeb);
                                injectPlayerSafeLayout(ownerWeb);
                                restorePlayerViewport(ownerWeb);
                                autoHideKnownAdPopups(ownerWeb, "after-ad-frame");
                                toast("Реклама скрыта. Режим выбора остаётся включён");
                            } catch (Throwable error) {
                                Log.e("SidiAdPicker", "AD_FRAME_BLOCK_SAVE_FAILED", error);
                                toast("Не удалось сохранить правило");
                            }
                        })
                        .create();
                dialog.setOnDismissListener(d -> {
                    adPickerPromptOpen = false;
                    if (ownerTab.webView == ownerWeb) {
                        injectPlayerSafeLayout(ownerWeb);
                        restorePlayerViewport(ownerWeb);
                    }
                });
                dialog.show();
            });
        }
    }


    private void markCurrentVideoAdvertisement(BrowserTab tab) {
        if (tab == null || tab.webView == null) {
            toast("Сначала откройте фильм или сериал");
            return;
        }
        final String pageUrl = tab.webView.getUrl();
        final long markerId = System.currentTimeMillis();
        Log.i("SidiVideoAd", "VIDEO_AD_MARK_BEGIN id=" + markerId + " page=" + (pageUrl == null ? "" : pageUrl));
        if (adBlocker != null) adBlocker.dumpRecentRequests(markerId, pageUrl);
        tab.adsSuppressSticky = true;
        try {
            tab.webView.evaluateJavascript("(function(){try{var v=document.querySelector('video');if(!v)return JSON.stringify({video:false,href:location.href});return JSON.stringify({video:true,href:location.href,src:v.currentSrc||v.src||'',currentTime:v.currentTime||0,duration:isFinite(v.duration)?v.duration:-1,paused:!!v.paused,readyState:v.readyState,networkState:v.networkState});}catch(e){return JSON.stringify({error:String(e&&e.message||e),href:location.href});}})();",
                    result -> {
                        Log.i("SidiVideoAd", "VIDEO_AD_MARK_DOM id=" + markerId + " data=" + result);
                        String videoSrc = "";
                        try {
                            String raw = result;
                            if (raw != null && raw.length() >= 2 && raw.charAt(0) == '"') {
                                raw = new JSONArray("[" + raw + "]").getString(0);
                            }
                            if (raw != null && raw.startsWith("{")) {
                                videoSrc = new JSONObject(raw).optString("src", "");
                            }
                        } catch (Throwable ignored) {
                        }
                        int learned = 0;
                        if (adBlocker != null) {
                            learned = adBlocker.learnFromVideoAdMark(pageUrl, videoSrc);
                            adBlocker.markPrimaryPlaybackSeen();
                        }
                        hideResumeAdContainers(tab.webView);
                        autoHideKnownAdPopups(tab.webView, "video-ad-mark");
                        final int n = learned;
                        runOnUiThread(() -> toast(n > 0
                                ? ("Видеореклама запомнена (" + n + "). Будет блокироваться на следующих запусках.")
                                : "Видеореклама помечена: suppress включён (хосты из трафика сохраним при повторе)."));
                        Log.i("SidiVideoAd", "VIDEO_AD_MARK_APPLIED id=" + markerId + " learnedHosts=" + n
                                + " sticky=true");
                    });
        } catch (Throwable error) {
            Log.w("SidiVideoAd", "VIDEO_AD_MARK_DOM_FAILED id=" + markerId, error);
            if (adBlocker != null) {
                int learned = adBlocker.learnFromVideoAdMark(pageUrl, "");
                adBlocker.markPrimaryPlaybackSeen();
                toast(learned > 0 ? ("Видеореклама запомнена (" + learned + ").") : "Suppress включён.");
            }
        }
        handler.postDelayed(() -> {
            if (adBlocker != null) {
                adBlocker.dumpRecentRequests(markerId, tab.webView == null ? pageUrl : tab.webView.getUrl());
                // Second pass: more requests may have arrived during the ad.
                adBlocker.learnFromVideoAdMark(pageUrl, "");
            }
            if (tab.webView != null) hideResumeAdContainers(tab.webView);
            Log.i("SidiVideoAd", "VIDEO_AD_MARK_END id=" + markerId);
        }, 5000L);
    }

    private void showAdRemovalMenu(BrowserTab tab) {
        if (tab == null || tab.webView == null) {
            toast("Сначала откройте фильм или сериал");
            return;
        }
        if (adRemovalMode) {
            String[] stopChoices = {
                    "Продолжить выбор объекта",
                    "Выключить режим",
                    "Отменить последнее удаление"
            };
            new AlertDialog.Builder(this)
                    .setTitle("Убрать рекламу")
                    .setItems(stopChoices, (d, which) -> {
                        if (which == 1) stopAdRemovalMode(tab, true);
                        else if (which == 2) undoManualAdRemoval();
                    })
                    .setNegativeButton("Закрыть", null)
                    .show();
            return;
        }
        String[] choices = {
                "Удалить объект",
                "Отметить неотключаемый",
                "Отменить последнее удаление"
        };
        new AlertDialog.Builder(this)
                .setTitle("Убрать рекламу")
                .setItems(choices, (d, which) -> {
                    if (which == 0) {
                        pendingPermanentAdRule = false;
                        startAdRemovalMode(tab);
                    } else if (which == 1) {
                        pendingPermanentAdRule = true;
                        startAdRemovalMode(tab);
                        toast("Следующий выбор сохранится как неотключаемый");
                    } else {
                        undoManualAdRemoval();
                    }
                })
                .setNegativeButton("Закрыть", null)
                .show();
    }

    private void undoManualAdRemoval() {
        if (adRemovalStore == null) return;
        AdRemovalStore.Rule removed = adRemovalStore.undoLast();
        if (removed == null) {
            toast("Нет удалений для отмены (семена и неотключаемые не снимаются)");
            return;
        }
        // 13.24: also strip CSS from __sidi_manual_css_1310 — 13.23 left sheet rules in place.
        String restore = "(function(){try{" +
                "var id=" + JSONObject.quote(removed.id) + ";" +
                "var sel=" + JSONObject.quote(removed.selector) + ";" +
                "function unhide(e){try{e.style.removeProperty('display');e.style.removeProperty('visibility');" +
                "e.style.removeProperty('pointer-events');e.style.removeProperty('opacity');" +
                "e.removeAttribute('data-sidi-manual-hidden');e.removeAttribute('data-sidi-manual-rule');" +
                "e.removeAttribute('hidden');}catch(x){}}" +
                "try{document.querySelectorAll('[data-sidi-manual-rule=\"'+id+'\"]').forEach(unhide);}catch(x){}" +
                "try{if(sel)document.querySelectorAll(sel).forEach(unhide);}catch(x){}" +
                "try{var st=document.getElementById('__sidi_manual_css_1310');if(st&&st.sheet){" +
                "for(var i=st.sheet.cssRules.length-1;i>=0;i--){try{var r=st.sheet.cssRules[i];" +
                "var t=String(r.selectorText||'');if(t===sel||t.indexOf(sel)>=0)st.sheet.deleteRule(i);" +
                "}catch(z){}}}}catch(x){}" +
                "return true;}catch(e){return false;}})();";
        for (BrowserTab tab : tabs) {
            if (tab.webView == null || tab.webView.getUrl() == null) continue;
            try {
                String host = Uri.parse(tab.webView.getUrl()).getHost();
                String normalized = host == null ? "" : host.toLowerCase(Locale.US).replaceFirst("^www\\.", "");
                if (removed.host.equals(normalized)) {
                    tab.webView.evaluateJavascript(restore, value ->
                            Log.i("SidiAdPicker", "MANUAL_AD_UNDO_DOM id=" + removed.id + " result=" + value));
                }
            } catch (Throwable ignored) {
            }
        }
        Log.i("SidiAdPicker", "MANUAL_AD_RULE_REMOVED host=" + removed.host
                + " selector=" + removed.selector + " id=" + removed.id
                + " permanent=" + removed.permanent + " seeded=" + removed.seeded);
        toast("Последнее удаление отменено");
    }


    private void showAddressReplacementDialog() {
        LinearLayout box = new LinearLayout(this);
        box.setOrientation(LinearLayout.VERTICAL);
        box.setPadding(dp(12), dp(4), dp(12), dp(8));
        android.widget.RadioGroup group = new android.widget.RadioGroup(this);
        group.setOrientation(android.widget.RadioGroup.VERTICAL);
        Map<Integer, String> ruleIds = new LinkedHashMap<>();
        String activeId = playerUrlRules.activeRuleId();

        android.widget.RadioButton none = new android.widget.RadioButton(this);
        none.setId(View.generateViewId());
        none.setText("без подмены");
        none.setTextColor(TEXT);
        none.setChecked(activeId.isEmpty());
        none.setTag("");
        group.addView(none);
        ruleIds.put(none.getId(), "");

        List<PlayerUrlRules.Rule> rules = playerUrlRules.allRules();
        for (PlayerUrlRules.Rule rule : rules) {
            android.widget.RadioButton radio = new android.widget.RadioButton(this);
            radio.setId(View.generateViewId());
            radio.setText(rule.label);
            radio.setTextColor(TEXT);
            radio.setChecked(rule.id.equals(activeId));
            radio.setTag(rule.id);
            group.addView(radio);
            ruleIds.put(radio.getId(), rule.id);
        }
        box.addView(group);

        Button add = settingsButton("+ Добавить правило", "");
        Button delete = settingsButton("Удалить выбранное пользовательское правило", "");
        box.addView(add, settingsCardButtonParams());
        box.addView(delete, settingsCardButtonParams());

        AlertDialog dialog = new AlertDialog.Builder(this)
                .setTitle("Плеер → Подмена адреса")
                .setView(box)
                .setNegativeButton("Закрыть", null)
                .create();

        Runnable updateDelete = () -> {
            String selected = playerUrlRules.activeRuleId();
            boolean custom = false;
            for (PlayerUrlRules.Rule rule : playerUrlRules.allRules()) {
                if (rule.id.equals(selected)) { custom = !rule.builtIn; break; }
            }
            delete.setEnabled(custom);
        };

        group.setOnCheckedChangeListener((g, checkedId) -> {
            String selected = ruleIds.get(checkedId);
            if (selected == null) return;
            String before = playerUrlRules.activeRuleId();
            playerUrlRules.setActiveRule(selected);
            updateDelete.run();
            if (!before.equals(playerUrlRules.activeRuleId())) reloadActivePlayerForReplacementRule();
        });
        add.setOnClickListener(v -> {
            dialog.dismiss();
            showAddAddressRuleDialog();
        });
        delete.setOnClickListener(v -> {
            String selected = playerUrlRules.activeRuleId();
            if (selected.isEmpty()) return;
            if (playerUrlRules.deleteCustomRule(selected)) {
                reloadActivePlayerForReplacementRule();
                dialog.dismiss();
                showAddressReplacementDialog();
            }
        });
        updateDelete.run();
        dialog.show();
    }

    private void showAddAddressRuleDialog() {
        LinearLayout box = new LinearLayout(this);
        box.setOrientation(LinearLayout.VERTICAL);
        box.setPadding(dp(20), 0, dp(20), 0);
        EditText from = formField("Что заменить", "", true);
        EditText to = formField("На что заменить", "", true);
        box.addView(fieldBlock("Что заменить:", from));
        box.addView(fieldBlock("На что заменить:", to));
        AlertDialog dialog = new AlertDialog.Builder(this)
                .setTitle("Добавить правило")
                .setView(box)
                .setNegativeButton("Отмена", (d, w) -> showAddressReplacementDialog())
                .setPositiveButton("Добавить", null)
                .create();
        dialog.setOnShowListener(v -> dialog.getButton(AlertDialog.BUTTON_POSITIVE).setOnClickListener(btn -> {
            String a = from.getText().toString().trim();
            String b = to.getText().toString().trim();
            if (a.isEmpty()) { from.setError("Введите, что заменить"); return; }
            if (b.isEmpty()) { to.setError("Введите, на что заменить"); return; }
            try {
                playerUrlRules.addCustomRule(a, b);
                reloadActivePlayerForReplacementRule();
                dialog.dismiss();
                showAddressReplacementDialog();
            } catch (Throwable error) {
                toast("Не удалось сохранить правило");
            }
        }));
        dialog.show();
    }

    private void reloadActivePlayerForReplacementRule() {
        BrowserTab tab = activeTab;
        if (tab == null || tab.webView == null) return;
        MovieRecord record = store.get(tab.key);
        String next = playerUrlFor(record);
        if (next.isEmpty()) return;
        tab.mainFrameRetryCount = 0;
        tab.playerReady = false;
        tab.playbackResourceSeen = false;
        tab.playerIframeSeen = false;
        tab.directPlayerPromotionTried = false;
        tab.directPlayerFallbackUsed = false;
        showPlayerShield(tab, "Загружаем плеер…");
        showPlayerLoading(tab);
        tab.webView.loadUrl(next);
    }

    private String filterUpdateLabel() {
        return "13.8";
    }

    private String listDensityLabel() {
        if ("dense".equals(listDensity)) return "плотный";
        if ("comfortable".equals(listDensity)) return "свободный";
        return "обычный";
    }

    private String accentStrengthLabel() {
        if (accentStrength <= 0) return "мягкий";
        if (accentStrength >= 2) return "яркий";
        return "обычный";
    }

    private JSONObject buildSettingsExportJson(boolean full) throws Exception {
        JSONObject root = new JSONObject();
        root.put("kind", "sidi-settings");
        root.put("version", 1);
        root.put("app", shortAppVersion());
        JSONObject appearance = new JSONObject();
        appearance.put("theme", getThemeMode());
        appearance.put("textScale", uiTextScale);
        appearance.put("buttonScale", uiButtonScale);
        appearance.put("listDensity", listDensity);
        appearance.put("reduceMotion", reduceMotion);
        appearance.put("accentStrength", accentStrength);
        appearance.put("homeFavorites", isHomeFavoritesEnabled());
        appearance.put("homeHistory", isHomeHistoryEnabled());
        root.put("appearance", appearance);
        JSONObject player = new JSONObject();
        player.put("rememberVoice", isRememberVoiceEnabled());
        player.put("activePlayerRule", playerUrlRules == null ? "" : playerUrlRules.activeRuleId());
        root.put("player", player);
        if (full && adRemovalStore != null) {
            root.put("adRules", adRemovalStore.exportRules(false));
            root.put("mode", "full");
        } else {
            root.put("mode", "compact");
        }
        JSONObject system = new JSONObject();
        org.json.JSONArray feeds = new org.json.JSONArray();
        for (String feed : UpdateManager.extraUpdateUrls(this)) feeds.put(feed);
        system.put("extraUpdateFeeds", feeds);
        root.put("system", system);
        return root;
    }

    private void applySettingsImportJson(JSONObject root) throws Exception {
        if (root == null || !"sidi-settings".equals(root.optString("kind", ""))) {
            throw new IllegalArgumentException("Это не QR настроек «Сиди и смотри»");
        }
        JSONObject appearance = root.optJSONObject("appearance");
        android.content.SharedPreferences.Editor edit = uiPrefs().edit();
        if (appearance != null) {
            if (appearance.has("theme")) edit.putString(KEY_THEME_MODE, appearance.optString("theme", "night"));
            if (appearance.has("textScale")) edit.putFloat(KEY_TEXT_SCALE,
                    clampFloat((float) appearance.optDouble("textScale", 1.0), 0.85f, 1.35f));
            if (appearance.has("buttonScale")) edit.putFloat(KEY_BUTTON_SCALE,
                    clampFloat((float) appearance.optDouble("buttonScale", 1.0), 0.85f, 1.35f));
            if (appearance.has("listDensity")) edit.putString(KEY_LIST_DENSITY,
                    appearance.optString("listDensity", "normal"));
            if (appearance.has("reduceMotion")) edit.putBoolean(KEY_REDUCE_MOTION,
                    appearance.optBoolean("reduceMotion", false));
            if (appearance.has("accentStrength")) edit.putInt(KEY_ACCENT_STRENGTH,
                    appearance.optInt("accentStrength", 1));
            if (appearance.has("homeFavorites")) edit.putBoolean(KEY_HOME_FAVORITES,
                    appearance.optBoolean("homeFavorites", true));
            if (appearance.has("homeHistory")) edit.putBoolean(KEY_HOME_HISTORY,
                    appearance.optBoolean("homeHistory", true));
        }
        JSONObject player = root.optJSONObject("player");
        if (player != null) {
            if (player.has("rememberVoice")) edit.putBoolean(KEY_REMEMBER_VOICE,
                    player.optBoolean("rememberVoice", true));
            String ruleId = player.optString("activePlayerRule", "");
            if (playerUrlRules != null && ruleId != null) playerUrlRules.setActiveRule(ruleId);
        }
        edit.apply();
        JSONArray adRules = root.optJSONArray("adRules");
        if (adRules != null && adRemovalStore != null) {
            int n = adRemovalStore.importRules(adRules);
            Log.i("SidiSettings", "SETTINGS_IMPORT_AD_RULES count=" + n);
        }
        JSONObject system = root.optJSONObject("system");
        if (system != null && system.has("extraUpdateFeeds")) {
            JSONArray feeds = system.optJSONArray("extraUpdateFeeds");
            List<String> imported = new ArrayList<>();
            if (feeds != null) {
                for (int i = 0; i < feeds.length(); i++) {
                    String feed = feeds.optString(i, "").trim();
                    if (!feed.isEmpty()) imported.add(feed);
                }
            }
            UpdateManager.replaceExtraUpdateUrls(this, imported);
        }
        loadUiShellPrefs();
        applyThemePalette();
    }

    private void showSettingsQrExportDialog() {
        String[] modes = {"Компактный (оформление + плеер)", "Полный (+ правила рекламы)"};
        new AlertDialog.Builder(this)
                .setTitle("Экспорт QR настроек")
                .setItems(modes, (d, which) -> showSettingsQrBitmap(which == 1))
                .setNegativeButton("Отмена", null)
                .show();
    }

    private void showSettingsQrBitmap(boolean full) {
        try {
            JSONObject root = buildSettingsExportJson(full);
            String payload = SETTINGS_QR_PREFIX + buildQrPayload(root.toString()).substring("SIDI1:".length());
            // Prefer SIDISET1: + compressed body; fall back to raw JSON if QR too large.
            Bitmap bitmap;
            try {
                bitmap = createQrBitmap(payload, 720);
            } catch (Throwable tooBig) {
                if (full) {
                    toast("Полный набор не влез в QR — пробую компактный");
                    showSettingsQrBitmap(false);
                    return;
                }
                payload = SETTINGS_QR_PREFIX + Base64.encodeToString(
                        root.toString().getBytes(StandardCharsets.UTF_8),
                        Base64.URL_SAFE | Base64.NO_WRAP | Base64.NO_PADDING);
                bitmap = createQrBitmap(payload, 720);
            }
            ImageView image = new ImageView(this);
            image.setImageBitmap(bitmap);
            image.setAdjustViewBounds(true);
            image.setPadding(dp(16), dp(8), dp(16), dp(8));
            TextView info = text(full
                    ? "Полный QR: оформление, плеер, флаги главной и правила ad-block."
                    : "Компактный QR: оформление, плеер и флаги главной.", 13, MUTED);
            info.setPadding(dp(16), 0, dp(16), dp(8));
            LinearLayout box = new LinearLayout(this);
            box.setOrientation(LinearLayout.VERTICAL);
            box.addView(info);
            box.addView(image, new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));
            new AlertDialog.Builder(this)
                    .setTitle("QR настроек")
                    .setView(box)
                    .setPositiveButton("Готово", null)
                    .show();
        } catch (Throwable error) {
            Log.e("SidiSettings", "SETTINGS_QR_EXPORT_FAILED", error);
            toast("Не удалось создать QR: слишком много данных или ошибка кодирования");
        }
    }

    private void showSettingsQrImportDialog() {
        if (!getPackageManager().hasSystemFeature(PackageManager.FEATURE_CAMERA_ANY)) {
            EditText input = new EditText(this);
            input.setHint("Вставьте строку SIDISET1:…");
            input.setSingleLine(false);
            input.setMinLines(3);
            input.setPadding(dp(18), dp(8), dp(18), dp(8));
            new AlertDialog.Builder(this)
                    .setTitle("Импорт QR настроек")
                    .setView(input)
                    .setNegativeButton("Отмена", null)
                    .setPositiveButton("Импорт", (d, w) -> confirmImportSettingsPayload(input.getText().toString()))
                    .show();
            return;
        }
        pendingSettingsQrImport = "await";
        startQrScanner();
    }

    private void confirmImportSettingsPayload(String raw) {
        try {
            JSONObject root = decodeSettingsQrPayload(raw);
            new AlertDialog.Builder(this)
                    .setTitle("Импортировать настройки?")
                    .setMessage("Будут заменены тема, масштабы, флаги главной, «помнить озвучку»"
                            + ("full".equals(root.optString("mode")) ? " и правила ad-block." : "."))
                    .setNegativeButton("Отмена", null)
                    .setPositiveButton("Импорт", (d, which) -> {
                        try {
                            applySettingsImportJson(root);
                            toast("Настройки импортированы");
                            recreate();
                        } catch (Throwable error) {
                            Log.e("SidiSettings", "SETTINGS_IMPORT_APPLY_FAILED", error);
                            toast("Не удалось применить настройки");
                        }
                    })
                    .show();
        } catch (Throwable error) {
            Log.e("SidiSettings", "SETTINGS_IMPORT_DECODE_FAILED", error);
            toast("Неверный QR настроек");
        }
    }

    private JSONObject decodeSettingsQrPayload(String value) throws Exception {
        String trimmed = value == null ? "" : value.trim();
        if (trimmed.startsWith(SETTINGS_QR_PREFIX)) {
            String body = trimmed.substring(SETTINGS_QR_PREFIX.length());
            try {
                String json = decodeQrPayload("SIDI1:" + body);
                return new JSONObject(json);
            } catch (Throwable ignored) {
                byte[] raw = Base64.decode(body, Base64.URL_SAFE | Base64.NO_WRAP | Base64.NO_PADDING);
                return new JSONObject(new String(raw, StandardCharsets.UTF_8));
            }
        }
        if (trimmed.startsWith("{")) return new JSONObject(trimmed);
        String json = decodeQrPayload(trimmed);
        return new JSONObject(json);
    }

    private void confirmClearHistory() {
        new AlertDialog.Builder(this)
                .setTitle("Очистить историю?")
                .setMessage("Будет удалён список недавних просмотров. «Хочу посмотреть» и заметки останутся.")
                .setNegativeButton("Отмена", null)
                .setPositiveButton("Очистить", (dialog, which) -> {
                    int count = store.clearHistory();
                    refreshHome();
                    toast("Удалено из истории: " + count);
                })
                .show();
    }

    private void confirmClearFavorites() {
        new AlertDialog.Builder(this)
                .setTitle("Очистить «Хочу посмотреть»?")
                .setMessage("Отметка «Хочу посмотреть» будет снята со всех фильмов.")
                .setNegativeButton("Отмена", null)
                .setPositiveButton("Очистить", (dialog, which) -> {
                    int count = store.clearFavorites();
                    refreshHome();
                    refreshPlayerToolbars();
                    toast("Убрано из «Хочу посмотреть»: " + count);
                })
                .show();
    }

    private void showTransferDataDialog() {
        AlertDialog progress = new AlertDialog.Builder(this)
                .setTitle("Передача данных")
                .setMessage("Создаю резервную копию и локальную ссылку…")
                .setCancelable(false)
                .create();
        progress.show();
        try {
            String json = store.exportData().toString();
            DataTransferManager.serve(this, json, new DataTransferManager.Callback() {
                @Override
                public void onSuccess(DataTransferManager.Result result) {
                    progress.dismiss();
                    if (activeTransferResult != null) activeTransferResult.stop();
                    activeTransferResult = result;
                    showTransferReadyDialog(result);
                }

                @Override
                public void onError(String message, Throwable error) {
                    progress.dismiss();
                    Log.e("SidiTransfer", message, error);
                    new AlertDialog.Builder(MainActivity.this)
                            .setTitle("Не удалось передать данные")
                            .setMessage(message + "\n\n" + (error == null ? "Неизвестная ошибка" : error.getMessage()))
                            .setPositiveButton("Закрыть", null)
                            .show();
                }
            });
        } catch (Throwable error) {
            progress.dismiss();
            toast("Не удалось создать резервную копию");
        }
    }

    private void showTransferReadyDialog(DataTransferManager.Result result) {
        LinearLayout box = new LinearLayout(this);
        box.setOrientation(LinearLayout.HORIZONTAL);
        box.setGravity(Gravity.CENTER_VERTICAL);
        box.setPadding(dp(12), dp(4), dp(12), dp(4));
        int qrSize = dp(compact ? 150 : 180);
        ImageView qr = new ImageView(this);
        qr.setBackgroundColor(Color.WHITE);
        qr.setScaleType(ImageView.ScaleType.FIT_CENTER);
        try {
            qr.setImageBitmap(createQrBitmap(result.transferUrl, qrSize));
        } catch (Throwable error) {
            Log.e("SidiTransfer", "QR generation failed", error);
        }
        box.addView(qr, new LinearLayout.LayoutParams(qrSize, qrSize));

        LinearLayout right = new LinearLayout(this);
        right.setOrientation(LinearLayout.VERTICAL);
        right.setPadding(dp(12), 0, 0, 0);
        TextView link = text(result.transferUrl, 10, TEXT);
        link.setTextIsSelectable(true);
        link.setGravity(Gravity.CENTER_VERTICAL);
        link.setPadding(dp(8), dp(6), dp(8), dp(6));
        link.setBackground(rounded(PANEL_2, 8));
        right.addView(link, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(58)));
        Button copy = accentButton("Скопировать ссылку");
        LinearLayout.LayoutParams cp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(42));
        cp.setMargins(0, dp(8), 0, 0);
        right.addView(copy, cp);
        box.addView(right, new LinearLayout.LayoutParams(0, qrSize, 1f));

        AlertDialog dialog = new AlertDialog.Builder(this)
                .setTitle("Передача готова")
                .setView(box)
                .setNegativeButton("Закрыть", null)
                .setNeutralButton("Остановить", (d, which) -> {
                    result.stop();
                    if (activeTransferResult == result) activeTransferResult = null;
                })
                .create();
        copy.setOnClickListener(v -> {
            ClipboardManager clipboard = (ClipboardManager) getSystemService(Context.CLIPBOARD_SERVICE);
            clipboard.setPrimaryClip(ClipData.newPlainText("Сиди и смотри — передача", result.transferUrl));
            toast("Ссылка скопирована");
        });
        dialog.show();
    }

    private void showReceiveDataDialog() {
        LinearLayout box = new LinearLayout(this);
        box.setOrientation(LinearLayout.VERTICAL);
        box.setPadding(dp(20), dp(8), dp(20), dp(8));
        EditText linkInput = formField("http://192.168…/backup.json", "", true);
        box.addView(linkInput, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(46)));
        Button importLink = accentButton("Принять по ссылке");
        Button scan = smallButton("Сканировать QR");
        Button paste = smallButton("Вставить ссылку");
        LinearLayout actions = new LinearLayout(this);
        actions.setOrientation(LinearLayout.HORIZONTAL);
        LinearLayout.LayoutParams ap1 = new LinearLayout.LayoutParams(0, dp(42), 1f);
        ap1.setMargins(0, dp(8), dp(4), 0);
        LinearLayout.LayoutParams ap2 = new LinearLayout.LayoutParams(0, dp(42), 1f);
        ap2.setMargins(dp(4), dp(8), dp(4), 0);
        LinearLayout.LayoutParams ap3 = new LinearLayout.LayoutParams(0, dp(42), 1f);
        ap3.setMargins(dp(4), dp(8), 0, 0);
        actions.addView(importLink, ap1);
        actions.addView(scan, ap2);
        actions.addView(paste, ap3);
        box.addView(actions, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(50)));
        AlertDialog dialog = new AlertDialog.Builder(this)
                .setTitle("Принять данные")
                .setView(box)
                .setNegativeButton("Закрыть", null)
                .create();
        importLink.setOnClickListener(v -> importFromInput(linkInput.getText().toString(), dialog));
        scan.setOnClickListener(v -> {
            dialog.dismiss();
            startQrScanner();
        });
        paste.setOnClickListener(v -> {
            try {
                ClipboardManager clipboard = (ClipboardManager) getSystemService(Context.CLIPBOARD_SERVICE);
                if (clipboard.hasPrimaryClip() && clipboard.getPrimaryClip() != null) {
                    CharSequence value = clipboard.getPrimaryClip().getItemAt(0).coerceToText(this);
                    linkInput.setText(value);
                }
            } catch (Throwable ignored) {
            }
        });
        dialog.show();
    }

    private void importFromInput(String value, AlertDialog parentDialog) {
        String input = value == null ? "" : value.trim();
        if (input.isEmpty()) {
            toast("Введите ссылку или отсканируйте QR");
            return;
        }
        if ("await".equals(pendingSettingsQrImport)
                || input.startsWith(SETTINGS_QR_PREFIX)
                || (input.startsWith("{") && input.contains("sidi-settings"))) {
            pendingSettingsQrImport = null;
            confirmImportSettingsPayload(input);
            if (parentDialog != null) parentDialog.dismiss();
            return;
        }
        if (!input.startsWith("http://") && !input.startsWith("https://")) {
            try {
                importBackupValue(input);
                if (parentDialog != null) parentDialog.dismiss();
            } catch (Throwable error) {
                toast("Некорректная резервная копия");
            }
            return;
        }
        AlertDialog progress = new AlertDialog.Builder(this)
                .setTitle("Получение данных")
                .setMessage("Загружаю резервную копию…")
                .setCancelable(false)
                .create();
        progress.show();
        ioPool.execute(() -> {
            try {
                String json = downloadBackupText(input);
                runOnUiThread(() -> {
                    progress.dismiss();
                    try {
                        importBackupValue(json);
                        if (parentDialog != null) parentDialog.dismiss();
                    } catch (Throwable error) {
                        toast("Ссылка не содержит резервную копию «Сиди и смотри»");
                    }
                });
            } catch (Throwable error) {
                runOnUiThread(() -> {
                    progress.dismiss();
                    new AlertDialog.Builder(MainActivity.this)
                            .setTitle("Не удалось получить данные")
                            .setMessage(error.getMessage() == null ? error.toString() : error.getMessage())
                            .setPositiveButton("Закрыть", null)
                            .show();
                });
            }
        });
    }

    private String downloadBackupText(String rawUrl) throws Exception {
        HttpURLConnection connection = null;
        try {
            connection = (HttpURLConnection) new URL(rawUrl).openConnection();
            connection.setConnectTimeout(10000);
            connection.setReadTimeout(15000);
            connection.setInstanceFollowRedirects(true);
            connection.setRequestProperty("Accept", "application/json,text/plain,*/*");
            int code = connection.getResponseCode();
            if (code < 200 || code >= 300) throw new IllegalStateException("Сервер вернул HTTP " + code);
            int max = 5 * 1024 * 1024;
            try (InputStream input = connection.getInputStream();
                 ByteArrayOutputStream output = new ByteArrayOutputStream()) {
                byte[] buffer = new byte[8192];
                int total = 0;
                int read;
                while ((read = input.read(buffer)) >= 0) {
                    total += read;
                    if (total > max) throw new IllegalStateException("Резервная копия слишком большая");
                    output.write(buffer, 0, read);
                }
                return output.toString(StandardCharsets.UTF_8.name());
            }
        } finally {
            if (connection != null) connection.disconnect();
        }
    }

    private void showDataDialog() {
        LinearLayout box = new LinearLayout(this);
        box.setOrientation(LinearLayout.VERTICAL);
        box.setGravity(Gravity.CENTER_HORIZONTAL);
        box.setPadding(dp(20), dp(8), dp(20), dp(8));

        ImageView qrImage = new ImageView(this);
        qrImage.setScaleType(ImageView.ScaleType.FIT_CENTER);
        qrImage.setBackgroundColor(Color.WHITE);
        int qrSize = dp(compact ? 260 : 320);
        box.addView(qrImage, new LinearLayout.LayoutParams(qrSize, qrSize));

        TextView info = text("QR содержит резервную копию истории, «Хочу посмотреть», заметок и прогресса.", 13, MUTED);
        info.setGravity(Gravity.CENTER);
        info.setPadding(0, dp(12), 0, 0);
        box.addView(info, new LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));

        Button copy = accentButton("Скопировать резервную копию");
        LinearLayout.LayoutParams cp = new LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, dp(50));
        cp.setMargins(0, dp(14), 0, 0);
        box.addView(copy, cp);

        Button scan = accentButton("Сканировать QR-код");
        LinearLayout.LayoutParams sp = new LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, dp(50));
        sp.setMargins(0, dp(10), 0, 0);
        box.addView(scan, sp);

        Button paste = smallButton("Импортировать из буфера");
        LinearLayout.LayoutParams pp = new LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, dp(50));
        pp.setMargins(0, dp(10), 0, 0);
        box.addView(paste, pp);

        Button diagnostics = smallButton("Собрать диагностику");
        diagnostics.setCompoundDrawablePadding(dp(8));
        LinearLayout.LayoutParams dpParams = new LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, dp(50));
        dpParams.setMargins(0, dp(10), 0, 0);
        box.addView(diagnostics, dpParams);

        final String[] payload = {""};
        try {
            String json = store.exportData().toString();
            payload[0] = buildQrPayload(json);
            qrImage.setImageBitmap(createQrBitmap(payload[0], qrSize));
        } catch (Exception e) {
            qrImage.setImageDrawable(null);
            info.setText("Данных слишком много для одного QR. Резервную копию можно скопировать кнопкой ниже.");
        }

        AlertDialog dialog = new AlertDialog.Builder(this)
                .setTitle("Передача данных")
                .setView(box)
                .setNegativeButton("Закрыть", null)
                .create();

        copy.setOnClickListener(v -> {
            try {
                String value = payload[0].isEmpty() ? store.exportData().toString() : payload[0];
                ClipboardManager clipboard = (ClipboardManager) getSystemService(Context.CLIPBOARD_SERVICE);
                clipboard.setPrimaryClip(ClipData.newPlainText("Сиди и смотри — резервная копия", value));
                toast("Резервная копия скопирована");
            } catch (Exception e) {
                toast("Не удалось создать копию");
            }
        });

        scan.setOnClickListener(v -> {
            dialog.dismiss();
            startQrScanner();
        });

        paste.setOnClickListener(v -> {
            try {
                ClipboardManager clipboard = (ClipboardManager) getSystemService(Context.CLIPBOARD_SERVICE);
                if (!clipboard.hasPrimaryClip() || clipboard.getPrimaryClip() == null) throw new IllegalStateException();
                CharSequence value = clipboard.getPrimaryClip().getItemAt(0).coerceToText(this);
                importBackupValue(value.toString());
            } catch (Exception e) {
                toast("В буфере нет корректной копии «Сиди и смотри»");
            }
        });

        diagnostics.setOnClickListener(v -> {
            dialog.dismiss();
            startDiagnosticsCollection();
        });
        dialog.show();
    }

    private void startDiagnosticsCollection() {
        AlertDialog progress = new AlertDialog.Builder(this)
                .setTitle("Диагностика")
                .setMessage("Собираю системный лог, сведения о WebView, плеере и устройстве…")
                .setCancelable(false)
                .create();
        progress.show();

        DiagnosticsManager.collectAndServe(this, new DiagnosticsManager.Callback() {
            @Override
            public void onSuccess(DiagnosticsManager.Result result) {
                if (isFinishing() || (Build.VERSION.SDK_INT >= 17 && isDestroyed())) {
                    result.stop();
                    return;
                }
                progress.dismiss();
                if (activeDiagnosticsResult != null) activeDiagnosticsResult.stop();
                activeDiagnosticsResult = result;
                showDiagnosticsDownloadDialog(result);
            }

            @Override
            public void onError(String message, Throwable error) {
                if (isFinishing() || (Build.VERSION.SDK_INT >= 17 && isDestroyed())) return;
                progress.dismiss();
                Log.e("SidiDiagnostics", message, error);
                new AlertDialog.Builder(MainActivity.this)
                        .setTitle("Не удалось собрать лог")
                        .setMessage(message + "\n\n" + (error == null ? "Неизвестная ошибка" : error.getMessage()))
                        .setPositiveButton("Закрыть", null)
                        .show();
            }
        });
    }

    private void showDiagnosticsDownloadDialog(DiagnosticsManager.Result result) {
        LinearLayout box = new LinearLayout(this);
        box.setOrientation(LinearLayout.HORIZONTAL);
        box.setGravity(Gravity.CENTER_VERTICAL);
        box.setPadding(dp(12), dp(4), dp(12), dp(4));

        int qrSize = dp(compact ? 150 : 180);
        ImageView qrImage = new ImageView(this);
        qrImage.setScaleType(ImageView.ScaleType.FIT_CENTER);
        qrImage.setBackgroundColor(Color.WHITE);
        try {
            qrImage.setImageBitmap(createQrBitmap(result.downloadUrl, qrSize));
        } catch (Exception error) {
            Log.e("SidiDiagnostics", "QR generation failed", error);
        }
        box.addView(qrImage, new LinearLayout.LayoutParams(qrSize, qrSize));

        LinearLayout right = new LinearLayout(this);
        right.setOrientation(LinearLayout.VERTICAL);
        right.setPadding(dp(12), 0, 0, 0);
        TextView status = text(result.fullSystemLog ? "Полный лог" : "Частичный лог",
                11, result.fullSystemLog ? ACCENT : Color.rgb(255, 184, 77));
        right.addView(status, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(22)));
        TextView instruction = text(
                "По этому QR-коду или ссылке можно скачать архив на телефон. " +
                        "Отправьте его в " + TELEGRAM_LOG_URL + ".",
                12, TEXT);
        instruction.setGravity(Gravity.START | Gravity.CENTER_VERTICAL);
        instruction.setLineSpacing(0, 1.08f);
        right.addView(instruction, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f));
        TextView url = text(result.downloadUrl, 10, TEXT);
        url.setTextIsSelectable(true);
        url.setGravity(Gravity.CENTER_VERTICAL);
        url.setPadding(dp(8), dp(4), dp(8), dp(4));
        url.setBackground(rounded(PANEL_2, 8));
        right.addView(url, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(42)));
        Button copyLink = accentButton("Скопировать ссылку");
        LinearLayout.LayoutParams cp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(36));
        cp.setMargins(0, dp(5), 0, 0);
        right.addView(copyLink, cp);
        box.addView(right, new LinearLayout.LayoutParams(0, qrSize, 1f));

        AlertDialog dialog = new AlertDialog.Builder(this)
                .setTitle("Диагностика готова")
                .setView(box)
                .setNegativeButton("Закрыть", null)
                .setNeutralButton("Остановить", (d, which) -> {
                    result.stop();
                    if (activeDiagnosticsResult == result) activeDiagnosticsResult = null;
                })
                .create();

        copyLink.setOnClickListener(v -> {
            ClipboardManager clipboard = (ClipboardManager) getSystemService(Context.CLIPBOARD_SERVICE);
            clipboard.setPrimaryClip(ClipData.newPlainText("Сиди и смотри — диагностика", result.downloadUrl));
            toast("Ссылка скопирована");
        });
        dialog.show();
    }

    private void openTelegram() {
        try {
            startActivity(new Intent(Intent.ACTION_VIEW, Uri.parse(TELEGRAM_URL)));
        } catch (Throwable error) {
            toast("Не удалось открыть Telegram");
        }
    }

    private void sendDiagnosticsByEmail(DiagnosticsManager.Result result) {
        try {
            Uri attachment = FileProvider.getUriForFile(
                    this, getPackageName() + ".fileprovider", result.zipFile);
            Intent email = new Intent(Intent.ACTION_SEND);
            email.setType("application/zip");
            email.putExtra(Intent.EXTRA_SUBJECT,
                    "Сиди и смотри — лог версии " + shortAppVersion());
            email.putExtra(Intent.EXTRA_TEXT, "Диагностический лог. " + TELEGRAM_LOG_URL);
            email.putExtra(Intent.EXTRA_STREAM, attachment);
            email.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION);
            startActivity(Intent.createChooser(email, "Отправить лог"));
        } catch (Throwable error) {
            toast("Не найдено приложение для отправки почты");
        }
    }

    private void startQrScanner() {
        if (!getPackageManager().hasSystemFeature(PackageManager.FEATURE_CAMERA_ANY)) {
            toast("На этом устройстве нет камеры. Введите локальную ссылку вручную.");
            return;
        }
        IntentIntegrator integrator = new IntentIntegrator(this);
        integrator.setDesiredBarcodeFormats(java.util.Collections.singleton(IntentIntegrator.QR_CODE));
        integrator.setPrompt("Наведите камеру на QR-код «Сиди и смотри»");
        integrator.setBeepEnabled(false);
        integrator.setBarcodeImageEnabled(false);
        integrator.setOrientationLocked(false);
        integrator.initiateScan();
    }

    private void importBackupValue(String value) throws Exception {
        String json = decodeQrPayload(value);
        JSONObject root = new JSONObject(json);
        if (root.optInt("version", 0) <= 0 || root.optJSONArray("items") == null) {
            throw new IllegalArgumentException("Invalid backup");
        }
        int changed = store.importData(root);
        refreshHome();
        refreshPlayerToolbars();
        toast("Импортировано записей: " + changed);
    }

    private String buildQrPayload(String json) throws Exception {
        ByteArrayOutputStream output = new ByteArrayOutputStream();
        try (DeflaterOutputStream deflater = new DeflaterOutputStream(output)) {
            deflater.write(json.getBytes(StandardCharsets.UTF_8));
        }
        return "SIDI1:" + Base64.encodeToString(output.toByteArray(),
                Base64.URL_SAFE | Base64.NO_WRAP | Base64.NO_PADDING);
    }

    private String decodeQrPayload(String value) throws Exception {
        String trimmed = value == null ? "" : value.trim();
        if (!trimmed.startsWith("SIDI1:")) return trimmed;
        byte[] compressed = Base64.decode(trimmed.substring(6), Base64.URL_SAFE | Base64.NO_WRAP | Base64.NO_PADDING);
        java.util.zip.InflaterInputStream inflater = new java.util.zip.InflaterInputStream(new ByteArrayInputStream(compressed));
        ByteArrayOutputStream output = new ByteArrayOutputStream();
        byte[] buffer = new byte[4096];
        int read;
        while ((read = inflater.read(buffer)) != -1) output.write(buffer, 0, read);
        inflater.close();
        return output.toString(StandardCharsets.UTF_8.name());
    }

    private Bitmap createQrBitmap(String value, int size) throws WriterException {
        Map<EncodeHintType, Object> hints = new LinkedHashMap<>();
        hints.put(EncodeHintType.CHARACTER_SET, "UTF-8");
        hints.put(EncodeHintType.ERROR_CORRECTION, ErrorCorrectionLevel.M);
        hints.put(EncodeHintType.MARGIN, 1);
        BitMatrix matrix = new QRCodeWriter().encode(value, BarcodeFormat.QR_CODE, size, size, hints);
        int[] pixels = new int[size * size];
        for (int y = 0; y < size; y++) {
            for (int x = 0; x < size; x++) {
                pixels[y * size + x] = matrix.get(x, y) ? Color.BLACK : Color.WHITE;
            }
        }
        Bitmap bitmap = Bitmap.createBitmap(size, size, Bitmap.Config.ARGB_8888);
        bitmap.setPixels(pixels, 0, size, 0, 0, size, size);
        return bitmap;
    }

    private void refreshPlayerToolbars() {
        for (BrowserTab tab : tabs) refreshPlayerToolbar(tab);
        rebuildTabButtons();
    }

    private void refreshPlayerToolbar(BrowserTab tab) {
        MovieRecord record = store.get(tab.key);
        if (record == null) return;
        if (tab.toolbarTitle != null) tab.toolbarTitle.setText(displayTitle(record));
        if (tab.toolbarMeta != null) tab.toolbarMeta.setText(playerMetaLine(record));
        if (tab.toolbarChoice != null) {
            String line = record.lastChoiceLine();
            tab.toolbarChoice.setText(line);
            tab.toolbarChoice.setContentDescription(line);
            Log.i("SidiPlayerChoice", "TOOLBAR_CHOICE key=" + record.key
                    + " line=" + (line.isEmpty() ? "(empty)" : line)
                    + " last=" + record.hasLastWatched()
                    + " notes=" + record.notesPlayerWins() + "/"
                    + record.notesTranslationWins() + "/" + record.notesEpisodeWins()
                    + " auto=" + record.autoPlayerLabel + "/" + record.autoTranslation
                    + "/s" + record.autoSeason + "e" + record.autoEpisode);
        }
        if (tab.favoriteButton != null) {
            tab.favoriteButton.setImageResource(R.drawable.ic_v2_heart);
            setShellChromeTint(tab.favoriteButton, record.favorite ? SH_HOT[0] : SH_INK);
            tab.favoriteButton.setContentDescription(record.favorite
                    ? "Убрать из «Хочу посмотреть»" : "Хочу посмотреть");
        }
        if (tab.adPickerButton != null && !adRemovalMode && !pendingPermanentAdRule) {
            tab.adPickerButton.setText(phonePortraitUi() ? "Реклама" : "Убрать рекламу");
        }
        if (tab.sleepTimerButton != null) {
            setShellChromeTint(tab.sleepTimerButton, sleepTimerEndsAt > 0L ? SH_HOT[0] : SH_INK);
        }
    }

    private void updateAdblockStatus() {
        // Счётчик фильтров намеренно не показывается в интерфейсе.
    }

    private void saveTabs() {
        List<String> keys = new ArrayList<>();
        for (BrowserTab tab : tabs) keys.add(tab.key);
        store.saveTabs(keys, activeTab == null ? "" : activeTab.key);
    }

    private boolean hasActivePlayerContext() {
        if (activeTab == null || activeTab.webView == null || activeTab.root == null) return false;
        String url = activeTab.webView.getUrl();
        return activeTab.root.isShown()
                && (activeTab.playerReady || activeTab.playerIsolated || isDirectPlayerPage(url));
    }

    private void onPlayerFullscreenChanged(boolean fullscreen) {
        embeddedFullScreen = fullscreen;
        BrowserTab tab = activeTab;
        if (tab != null) {
            tab.pointerInsidePlayer = false;
            tab.lastPointerAt = 0L;
        }
        Log.i("SidiInput", fullscreen
                ? "FULLSCREEN_ENTERED " + inputSnapshot()
                : "FULLSCREEN_EXITED " + inputSnapshot());
        if (tab != null && tab.webView != null) {
            // Never attach a touch-stealing native overlay on bm0 (13.12 regression).
            Log.i("SidiAdPicker", "PICKER_FULLSCREEN_OVERLAY disabled-13.13");
            handler.post(() -> {
                autoHideKnownAdPopups(tab.webView, "fullscreen-" + fullscreen);
                if (adRemovalMode) activateAdPickerRuntime(tab.webView, "fullscreen-" + fullscreen);
                if (!fullscreen) {
                    if (phonePlayerSurface()) {
                        try {
                            tab.webView.evaluateJavascript(
                                    "window.__sidiForceRelayout1413=true;", null);
                        } catch (Throwable ignored) {
                        }
                    }
                    injectPlayerSafeLayout(tab.webView);
                    restorePlayerViewport(tab.webView);
                }
                focusPlayerInput();
                focusPlayerFrame(tab.webView);
            });
        }
        if (!fullscreen && phoneUiRebuildPending) {
            phoneUiRebuildPending = false;
            handler.post(this::rebuildPhoneShell);
        }
        if (!fullscreen) handler.postDelayed(this::enableImmersiveMode, 120L);
    }

    private void enterNativeFullScreen(View view, WebChromeClient.CustomViewCallback callback,
                                       BrowserTab tab) {
        Log.i("SidiInput", "FULLSCREEN_ENTER_REQUEST " + inputSnapshot());
        if (playerHost == null) {
            if (callback != null) callback.onCustomViewHidden();
            return;
        }
        playerHost.show(view, callback);
    }

    private void exitNativeFullScreenFromWeb() {
        if (playerHost != null) playerHost.hideFromWebView();
    }

    // Common exit point used by Back, tab switches, timers and renderer recovery.
    private void exitEmbeddedFullScreen() {
        Log.i("SidiInput", "FULLSCREEN_EXIT_REQUEST " + inputSnapshot());
        if (playerHost != null) playerHost.hideFromApp();
        else embeddedFullScreen = false;
    }

    private void setWebCursorHidden(boolean hidden) {
        // 12.0: Chromium/Android own the system pointer. No cursor injection/hiding.
    }

    private void checkModernWebView() {
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.O) return;
        try {
            PackageInfo info = WebView.getCurrentWebViewPackage();
            if (info == null || info.versionName == null) return;
            String version = info.versionName.trim();
            int dot = version.indexOf('.');
            String majorText = dot > 0 ? version.substring(0, dot) : version;
            int major = Integer.parseInt(majorText);
            Log.i("SidiPlayer", "WebView provider=" + info.packageName + " version=" + version);
            if (major >= 120) return;
            new AlertDialog.Builder(this)
                    .setTitle("Нужно обновить Android System WebView")
                    .setMessage("Установлен WebView " + version
                            + ". Для стабильной работы плеера и fullscreen нужен WebView 120 или новее.")
                    .setPositiveButton("Открыть Google Play", (d, w) -> {
                        try {
                            startActivity(new Intent(Intent.ACTION_VIEW,
                                    Uri.parse("market://details?id=com.google.android.webview")));
                        } catch (Throwable ignored) {
                            try {
                                startActivity(new Intent(Intent.ACTION_VIEW, Uri.parse(
                                        "https://play.google.com/store/apps/details?id=com.google.android.webview")));
                            } catch (Throwable ignoredAgain) { }
                        }
                    })
                    .setNegativeButton("Продолжить", null)
                    .show();
        } catch (Throwable error) {
            Log.w("SidiPlayer", "WebView version check failed", error);
        }
    }

    private String sleepTimerSettingsLabel() {
        if (sleepTimerEndsAt <= 0L) return "Таймер сна";
        long remaining = Math.max(0L, sleepTimerEndsAt - SystemClock.elapsedRealtime());
        long minutes = Math.max(1L, (remaining + 59_999L) / 60_000L);
        return "Таймер сна: " + minutes + " мин";
    }

    private void openSleepTimerInSettings() {
        String focus = "timer:15";
        if (sleepTimerEndsAt > 0L && isSleepPreset(sleepTimerSetMinutes)) {
            focus = "timer:" + sleepTimerSetMinutes;
        }
        showSettingsDialog(3, focus, SYSTEM_PANEL_TIMER);
    }

    private void showSleepTimerDialog() {
        String[] choices = {"15 минут", "30 минут", "45 минут", "60 минут",
                "Указать время…", "Отключить таймер",
                "Сейчас: пауза WebView (по умолчанию при срабатывании)"};
        new AlertDialog.Builder(this)
                .setTitle("Таймер сна")
                .setItems(choices, (dialog, which) -> {
                    if (which == 0) setSleepTimerMinutes(15);
                    else if (which == 1) setSleepTimerMinutes(30);
                    else if (which == 2) setSleepTimerMinutes(45);
                    else if (which == 3) setSleepTimerMinutes(60);
                    else if (which == 4) showCustomSleepTimerDialog();
                    else if (which == 5) cancelSleepTimer(true);
                    else {
                        // Explicit: expire → pause WebView; also offer go-home now.
                        new AlertDialog.Builder(this)
                                .setTitle("Действие таймера")
                                .setMessage("По истечении: пауза WebView + тост.\nСейчас можно сразу вернуться на главную.")
                                .setPositiveButton("На главную", (d, w) -> {
                                    cancelSleepTimer(false);
                                    showSearch();
                                })
                                .setNegativeButton("Закрыть", null)
                                .show();
                    }
                })
                .setNegativeButton("Отмена", null)
                .show();
    }

    private void showCustomSleepTimerDialog() {
        EditText minutes = new EditText(this);
        minutes.setHint("Минуты");
        minutes.setInputType(android.text.InputType.TYPE_CLASS_NUMBER);
        minutes.setSingleLine(true);
        minutes.setPadding(dp(18), 0, dp(18), 0);
        FrameLayout box = new FrameLayout(this);
        box.setPadding(dp(24), dp(8), dp(24), 0);
        box.addView(minutes, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(48)));
        new AlertDialog.Builder(this)
                .setTitle("Указать таймер")
                .setView(box)
                .setNegativeButton("Отмена", null)
                .setPositiveButton("Запустить", (dialog, which) -> {
                    try {
                        int value = Integer.parseInt(minutes.getText().toString().trim());
                        if (value < 1 || value > 1440) throw new IllegalArgumentException();
                        setSleepTimerMinutes(value);
                    } catch (Throwable error) {
                        toast("Введите число от 1 до 1440 минут");
                    }
                })
                .show();
    }

    private void setSleepTimerMinutes(int minutes) {
        sleepTimerSetMinutes = minutes;
        sleepTimerEndsAt = SystemClock.elapsedRealtime() + minutes * 60_000L;
        sleepTimerWarningShown = false;
        handler.removeCallbacks(sleepTimerTicker);
        handler.post(sleepTimerTicker);
        toast("Таймер сна: " + minutes + " мин");
    }

    private void cancelSleepTimer(boolean notify) {
        sleepTimerEndsAt = 0L;
        sleepTimerWarningShown = false;
        handler.removeCallbacks(sleepTimerTicker);
        if (notify) toast("Таймер отключён");
    }

    private void showSleepTimerWarning() {
        if (isFinishing() || !foreground) return;
        new AlertDialog.Builder(this)
                .setTitle("Таймер сна")
                .setMessage("Воспроизведение остановится через минуту.")
                .setPositiveButton("Продолжить просмотр", (dialog, which) -> cancelSleepTimer(false))
                .setNegativeButton("Остановить сейчас", (dialog, which) -> expireSleepTimer())
                .show();
    }

    /**
     * Default on expiry: pause the active player WebView (keeps the session tab open).
     * Does not navigate home — user can resume from the same tab after waking.
     */
    private void expireSleepTimer() {
        if (sleepTimerEndsAt <= 0L) return;
        sleepTimerEndsAt = 0L;
        sleepTimerWarningShown = false;
        handler.removeCallbacks(sleepTimerTicker);
        BrowserTab tab = activeTab;
        if (tab != null) capturePlayerState(tab);
        WebView web = tab == null ? null : tab.webView;
        if (web != null) {
            try { web.onPause(); } catch (Throwable ignored) { }
        }
        handler.postDelayed(() -> {
            if (embeddedFullScreen) exitEmbeddedFullScreen();
            toast("Таймер сна поставил воспроизведение на паузу");
        }, 250L);
    }

    private void showPlayerProblemDialog() {
        String[] issues = {"Не загружается плеер", "Не работает Play/Pause",
                "Нет звука", "Не открывается полный экран", "Другая проблема"};
        new AlertDialog.Builder(this)
                .setTitle("Проблема с плеером")
                .setSingleChoiceItems(issues, -1, (dialog, which) -> {
                    dialog.dismiss();
                    collectPlayerProblemReport(issues[which]);
                })
                .setNegativeButton("Отмена", null)
                .show();
    }

    private void collectPlayerProblemReport(String issue) {
        BrowserTab tab = activeTab;
        MovieRecord record = tab == null ? null : store.get(tab.key);
        String url = tab == null || tab.webView == null ? "" : tab.webView.getUrl();
        String context = "ISSUE=" + issue + "\n"
                + "FULLSCREEN=" + embeddedFullScreen + "\n"
                + "URL=" + (url == null ? "" : url) + "\n"
                + "MOVIE=" + (record == null ? "" : record.title) + "\n"
                + "PLAYER_URL=" + (record == null ? "" : playerUrlFor(record)) + "\n"
                + "RECENT_MEDIA_COMMANDS:\n" + PlayerMediaController.recentCommands();
        Log.e("SidiPlayerReport", context.replace('\n', ' '));
        toast("Собираю отчёт о плеере…");
        DiagnosticsManager.collectAndServe(this, context, new DiagnosticsManager.Callback() {
            @Override
            public void onSuccess(DiagnosticsManager.Result result) {
                if (isFinishing() || (Build.VERSION.SDK_INT >= 17 && isDestroyed())) {
                    result.stop();
                    return;
                }
                if (activeDiagnosticsResult != null) activeDiagnosticsResult.stop();
                activeDiagnosticsResult = result;
                showDiagnosticsDownloadDialog(result);
            }

            @Override
            public void onError(String message, Throwable error) {
                if (isFinishing() || (Build.VERSION.SDK_INT >= 17 && isDestroyed())) return;
                Log.e("SidiDiagnostics", message, error);
                toast("Не удалось собрать отчёт");
            }
        });
    }

    private void dismissKeyboard() {
        try {
            View focused = getCurrentFocus();
            if (focused == null) focused = queryInput;
            InputMethodManager input = (InputMethodManager) getSystemService(Context.INPUT_METHOD_SERVICE);
            if (input != null && focused != null) input.hideSoftInputFromWindow(focused.getWindowToken(), 0);
            if (queryInput != null) queryInput.clearFocus();
            getWindow().setSoftInputMode(WindowManager.LayoutParams.SOFT_INPUT_STATE_ALWAYS_HIDDEN);
        } catch (Throwable ignored) {
        }
    }

    private String canonicalKinopoiskUrl(String source) {
        Uri uri = Uri.parse(source.trim());
        String host = uri.getHost();
        if (host == null || !(host.equalsIgnoreCase("kinopoisk.ru") || host.equalsIgnoreCase("www.kinopoisk.ru"))) {
            throw new IllegalArgumentException("Это не поддерживаемая ссылка");
        }
        String path = uri.getPath();
        if (path == null || !(path.matches("/(film|series)/\\d+/?"))) {
            throw new IllegalArgumentException("Нужна ссылка вида /film/123/ или /series/123/");
        }
        if (!path.endsWith("/")) path += "/";
        return "https://www.kinopoisk.ru" + path;
    }

    private boolean looksLikeKinopoiskUrl(String value) {
        if (value == null) return false;
        String s = value.toLowerCase(Locale.US).trim();
        return s.contains("kinopoisk.ru/film/") || s.contains("kinopoisk.ru/series/");
    }

    private String extractFallbackTitle(String url) {
        try {
            List<String> parts = Uri.parse(url).getPathSegments();
            if (parts.size() >= 2) return ("series".equals(parts.get(0)) ? "Сериал " : "Фильм ") + parts.get(1);
        } catch (Exception ignored) {
        }
        return "Видео";
    }

    private void loadImage(String rawUrl, String sourceUrl, ImageView target) {
        String id = extractNumericId(sourceUrl);
        String normalized = normalizeImageUrl(rawUrl);
        String cacheKey = normalized.isEmpty() ? (id.isEmpty() ? sourceUrl : "poster:" + id) : normalized;
        Bitmap cached = cacheKey == null ? null : imageCache.get(cacheKey);
        if (cached != null && !cached.isRecycled()) {
            target.setImageBitmap(cached);
            return;
        }
        imagePool.execute(() -> {
            Bitmap bitmap = normalized.isEmpty() ? null : downloadBitmap(normalized);

            // Fallback when the search page did not expose the poster URL.
            if (bitmap == null && !id.isEmpty()) {
                bitmap = downloadBitmap("https://st.kp.yandex.net/images/film_big/" + id + ".jpg");
            }

            if (bitmap != null) {
                long fingerprint = bitmapFingerprint(bitmap);
                String owner = posterFingerprintOwners.putIfAbsent(fingerprint, id.isEmpty() ? normalized : id);
                String currentOwner = id.isEmpty() ? normalized : id;
                if (owner != null && !owner.equals(currentOwner)) {
                    bitmap.recycle();
                    bitmap = null;
                }
            }

            Bitmap ready = bitmap;
            if (ready != null) {
                if (cacheKey != null && !cacheKey.isEmpty()) imageCache.put(cacheKey, ready);
                handler.post(() -> target.setImageBitmap(ready));
            }
        });
    }

    private long bitmapFingerprint(Bitmap bitmap) {
        if (bitmap == null) return 0;
        int w = Math.max(1, bitmap.getWidth());
        int h = Math.max(1, bitmap.getHeight());
        long hash = 1469598103934665603L ^ w ^ ((long) h << 32);
        for (int y = 1; y <= 5; y++) {
            for (int x = 1; x <= 5; x++) {
                int px = Math.min(w - 1, (w * x) / 6);
                int py = Math.min(h - 1, (h * y) / 6);
                hash ^= bitmap.getPixel(px, py);
                hash *= 1099511628211L;
            }
        }
        return hash;
    }

    private Bitmap downloadBitmap(String url) {
        HttpURLConnection connection = null;
        try {
            connection = (HttpURLConnection) new URL(url).openConnection();
            connection.setConnectTimeout(9000);
            connection.setReadTimeout(12000);
            connection.setRequestProperty("User-Agent", "Mozilla/5.0 (Linux; Android 13; Mobile) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0 Mobile Safari/537.36");
            connection.setRequestProperty("Referer", "https://www.kinopoisk.ru/");
            connection.setRequestProperty("Accept", "image/webp,image/apng,image/*,*/*;q=0.8");
            String cookies = CookieManager.getInstance().getCookie(url);
            if (cookies != null && !cookies.isEmpty()) connection.setRequestProperty("Cookie", cookies);
            connection.setInstanceFollowRedirects(true);
            int code = connection.getResponseCode();
            if (code < 200 || code >= 300) return null;
            try (InputStream in = connection.getInputStream()) {
                return BitmapFactory.decodeStream(in);
            }
        } catch (Exception ignored) {
            return null;
        } finally {
            if (connection != null) connection.disconnect();
        }
    }

    private String normalizeImageUrl(String rawUrl) {
        if (rawUrl == null) return "";
        String value = rawUrl.trim().replace("&amp;", "&");
        int comma = value.indexOf(',');
        if (comma > 0) value = value.substring(0, comma);
        value = value.trim().split("\\s+")[0];
        if (value.startsWith("//")) value = "https:" + value;
        if (value.startsWith("data:") || value.startsWith("blob:")) return "";
        return value.startsWith("http://") || value.startsWith("https://") ? value : "";
    }

    private String extractNumericId(String value) {
        if (value == null) return "";
        java.util.regex.Matcher matcher = java.util.regex.Pattern.compile("(?:iphone360_|/film/|/series/)(\\d{2,10})").matcher(value);
        return matcher.find() ? matcher.group(1) : "";
    }

    private static String watchQueryId(Uri uri) {
        if (uri == null) return "";
        try {
            String id = uri.getQueryParameter("id");
            if (id != null && id.matches("\\d{2,10}")) return id;
        } catch (Throwable ignored) {
        }
        return "";
    }

    private TextView text(String value, int sp, int color) {
        TextView t = new TextView(this);
        t.setText(value);
        t.setTextSize(scaledSp(sp));
        t.setTextColor(color);
        t.setGravity(Gravity.CENTER_VERTICAL);
        return t;
    }

    private boolean phonePlayerSurface() {
        try {
            PackageManager pm = getPackageManager();
            if (pm.hasSystemFeature(PackageManager.FEATURE_LEANBACK)) return false;
            int uiType = getResources().getConfiguration().uiMode & Configuration.UI_MODE_TYPE_MASK;
            if (uiType == Configuration.UI_MODE_TYPE_TELEVISION) return false;
            int size = getResources().getConfiguration().screenLayout
                    & Configuration.SCREENLAYOUT_SIZE_MASK;
            if (size != Configuration.SCREENLAYOUT_SIZE_SMALL
                    && size != Configuration.SCREENLAYOUT_SIZE_NORMAL) {
                return false;
            }
            return pm.hasSystemFeature(PackageManager.FEATURE_TOUCHSCREEN);
        } catch (Throwable ignored) {
            return false;
        }
    }

    /** Пересобрать мобильную оболочку под новую ориентацию, не перезагружая плеер. */
    private void rebuildPhoneShell() {
        if (!phonePlayerSurface()) return;
        String query = queryInput != null && queryInput.getText() != null
                ? queryInput.getText().toString() : "";
        boolean settingsOpen = settingsOverlay != null;
        int settingsCat = settingsCategory;
        int settingsPanel = settingsSystemPanel;
        boolean recentsOpen = recentsOverlay != null;
        BrowserTab showing = activeTab;
        String section = homeSection;
        Log.i("SidiPlayer", "PHONE_UI_REBUILD orientation="
                + getResources().getConfiguration().orientation
                + " player=" + (showing != null)
                + " settings=" + settingsOpen);

        dismissRecentsPage();
        dismissSettingsOverlay();
        if (searchWebView != null) {
            ViewGroup searchParent = (ViewGroup) searchWebView.getParent();
            if (searchParent != null) searchParent.removeView(searchWebView);
        }
        if (searchScroll != null) {
            ViewGroup scrollParent = (ViewGroup) searchScroll.getParent();
            if (scrollParent != null) scrollParent.removeView(searchScroll);
        }
        for (BrowserTab tab : tabs) tab.releaseChrome();

        buildUi();
        homeSection = section == null || section.isEmpty() ? HOME_SECTION_SEARCH : section;
        if (queryInput != null && query.length() > 0) queryInput.setText(query);
        if (showing != null) showTab(showing);
        else showSearch();
        if (activeSearchQuery != null && !activeSearchQuery.isEmpty() && searchWebView != null
                && resultsList != null) {
            extractSearchResults(searchGeneration, 0);
        }
        if (recentsOpen) showRecentsPage();
        if (settingsOpen) showSettingsDialog(settingsCat, null, settingsPanel);
        if (showing != null && showing.webView != null && !embeddedFullScreen) {
            final WebView web = showing.webView;
            try {
                web.evaluateJavascript("window.__sidiForceRelayout1413=true;", null);
            } catch (Throwable ignored) {
            }
            handler.post(() -> injectPlayerSafeLayout(web));
            handler.postDelayed(() -> injectPlayerSafeLayout(web), 280L);
        }
    }

    @Override
    public void onConfigurationChanged(Configuration newConfig) {
        super.onConfigurationChanged(newConfig);
        compact = phonePlayerSurface() || newConfig.screenWidthDp < 600;
        gridColumns = compact ? 2 : Math.max(4, Math.min(6, newConfig.screenWidthDp / 210));
        Log.i("SidiPlayer", "CONFIG_CHANGE phone=" + phonePlayerSurface()
                + " wDp=" + newConfig.screenWidthDp
                + " hDp=" + newConfig.screenHeightDp
                + " fullscreen=" + embeddedFullScreen);
        if (phonePlayerSurface() && newConfig.orientation != phoneBuiltOrientation) {
            if (embeddedFullScreen) phoneUiRebuildPending = true;
            else rebuildPhoneShell();
        }
        if (phonePlayerSurface() && !embeddedFullScreen
                && activeTab != null && activeTab.webView != null) {
            final WebView web = activeTab.webView;
            try {
                web.evaluateJavascript("window.__sidiForceRelayout1413=true;", null);
            } catch (Throwable ignored) {
            }
            handler.post(() -> injectPlayerSafeLayout(web));
            handler.postDelayed(() -> injectPlayerSafeLayout(web), 280L);
        }
        handler.postDelayed(this::enableImmersiveMode, 120L);
    }

    private void enableImmersiveMode() {
        if (getResources().getConfiguration().screenWidthDp < 600) return;
        try {
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                android.view.WindowInsetsController controller = getWindow().getInsetsController();
                if (controller != null) {
                    controller.hide(WindowInsets.Type.statusBars() | WindowInsets.Type.navigationBars());
                    controller.setSystemBarsBehavior(
                            android.view.WindowInsetsController.BEHAVIOR_SHOW_TRANSIENT_BARS_BY_SWIPE);
                }
            } else {
                getWindow().getDecorView().setSystemUiVisibility(
                        View.SYSTEM_UI_FLAG_IMMERSIVE_STICKY |
                                View.SYSTEM_UI_FLAG_FULLSCREEN |
                                View.SYSTEM_UI_FLAG_HIDE_NAVIGATION |
                                View.SYSTEM_UI_FLAG_LAYOUT_FULLSCREEN |
                                View.SYSTEM_UI_FLAG_LAYOUT_HIDE_NAVIGATION |
                                View.SYSTEM_UI_FLAG_LAYOUT_STABLE);
            }
        } catch (Throwable ignored) {
        }
    }

    @Override
    public void onWindowFocusChanged(boolean hasFocus) {
        super.onWindowFocusChanged(hasFocus);
        windowFocused = hasFocus;
        Log.i("SidiInput", "WINDOW_FOCUS hasFocus=" + hasFocus + " " + inputSnapshot());
        if (hasFocus) {
            handler.postDelayed(this::enableImmersiveMode, 180L);
            // DOM polling стартует только после стабилизации окна.
            handler.postDelayed(this::startForegroundWorkIfReady, 220L);
        } else {
            stopForegroundPollingOnly();
        }
    }

    private void startForegroundWorkIfReady() {
        if (!foreground || !windowFocused || !hasWindowFocus()) return;
        if (foregroundWorkStarted) return;
        foregroundWorkStarted = true;
        handler.removeCallbacks(playerStateTicker);
        handler.removeCallbacks(playerControlsTicker);
        handler.postDelayed(playerStateTicker, 800L);
        // Меню озвучки/сезона/серии читаются после загрузки страницы и после выбора.
        // Постоянный DOM polling больше не запускаем: он не нужен для playback и
        // раньше совпадал по времени с input/focus transitions.
    }

    private void stopForegroundPollingOnly() {
        foregroundWorkStarted = false;
        handler.removeCallbacks(playerStateTicker);
        handler.removeCallbacks(playerControlsTicker);
    }


    private String playerMetaLine(MovieRecord record) {
        if (record == null) return "";
        StringBuilder sb = new StringBuilder();
        if (record.year != null && !record.year.isEmpty()) sb.append(record.year);
        if (sb.length() > 0) sb.append("  ·  ");
        sb.append(isSeries(record) ? "Сериал" : "Фильм");
        return sb.toString();
    }

    private ImageButton chromeIconButton(int drawableRes) {
        ImageButton button = new ImageButton(this);
        button.setImageResource(drawableRes);
        button.setScaleType(ImageView.ScaleType.CENTER_INSIDE);
        button.setPadding(btn(18), btn(18), btn(18), btn(18));
        button.setTag(SH_INK);
        button.setFocusable(true);
        button.setClickable(true);
        restyleShellChromeButton(button, false);
        button.setOnFocusChangeListener((v, focused) -> restyleShellChromeButton(button, true));
        return button;
    }

    private void setShellChromeTint(ImageButton button, int color) {
        if (button == null) return;
        button.setTag(color);
        restyleShellChromeButton(button, false);
    }

    private void restyleShellChromeButton(ImageButton button, boolean animate) {
        boolean focused = button.isFocused();
        paint(button, focused
                ? new ShellUi.Surface().radius(-1f).fill(SH_ON).ring(0f, u(6), SH_RING)
                : shGlass(-1f));
        Object tag = button.getTag();
        int idle = tag instanceof Integer ? (Integer) tag : SH_INK;
        button.setColorFilter(focused ? SH_ON_INK : idle, PorterDuff.Mode.SRC_IN);
        if (!animate) return;
        button.animate().cancel();
        float to = focused ? 1.06f : 1f;
        button.animate().scaleX(to).scaleY(to).setDuration(animMs(160))
                .setUpdateListener(a -> invalidateShell()).start();
        invalidateShell();
    }

    private Button shellHotButton(String label) {
        Button button = new Button(this);
        button.setText(label);
        button.setAllCaps(false);
        button.setTextColor(Color.WHITE);
        button.setTextSize(TypedValue.COMPLEX_UNIT_PX, textPx(22));
        button.setTypeface(ShellUi.font(this, ShellUi.INTER, 700, 22));
        button.setIncludeFontPadding(false);
        button.setGravity(Gravity.CENTER);
        button.setPadding(btn(26), 0, btn(26), 0);
        button.setMinHeight(0);
        button.setMinimumHeight(0);
        button.setMinWidth(0);
        button.setMinimumWidth(0);
        paint(button, shHot(-1f));
        button.setFocusable(true);
        button.setClickable(true);
        button.setOnFocusChangeListener((v, focused) -> {
            ShellUi.Surface bg = shHot(-1f);
            if (focused) {
                bg.ring(0f, u(5), ShellUi.alpha(0xFFFFFF, 0.85f))
                        .glow(ShellUi.alpha(SH_HOT[0], 0.55f), u(40), u(12));
            }
            paint(button, bg);
            button.animate().cancel();
            float to = focused ? 1.04f : 1f;
            button.animate().scaleX(to).scaleY(to).setDuration(animMs(160))
                    .setUpdateListener(a -> invalidateShell()).start();
            invalidateShell();
        });
        return button;
    }

    private int chromePx() {
        return btn(64);
    }

    private LinearLayout.LayoutParams chromeIconParams(int leftMargin) {
        int size = phonePlayerSurface() ? btn(48) : btn(64);
        LinearLayout.LayoutParams p = new LinearLayout.LayoutParams(size, size);
        if (leftMargin > 0) p.setMargins(leftMargin, 0, 0, 0);
        p.gravity = Gravity.CENTER_VERTICAL;
        return p;
    }

    private ImageButton imageButton(int drawableRes, boolean primary) {
        ImageButton button = new ImageButton(this);
        button.setImageResource(drawableRes);
        button.setColorFilter(primary ? Color.WHITE : dimText());
        button.setScaleType(ImageView.ScaleType.CENTER_INSIDE);
        button.setPadding(dp(8), dp(8), dp(8), dp(8));
        paint(button, primary ? rounded(ACCENT, POSTER_CORNER_DP) : rounded(Color.TRANSPARENT, POSTER_CORNER_DP));
        button.setFocusable(true);
        button.setClickable(true);
        button.setOnFocusChangeListener((v, focused) -> {
            if (primary) {
                paint(button, rounded(focused ? Color.rgb(0x3A, 0xB0, 0xFF) : ACCENT, POSTER_CORNER_DP));
            } else {
                button.setColorFilter(focused ? TEXT : dimText());
            }
            applySoftFocus(button, focused, 1.06f);
        });
        return button;
    }

    private Button playerControlButton(String label) {
        Button button = new Button(this);
        button.setText(label);
        button.setAllCaps(false);
        button.setSingleLine(true);
        button.setEllipsize(TextUtils.TruncateAt.END);
        button.setTextColor(SH_INK);
        button.setTextSize(TypedValue.COMPLEX_UNIT_PX, textPx(20));
        button.setTypeface(ShellUi.font(this, ShellUi.INTER, 600, 20));
        button.setIncludeFontPadding(false);
        button.setGravity(Gravity.CENTER);
        button.setPadding(btn(22), 0, btn(22), 0);
        button.setMinHeight(0);
        button.setMinimumHeight(0);
        button.setMinWidth(0);
        button.setMinimumWidth(0);
        paint(button, shGlass(-1f));
        button.setFocusable(true);
        button.setClickable(true);
        button.setOnFocusChangeListener((v, focused) -> {
            paint(button, focused
                    ? new ShellUi.Surface().radius(-1f).fill(SH_ON).ring(0f, u(5), SH_RING)
                    : shGlass(-1f));
            button.setTextColor(focused ? SH_ON_INK : SH_INK);
            invalidateShell();
        });
        button.setVisibility(View.GONE);
        return button;
    }

    private Button actionButton(String label, int drawableRes) {
        Button button = baseButton(label, PANEL_2);
        button.setTextSize(compact ? 12 : 13);
        button.setTextColor(TEXT);
        button.setGravity(Gravity.CENTER);
        button.setPadding(dp(compact ? 10 : 13), 0, dp(compact ? 10 : 13), 0);
        button.setCompoundDrawablesWithIntrinsicBounds(drawableRes, 0, 0, 0);
        button.setCompoundDrawablePadding(label == null || label.isEmpty() ? 0 : dp(7));
        button.setBackground(roundedStroke(PANEL_2, BORDER, 12, 1));
        button.setOnFocusChangeListener((v, focused) -> button.setBackground(roundedStroke(
                focused ? FOCUS_BG : PANEL_2,
                focused ? ACCENT : BORDER, 12, focused ? 2 : 1)));
        return button;
    }

    private Button accentButton(String value) {
        Button b = baseButton(value, ACCENT);
        b.setTypeface(Typeface.create("sans-serif-medium", Typeface.NORMAL));
        b.setTextColor(Color.WHITE);
        b.setTextSize(15);
        b.setOnFocusChangeListener((v, focused) -> {
            paint(b, rounded(focused ? Color.rgb(0x3A, 0xB0, 0xFF) : ACCENT, POSTER_CORNER_DP));
            applySoftFocus(b, focused, 1.03f);
        });
        return b;
    }

    private Button smallButton(String value) {
        Button b = baseButton(value, playerSquareColor());
        b.setTextSize(compact ? 13 : 15);
        b.setTextColor(TEXT);
        b.setPadding(dp(14), 0, dp(14), 0);
        paint(b, rounded(playerSquareColor(), POSTER_CORNER_DP));
        b.setOnFocusChangeListener((v, focused) -> {
            paint(b, rounded(playerSquareColor(), POSTER_CORNER_DP));
            applySoftFocus(b, focused, 1.04f);
        });
        return b;
    }

    private Button tabButton(String value, boolean selected) {
        Button b = baseButton(value, selected ? FOCUS_BG : PANEL_2);
        b.setTextColor(selected ? TEXT : MUTED);
        b.setTextSize(compact ? 11 : 12);
        b.setPadding(dp(13), 0, dp(13), 0);
        b.setBackground(roundedStroke(selected ? FOCUS_BG : PANEL_2, selected ? ACCENT_DARK : BORDER, 18, 1));
        b.setOnFocusChangeListener((v, focused) -> b.setBackground(roundedStroke(
                focused ? FOCUS_BG : (selected ? FOCUS_BG : PANEL_2),
                focused ? ACCENT : (selected ? ACCENT_DARK : BORDER), 18, focused ? 2 : 1)));
        return b;
    }

    private View navTile(String icon, String label, boolean selected, View.OnClickListener listener) {
        LinearLayout tile = new LinearLayout(this);
        tile.setOrientation(LinearLayout.VERTICAL);
        tile.setGravity(Gravity.CENTER);
        tile.setFocusable(true);
        tile.setClickable(true);
        tile.setOnClickListener(listener);
        tile.setPadding(dp(4), dp(6), dp(4), dp(6));
        tile.setBackground(rounded(selected ? Color.rgb(48, 24, 15) : Color.TRANSPARENT, 14));
        TextView i = text(icon, 22, selected ? ACCENT : Color.rgb(132, 135, 143));
        i.setGravity(Gravity.CENTER);
        tile.addView(i, new LinearLayout.LayoutParams(dp(46), dp(28)));
        TextView l = text(label, 9, selected ? Color.rgb(255, 162, 112) : Color.rgb(126, 129, 137));
        l.setGravity(Gravity.CENTER);
        tile.addView(l, new LinearLayout.LayoutParams(dp(64), dp(18)));
        tile.setOnFocusChangeListener((v, focused) -> tile.setBackground(rounded(focused ? Color.rgb(55, 29, 19) : (selected ? Color.rgb(48, 24, 15) : Color.TRANSPARENT), 14)));
        LinearLayout.LayoutParams p = new LinearLayout.LayoutParams(dp(68), dp(62));
        p.setMargins(0, 0, 0, dp(8));
        tile.setLayoutParams(p);
        return tile;
    }

    private View bottomNavTile(String icon, String label, boolean selected, View.OnClickListener listener) {
        LinearLayout tile = new LinearLayout(this);
        tile.setOrientation(LinearLayout.VERTICAL);
        tile.setGravity(Gravity.CENTER);
        tile.setFocusable(true);
        tile.setClickable(true);
        tile.setOnClickListener(listener);
        TextView i = text(icon, 20, selected ? ACCENT : Color.rgb(126, 129, 137));
        i.setGravity(Gravity.CENTER);
        tile.addView(i, new LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, dp(28)));
        TextView l = text(label, 9, selected ? Color.rgb(255, 155, 105) : Color.rgb(126, 129, 137));
        l.setGravity(Gravity.CENTER);
        tile.addView(l, new LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, dp(18)));
        return tile;
    }

    private Button topNavButton(String value, boolean selected) {
        Button b = baseButton(value, Color.TRANSPARENT);
        b.setTextSize(12);
        b.setTextColor(selected ? Color.rgb(255, 151, 96) : Color.rgb(150, 153, 161));
        b.setPadding(dp(14), 0, dp(14), 0);
        b.setBackground(rounded(selected ? Color.rgb(38, 22, 16) : Color.TRANSPARENT, 12));
        return b;
    }

    private Button iconButton(String value) {
        Button b = baseButton(value, PANEL_2);
        b.setTextSize(compact ? 17 : 18);
        b.setPadding(0, 0, 0, 0);
        b.setBackground(roundedStroke(PANEL_2, BORDER, 12, 1));
        b.setOnFocusChangeListener((v, focused) -> b.setBackground(roundedStroke(
                focused ? FOCUS_BG : PANEL_2,
                focused ? ACCENT : BORDER, 12, focused ? 2 : 1)));
        return b;
    }

    private Button baseButton(String value, int color) {
        Button b = new Button(this);
        b.setText(value);
        b.setTextColor(color == ACCENT ? Color.WHITE : TEXT);
        b.setTextSize(compact ? 14 : 16);
        b.setAllCaps(false);
        b.setFocusable(true);
        b.setMinWidth(0);
        b.setMinHeight(0);
        b.setMinimumHeight(0);
        b.setTypeface(uiLight());
        paint(b, rounded(color, POSTER_CORNER_DP));
        return b;
    }

    private static final int POSTER_CORNER_DP = 8;

    private int surface() {
        return lightTheme ? PANEL : Color.rgb(0x16, 0x18, 0x1E);
    }

    private int dimText() {
        return lightTheme ? Color.rgb(96, 112, 130) : Color.rgb(0x6B, 0x72, 0x7E);
    }

    private int focusRingColor() {
        return lightTheme ? Color.argb(210, 17, 31, 48) : Color.argb(230, 255, 255, 255);
    }

    private int playerSquareColor() {
        return lightTheme ? PANEL_2 : Color.rgb(0x1A, 0x1C, 0x22);
    }

    private void ensureNoSystemFocus(View view) {
        if (view != null && Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
            view.setDefaultFocusHighlightEnabled(false);
        }
    }

    private void paint(View view, Drawable drawable) {
        if (view == null) return;
        view.setBackground(drawable);
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.LOLLIPOP) {
            view.setBackgroundTintList(null);
            view.setStateListAnimator(null);
        }
        ensureNoSystemFocus(view);
    }

    private void setFocusRing(View view, boolean focused) {
        if (view == null || Build.VERSION.SDK_INT < Build.VERSION_CODES.M) return;
        if (!focused) {
            view.setForeground(null);
            return;
        }
        GradientDrawable ring = new GradientDrawable();
        ring.setColor(Color.TRANSPARENT);
        ring.setCornerRadius(dp(POSTER_CORNER_DP));
        ring.setStroke(Math.max(1, dp(1)), focusRingColor());
        view.setForeground(ring);
    }

    private void applySoftFocus(View view, boolean focused, float scale) {
        if (view == null) return;
        ensureNoSystemFocus(view);
        float to = focused ? scale : 1f;
        view.animate().cancel();
        view.animate().scaleX(to).scaleY(to).setDuration(animMs(160)).start();
        setFocusRing(view, focused);
    }

    private void clearFieldChrome(EditText field) {
        if (field == null) return;
        field.setBackground(new ColorDrawable(Color.TRANSPARENT));
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.LOLLIPOP) {
            field.setBackgroundTintList(android.content.res.ColorStateList.valueOf(Color.TRANSPARENT));
        }
        ensureNoSystemFocus(field);
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
            GradientDrawable cursor = new GradientDrawable();
            cursor.setColor(ACCENT);
            cursor.setSize(Math.max(2, dp(1)), dp(18));
            field.setTextCursorDrawable(cursor);
        }
    }

    private GradientDrawable gradient(int startColor, int endColor, int radiusDp) {
        GradientDrawable d = new GradientDrawable(GradientDrawable.Orientation.TL_BR,
                new int[]{startColor, endColor});
        d.setCornerRadius(dp(radiusDp));
        return d;
    }

    private GradientDrawable roundedStroke(int color, int strokeColor, int radiusDp, int strokeDp) {
        GradientDrawable d = rounded(color, radiusDp);
        d.setStroke(dp(strokeDp), strokeColor);
        return d;
    }

    private GradientDrawable rounded(int color, int radiusDp) {
        GradientDrawable d = new GradientDrawable();
        d.setColor(color);
        d.setCornerRadius(dp(radiusDp));
        return d;
    }

    private int dp(int value) {
        return Math.round(value * getResources().getDisplayMetrics().density);
    }

    private String shortTitle(String value) {
        String s = value == null || value.trim().isEmpty() ? "Видео" : value.trim();
        int limit = compact ? 18 : 25;
        return s.length() <= limit ? s : s.substring(0, limit - 1) + "…";
    }

    private int parsePositiveInt(String value) {
        try {
            return Math.max(0, Integer.parseInt(value.trim()));
        } catch (Exception e) {
            return 0;
        }
    }

    private void toast(String value) {
        Toast.makeText(this, value, Toast.LENGTH_SHORT).show();
    }

    private static WebResourceResponse emptyResponse() {
        return new WebResourceResponse("text/plain", "utf-8", new ByteArrayInputStream(new byte[0]));
    }

    @Override
    protected void onActivityResult(int requestCode, int resultCode, Intent data) {
        IntentResult scanResult = IntentIntegrator.parseActivityResult(requestCode, resultCode, data);
        if (scanResult != null) {
            String contents = scanResult.getContents();
            if (contents == null || contents.trim().isEmpty()) {
                toast("Сканирование отменено");
            } else {
                importFromInput(contents, null);
            }
            return;
        }
        super.onActivityResult(requestCode, resultCode, data);
    }

    @Override
    public void onBackPressed() {
        if (settingsOverlay != null) {
            if (!collapseSystemPanel()) closeSettings();
            return;
        }
        if (recentsOverlay != null) {
            closeRecentsPage(true);
            return;
        }
        if (embeddedFullScreen) {
            exitEmbeddedFullScreen();
            return;
        }
        if (activeTab != null) {
            if (activeTab.webView != null && activeTab.webView.canGoBack()) activeTab.webView.goBack();
            else showSearch();
            return;
        }
        super.onBackPressed();
    }

    private Typeface uiLight() {
        Typeface light = Typeface.create("sans-serif-light", Typeface.NORMAL);
        return light != null ? light : Typeface.SANS_SERIF;
    }

    @Override
    protected void onResume() {
        super.onResume();
        foreground = true;
        windowFocused = hasWindowFocus();
        UpdateManager.resumePendingInstall(this);
        // Возобновляем движок только для активной вкладки. Остальные WebView остаются
        // на паузе, пока их не покажут.
        if (activeTab != null && activeTab.webView != null) {
            try {
                activeTab.webView.onResume();
                activeTab.webView.resumeTimers();
            } catch (Throwable ignored) {
            }
        }
        handler.postDelayed(this::startForegroundWorkIfReady, 220L);
        // Таймер сна привязан к абсолютному времени (elapsedRealtime), поэтому после
        // возврата из фона тик сразу пересчитает остаток и при необходимости сработает.
        if (sleepTimerEndsAt > 0L) {
            handler.removeCallbacks(sleepTimerTicker);
            handler.post(sleepTimerTicker);
        }
    }

    @Override
    protected void onPause() {
        foreground = false;
        windowFocused = false;
        stopForegroundPollingOnly();
        if (activeTab != null) {
            capturePlayerState(activeTab);
            commitLastWatched(activeTab);
        }
        saveTabs();
        CookieManager.getInstance().flush();
        // Иначе видео/звук продолжают проигрываться за кадром после HOME, а
        // playerStateTicker вхолостую гоняет evaluateJavascript в фоне.
        handler.removeCallbacks(playerStateTicker);
        handler.removeCallbacks(playerControlsTicker);
        // Таймер сна тоже снимаем: его тик показывает AlertDialog, а из фоновой
        // активности это ловит BadTokenException. Остаток восстановится в onResume.
        handler.removeCallbacks(sleepTimerTicker);
        // resumeTimers() глобален для процесса, поэтому паузим таймеры только когда
        // приложение реально уходит в фон, а не при простом showTab.
        if (activeTab != null && activeTab.webView != null) {
            try {
                activeTab.webView.onPause();
                activeTab.webView.pauseTimers();
            } catch (Throwable ignored) {
            }
        }
        super.onPause();
    }

    private void installInputDiagnostics() {
        final View decor = getWindow().getDecorView();
        ViewTreeObserver observer = decor.getViewTreeObserver();
        inputFocusListener = (oldFocus, newFocus) -> Log.i("SidiInput",
                "FOCUS_CHANGE old=" + describeView(oldFocus)
                        + " new=" + describeView(newFocus)
                        + " " + inputSnapshot());
        inputTouchModeListener = inTouchMode -> Log.i("SidiInput",
                "TOUCH_MODE changed=" + inTouchMode + " " + inputSnapshot());
        try {
            observer.addOnGlobalFocusChangeListener(inputFocusListener);
            observer.addOnTouchModeChangeListener(inputTouchModeListener);
        } catch (Throwable error) {
            Log.w("SidiInput", "cannot install focus/touch-mode diagnostics", error);
        }
        Log.i("SidiInput", "DIAGNOSTICS_INSTALLED " + inputSnapshot());
    }

    private void removeInputDiagnostics() {
        try {
            View decor = getWindow().getDecorView();
            ViewTreeObserver observer = decor.getViewTreeObserver();
            if (observer.isAlive()) {
                if (inputFocusListener != null) observer.removeOnGlobalFocusChangeListener(inputFocusListener);
                if (inputTouchModeListener != null) observer.removeOnTouchModeChangeListener(inputTouchModeListener);
            }
        } catch (Throwable ignored) {
        }
        inputFocusListener = null;
        inputTouchModeListener = null;
    }

    private String inputSnapshot() {
        View decor = null;
        try { decor = getWindow().getDecorView(); } catch (Throwable ignored) {}
        BrowserTab tab = activeTab;
        WebView web = tab == null ? null : tab.webView;
        View current = null;
        try { current = getCurrentFocus(); } catch (Throwable ignored) {}
        return "focus=" + describeView(current)
                + " windowFocus=" + (decor != null && decor.hasWindowFocus())
                + " touchMode=" + (decor != null && decor.isInTouchMode())
                + " embeddedFullscreen=" + embeddedFullScreen
                + " web=" + describeView(web)
                + " webHasFocus=" + (web != null && web.hasFocus())
                + " pointerInside=" + (tab != null && tab.pointerInsidePlayer)
                + " pointerAgeMs=" + (tab == null || tab.lastPointerAt <= 0L
                    ? -1L : Math.max(0L, SystemClock.elapsedRealtime() - tab.lastPointerAt));
    }

    private String describeView(View view) {
        if (view == null) return "null";
        String id = "no-id";
        try {
            if (view.getId() != View.NO_ID) id = getResources().getResourceEntryName(view.getId());
        } catch (Throwable ignored) {
            try { id = String.valueOf(view.getId()); } catch (Throwable ignored2) {}
        }
        return view.getClass().getSimpleName() + "#" + id
                + "[shown=" + view.isShown()
                + ",focused=" + view.isFocused()
                + ",focusable=" + view.isFocusable()
                + ",focusableTouch=" + view.isFocusableInTouchMode() + "]";
    }

    private void logKey(String phase, KeyEvent event, Boolean handled, String route) {
        if (event == null) return;
        if (!VERBOSE_INPUT_LOGS
                && event.getKeyCode() != KeyEvent.KEYCODE_MEDIA_PLAY_PAUSE
                && event.getKeyCode() != KeyEvent.KEYCODE_BACK) return;
        String action = event.getAction() == KeyEvent.ACTION_DOWN ? "DOWN"
                : event.getAction() == KeyEvent.ACTION_UP ? "UP" : String.valueOf(event.getAction());
        Log.i("SidiInput", phase
                + " code=" + event.getKeyCode()
                + " name=" + KeyEvent.keyCodeToString(event.getKeyCode())
                + " action=" + action
                + " repeat=" + event.getRepeatCount()
                + " device=" + event.getDeviceId()
                + " source=0x" + Integer.toHexString(event.getSource())
                + (handled == null ? "" : " handled=" + handled)
                + (route == null || route.isEmpty() ? "" : " " + route)
                + " " + inputSnapshot());
    }

    private void logMotion(String phase, MotionEvent event, Boolean handled) {
        if (event == null || !VERBOSE_INPUT_LOGS) return;
        int action = event.getActionMasked();
        int tool = event.getPointerCount() > 0 ? event.getToolType(0) : MotionEvent.TOOL_TYPE_UNKNOWN;
        float x = event.getPointerCount() > 0 ? event.getX(0) : -1f;
        float y = event.getPointerCount() > 0 ? event.getY(0) : -1f;
        Log.i("SidiInput", phase
                + " action=" + MotionEvent.actionToString(action)
                + " source=0x" + Integer.toHexString(event.getSource())
                + " tool=" + tool
                + " buttons=0x" + Integer.toHexString(event.getButtonState())
                + " xy=" + x + "," + y
                + (handled == null ? "" : " handled=" + handled)
                + " " + inputSnapshot());
    }

    private final class InputDiagnosticWebView extends WebView {
        private final BrowserTab diagnosticTab;

        InputDiagnosticWebView(Context context, BrowserTab tab) {
            super(context);
            diagnosticTab = tab;
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.N) {
                setPointerIcon(PointerIcon.getSystemIcon(context, PointerIcon.TYPE_ARROW));
            }
        }

        @Override
        public PointerIcon onResolvePointerIcon(MotionEvent event, int pointerIndex) {
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.N && event != null
                    && (event.getSource() & android.view.InputDevice.SOURCE_MOUSE)
                    == android.view.InputDevice.SOURCE_MOUSE) {
                return PointerIcon.getSystemIcon(getContext(), PointerIcon.TYPE_ARROW);
            }
            return super.onResolvePointerIcon(event, pointerIndex);
        }

        @Override
        public boolean dispatchKeyEvent(KeyEvent event) {
            logKey("WEB_KEY_IN", event, null, "tab=" + (diagnosticTab == null ? "null" : diagnosticTab.key));
            boolean handled = super.dispatchKeyEvent(event);
            logKey("WEB_KEY_OUT", event, handled, "tab=" + (diagnosticTab == null ? "null" : diagnosticTab.key));
            return handled;
        }

        @Override
        public boolean onHoverEvent(MotionEvent event) {
            if (event != null && diagnosticTab != null) {
                int action = event.getActionMasked();
                if (action == MotionEvent.ACTION_HOVER_ENTER || action == MotionEvent.ACTION_HOVER_MOVE) {
                    diagnosticTab.pointerInsidePlayer = true;
                    diagnosticTab.lastPointerX = event.getX();
                    diagnosticTab.lastPointerY = event.getY();
                    diagnosticTab.lastPointerAt = SystemClock.elapsedRealtime();
                } else if (action == MotionEvent.ACTION_HOVER_EXIT) {
                    diagnosticTab.pointerInsidePlayer = false;
                }
            }
            boolean shouldLog = VERBOSE_INPUT_LOGS && event != null
                    && (event.getActionMasked() != MotionEvent.ACTION_HOVER_MOVE
                    || SystemClock.elapsedRealtime() - lastInputHoverLogAt >= 500L);
            if (shouldLog) {
                lastInputHoverLogAt = SystemClock.elapsedRealtime();
                logMotion("WEB_HOVER_IN", event, null);
            }
            boolean handled = super.onHoverEvent(event);
            if (shouldLog) logMotion("WEB_HOVER_OUT", event, handled);
            return handled;
        }

        @Override
        public boolean onGenericMotionEvent(MotionEvent event) {
            boolean interesting = event != null && event.getActionMasked() != MotionEvent.ACTION_HOVER_MOVE;
            if (interesting) logMotion("WEB_GENERIC_IN", event, null);
            boolean handled = super.onGenericMotionEvent(event);
            if (interesting) logMotion("WEB_GENERIC_OUT", event, handled);
            return handled;
        }

        @Override
        public boolean onTouchEvent(MotionEvent event) {
            boolean interesting = event != null && event.getActionMasked() != MotionEvent.ACTION_MOVE;
            if (interesting) logMotion("WEB_TOUCH_IN", event, null);
            boolean handled = super.onTouchEvent(event);
            if (interesting) logMotion("WEB_TOUCH_OUT", event, handled);
            return handled;
        }
    }

    @Override
    public boolean dispatchKeyEvent(KeyEvent event) {
        if (event != null) logKey("ACTIVITY_KEY_IN", event, null, "");
        if (event != null && consumeDuplicateMediaKey(event)) {
            logKey("ACTIVITY_KEY_OUT", event, true, "route=media_normalizer");
            return true;
        }
        if (event != null && routePlayerRemoteKey(event)) {
            logKey("ACTIVITY_KEY_OUT", event, true, "route=player_surface");
            return true;
        }
        boolean handled = super.dispatchKeyEvent(event);
        if (event != null) logKey("ACTIVITY_KEY_OUT", event, handled, "route=super");
        return handled;
    }

    private boolean consumeDuplicateMediaKey(KeyEvent event) {
        if (event.getKeyCode() != KeyEvent.KEYCODE_MEDIA_PLAY_PAUSE) return false;

        final long now = SystemClock.elapsedRealtime();
        final long downTime = event.getDownTime();
        final int source = event.getSource();

        if (event.getAction() == KeyEvent.ACTION_DOWN) {
            // Hardware long-press repeats are never a second toggle.
            if (event.getRepeatCount() > 0) {
                suppressedMediaDownTime = downTime;
                return true;
            }

            // On this box Button Mapper emits the real media key first (source 0x301)
            // and then a second synthetic source=0 cycle ~0.7 s later. Suppress that
            // second cycle without delaying the genuine event.
            if (source == 0
                    && lastAcceptedMediaSource != 0
                    && now - lastAcceptedMediaDownAt < MEDIA_SYNTHETIC_DUPLICATE_WINDOW_MS) {
                suppressedMediaDownTime = downTime;
                Log.i("SidiInput", "MEDIA_SYNTHETIC_DUPLICATE_DOWN suppressed downTime="
                        + downTime + " age=" + (now - lastAcceptedMediaDownAt));
                return true;
            }

            // Protect against a fast duplicate hardware DOWN while still allowing a
            // deliberate second press after a normal human interval.
            if (source != 0
                    && lastAcceptedMediaSource != 0
                    && now - lastAcceptedMediaDownAt < MEDIA_HARDWARE_BOUNCE_WINDOW_MS) {
                suppressedMediaDownTime = downTime;
                return true;
            }

            lastAcceptedMediaDownAt = now;
            lastAcceptedMediaSource = source;
            acceptedMediaDownTime = downTime;
            suppressedMediaDownTime = -1L;
            return false;
        }

        if (event.getAction() == KeyEvent.ACTION_UP) {
            if (downTime == suppressedMediaDownTime) {
                suppressedMediaDownTime = -1L;
                return true;
            }

            // A source=0 UP belonging to Button Mapper's delayed duplicate must not
            // reach Chromium if its DOWN was not accepted.
            if (source == 0
                    && lastAcceptedMediaSource != 0
                    && downTime != acceptedMediaDownTime
                    && now - lastAcceptedMediaDownAt < MEDIA_SYNTHETIC_DUPLICATE_WINDOW_MS + 250L) {
                return true;
            }

            if (downTime == acceptedMediaDownTime) {
                acceptedMediaDownTime = -1L;
                // After real pause/resume, hide VPAID/DOM ad shells that Stravers restarts (adtagstartloading).
                BrowserTab tab = activeTab;
                if (tab != null && tab.webView != null) {
                    handler.postDelayed(() -> hideResumeAdContainers(tab.webView), 250L);
                    handler.postDelayed(() -> hideResumeAdContainers(tab.webView), 1200L);
                }
            }
        }
        return false;
    }

    @Override
    protected void onDestroy() {
        if (playerHost != null) {
            playerHost.destroy();
            playerHost = null;
        }
        removeInputDiagnostics();
        searchGeneration++;
        handler.removeCallbacks(playerStateTicker);
        handler.removeCallbacks(playerControlsTicker);
        handler.removeCallbacks(sleepTimerTicker);
        if (searchWebView != null) {
            searchWebView.stopLoading();
            searchWebView.destroy();
        }
        for (BrowserTab tab : tabs) tab.destroy();
        imagePool.shutdownNow();
        ioPool.shutdownNow();
        if (adBlocker != null) adBlocker.shutdown();
        if (activeDiagnosticsResult != null) {
            activeDiagnosticsResult.stop();
            activeDiagnosticsResult = null;
        }
        if (activeTransferResult != null) {
            activeTransferResult.stop();
            activeTransferResult = null;
        }
        super.onDestroy();
    }

    private final class BrowserTab {
        final String key;
        LinearLayout root;
        LinearLayout toolbar;
        TextView toolbarTitle;
        TextView toolbarMeta;
        TextView toolbarChoice;
        LinearLayout controlsGroup;
        Button translationControl;
        Button seasonControl;
        Button episodeControl;
        ImageButton favoriteButton;
        Button adPickerButton;
        Button markVideoAdButton;
        Button undoAdButton;
        ImageButton sleepTimerButton;
        PlayerControlsBridge.State controlsState;
        String controlsSignature = "";
        boolean controlsBridgeInstalled;
        boolean controlsReadInFlight;
        int controlsMissCount;
        WebView webView;
        ProgressBar loadingIndicator;
        TextView interactionShield;
        boolean playerIsolated;
        boolean playerReady;
        boolean playbackResourceSeen;
        /** Keep AD_RESUME / midroll suppress across in-tab page refresh. */
        boolean adsSuppressSticky;
        boolean playerIframeSeen;
        String playerReadyUrl = "";
        int playerLoadGeneration;
        int playerChoiceRestoredGeneration = -1;
        int playerChoiceRestoreInFlightGeneration = -1;
        int restorePlayerIndex = -1;
        String restorePlayerLabel = "";
        boolean playerRestoreArmed;
        int playerRestoreNoMenuFails;
        long lastManualPlayerChoiceAt;
        int pendingAutoSeason;
        int pendingAutoEpisode;
        int pendingAutoHits;
        String wrapperUrl = "";
        String directPlayerUrl = "";
        boolean directPlayerPromotionTried;
        boolean directPlayerFallbackUsed;
        long openedAt;
        int mainFrameRetryCount;
        boolean compatibilityFallbackTried;
        boolean pointerInsidePlayer;
        float lastPointerX = -1f;
        float lastPointerY = -1f;
        long lastPointerAt;
        float tapDownX = -1f;
        float tapDownY = -1f;
        long tapDownAt;
        boolean consumeVideoTap;
        boolean sessionPlaybackSeen;

        BrowserTab(String key) {
            this.key = key;
        }

        View getOrCreateView() {
            if (root == null) return createPlayerView(this);
            refreshPlayerToolbar(this);
            return root;
        }

        void releaseChrome() {
            if (webView != null) {
                ViewGroup parent = (ViewGroup) webView.getParent();
                if (parent != null) parent.removeView(webView);
            }
            if (root != null) {
                ViewGroup parent = (ViewGroup) root.getParent();
                if (parent != null) parent.removeView(root);
            }
            root = null;
            toolbar = null;
            toolbarTitle = null;
            toolbarMeta = null;
            toolbarChoice = null;
            controlsGroup = null;
            translationControl = null;
            seasonControl = null;
            episodeControl = null;
            favoriteButton = null;
            adPickerButton = null;
            markVideoAdButton = null;
            undoAdButton = null;
            sleepTimerButton = null;
            loadingIndicator = null;
            interactionShield = null;
        }

        void hibernate() {
            if (webView != null) {
                try { webView.onPause(); } catch (Throwable ignored) { }
                ViewGroup parent = (ViewGroup) webView.getParent();
                if (parent != null) parent.removeView(webView);
                try { webView.stopLoading(); } catch (Throwable ignored) { }
                try { webView.destroy(); } catch (Throwable ignored) { }
                webView = null;
            }
            root = null;
            toolbar = null;
            toolbarTitle = null;
            toolbarMeta = null;
            toolbarChoice = null;
            controlsGroup = null;
            translationControl = null;
            seasonControl = null;
            episodeControl = null;
            favoriteButton = null;
            adPickerButton = null;
            markVideoAdButton = null;
            undoAdButton = null;
            controlsState = null;
            controlsSignature = "";
            controlsBridgeInstalled = false;
            controlsReadInFlight = false;
            controlsMissCount = 0;
            loadingIndicator = null;
            interactionShield = null;
            playerIsolated = false;
            playerReady = false;
            playbackResourceSeen = false;
            adsSuppressSticky = false;
            playerIframeSeen = false;
            playerReadyUrl = "";
            playerLoadGeneration = 0;
            wrapperUrl = "";
            directPlayerUrl = "";
            directPlayerPromotionTried = false;
            directPlayerFallbackUsed = false;
            pointerInsidePlayer = false;
            lastPointerX = -1f;
            lastPointerY = -1f;
            lastPointerAt = 0L;
            tapDownX = -1f;
            tapDownY = -1f;
            tapDownAt = 0L;
            consumeVideoTap = false;
            sessionPlaybackSeen = false;
        }

        void destroy() {
            hibernate();
        }
    }

    private static final class SearchItem {
        final String title;
        final String year;
        final String url;
        final String poster;
        final String type;

        SearchItem(String title, String year, String url, String poster, String type) {
            this.title = title;
            this.year = year;
            this.url = url;
            this.poster = poster;
            this.type = type;
        }
    }
}
