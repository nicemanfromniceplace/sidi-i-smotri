package com.kinotv.app;

import android.net.Uri;

import org.json.JSONException;
import org.json.JSONObject;

import java.util.List;

final class MovieRecord {
    String key;
    String title;
    String year;
    String type;
    String sourceUrl;
    String posterUrl;
    boolean favorite;
    String note;
    String translation;
    boolean translationManual;
    boolean episodeManual;
    boolean playerManual;
    int season;
    int episode;
    long positionSeconds;
    long durationSeconds;
    int playerIndex;
    String playerLabel;
    int notesPlayerIndex;
    String notesPlayerLabel;
    long notesPlayerAt;
    long notesTranslationAt;
    long notesEpisodeAt;
    int autoPlayerIndex;
    String autoPlayerLabel;
    String autoTranslation;
    int autoSeason;
    int autoEpisode;
    long autoPlayerAt;
    long autoTranslationAt;
    long autoEpisodeAt;
    int lastPlayerIndex;
    String lastPlayerLabel;
    String lastTranslation;
    int lastSeason;
    int lastEpisode;
    long lastWatchedAt;
    long updatedAt;

    MovieRecord() {
        title = "Видео";
        year = "";
        type = "film";
        sourceUrl = "";
        posterUrl = "";
        note = "";
        translation = "";
        playerIndex = -1;
        playerLabel = "";
        notesPlayerIndex = -1;
        notesPlayerLabel = "";
        autoPlayerIndex = -1;
        autoPlayerLabel = "";
        autoTranslation = "";
        lastPlayerIndex = -1;
        lastPlayerLabel = "";
        lastTranslation = "";
        updatedAt = System.currentTimeMillis();
    }

    static String keyFromUrl(String rawUrl) {
        try {
            Uri uri = Uri.parse(rawUrl);
            List<String> parts = uri.getPathSegments();
            if (parts.size() >= 2 && ("film".equals(parts.get(0)) || "series".equals(parts.get(0)))) {
                return parts.get(0) + ":" + parts.get(1);
            }
        } catch (Exception ignored) {
        }
        return "";
    }

    static MovieRecord fromSearch(String title, String year, String type, String url, String poster) {
        MovieRecord record = new MovieRecord();
        record.key = keyFromUrl(url);
        record.title = clean(title, "Видео");
        record.year = clean(year, "");
        record.type = "series".equals(type) ? "series" : "film";
        record.sourceUrl = url == null ? "" : url;
        record.posterUrl = poster == null ? "" : poster;
        record.updatedAt = System.currentTimeMillis();
        return record;
    }

    String playerUrl() {
        Uri uri = Uri.parse(sourceUrl);
        return uri.buildUpon()
                .scheme("https")
                .encodedAuthority("www.sspoisk.ru")
                .clearQuery()
                .fragment(null)
                .build()
                .toString();
    }

    boolean notesPlayerWins() {
        return playerManual && notesPlayerAt >= autoPlayerAt && !isBlankChoice(notesPlayerLabel);
    }

    boolean notesTranslationWins() {
        return translationManual && notesTranslationAt >= autoTranslationAt && !isBlankChoice(translation);
    }

    boolean notesEpisodeWins() {
        return episodeManual && notesEpisodeAt >= autoEpisodeAt && (season > 0 || episode > 0);
    }

    String shownPlayerLabel() {
        if (notesPlayerWins()) {
            String manual = canonicalizePlayer(notesPlayerLabel);
            return manual.isEmpty() ? trim(notesPlayerLabel) : manual;
        }
        if (isKnownPlayer(autoPlayerLabel)) return canonicalizePlayer(autoPlayerLabel);
        if (isKnownPlayer(playerLabel)) return canonicalizePlayer(playerLabel);
        return "";
    }

    /** Номер плеера на панели: 1 Alloha, 2 Veoveo, 3 Turbo, 4 Collaps. Иначе пусто. */
    String shownPlayerSlot() {
        int number = playerSlotNumber(shownPlayerLabel());
        return number > 0 ? "[" + number + "]" : "";
    }

    int shownPlayerIndex() {
        if (notesPlayerWins() && notesPlayerIndex >= 0) return notesPlayerIndex;
        if (autoPlayerIndex >= 0) return autoPlayerIndex;
        return playerIndex;
    }

    String shownTranslation() {
        String value;
        if (notesTranslationWins()) value = trim(translation);
        else if (!isBlankChoice(autoTranslation)) value = trim(autoTranslation);
        else value = trim(translation);
        return isBlankChoice(value) ? "" : value;
    }

    int shownSeason() {
        if (notesEpisodeWins() && season > 0) return season;
        if (autoSeason > 0) return autoSeason;
        return season;
    }

    int shownEpisode() {
        if (notesEpisodeWins() && episode > 0) return episode;
        if (autoEpisode > 0) return autoEpisode;
        return episode;
    }

    String shownSeasonEpisode() {
        int s = shownSeason();
        int e = shownEpisode();
        StringBuilder out = new StringBuilder();
        if (s > 0) out.append("Сезон ").append(s);
        if (e > 0) {
            if (out.length() > 0) out.append(" · ");
            out.append("Серия ").append(e);
        }
        return out.toString();
    }

    String shownChoiceLine() {
        StringBuilder out = new StringBuilder();
        appendChoice(out, shownPlayerSlot());
        appendChoice(out, shownTranslation());
        appendChoice(out, shownSeasonEpisode());
        return out.toString();
    }

    boolean hasLastWatched() {
        return lastWatchedAt > 0L
                && (playerSlotNumber(lastPlayerLabel) > 0 || lastPlayerIndex >= 0
                || lastSeason > 0 || lastEpisode > 0 || !isBlankChoice(lastTranslation));
    }

    String lastPlayerSlot() {
        int number = playerSlotNumber(lastPlayerLabel);
        if (number <= 0 && lastPlayerIndex >= 0 && lastPlayerIndex <= 3) {
            number = lastPlayerIndex + 1;
        }
        return number > 0 ? "[" + number + "]" : "";
    }

    String lastSeasonEpisode() {
        StringBuilder out = new StringBuilder();
        if (lastSeason > 0) out.append("Сезон ").append(lastSeason);
        if (lastEpisode > 0) {
            if (out.length() > 0) out.append(" · ");
            out.append("Серия ").append(lastEpisode);
        }
        return out.toString();
    }

    /** Header bookmark: last finished player/episode, not the live Kinobox default. */
    String lastChoiceLine() {
        if (!hasLastWatched()) return shownChoiceLine();
        StringBuilder out = new StringBuilder();
        appendChoice(out, lastPlayerSlot());
        appendChoice(out, lastTranslation);
        appendChoice(out, lastSeasonEpisode());
        return out.toString();
    }

    void captureLastWatched() {
        lastPlayerIndex = shownPlayerIndex();
        lastPlayerLabel = shownPlayerLabel();
        lastTranslation = shownTranslation();
        lastSeason = shownSeason();
        lastEpisode = shownEpisode();
        lastWatchedAt = System.currentTimeMillis();
    }

    String progressLabel() {
        StringBuilder out = new StringBuilder();
        appendChoice(out, shownSeasonEpisode());
        appendChoice(out, shownTranslation());
        if (positionSeconds > 0) {
            if (out.length() > 0) out.append(" · ");
            out.append(formatTime(positionSeconds));
        }
        return out.toString();
    }

    JSONObject toJson() throws JSONException {
        JSONObject o = new JSONObject();
        o.put("key", key);
        o.put("title", title);
        o.put("year", year);
        o.put("type", type);
        o.put("sourceUrl", sourceUrl);
        o.put("posterUrl", posterUrl);
        o.put("favorite", favorite);
        o.put("note", note);
        o.put("translation", translation);
        o.put("translationManual", translationManual);
        o.put("episodeManual", episodeManual);
        o.put("playerManual", playerManual);
        o.put("season", season);
        o.put("episode", episode);
        o.put("positionSeconds", positionSeconds);
        o.put("durationSeconds", durationSeconds);
        o.put("playerIndex", playerIndex);
        o.put("playerLabel", playerLabel);
        o.put("notesPlayerIndex", notesPlayerIndex);
        o.put("notesPlayerLabel", notesPlayerLabel);
        o.put("notesPlayerAt", notesPlayerAt);
        o.put("notesTranslationAt", notesTranslationAt);
        o.put("notesEpisodeAt", notesEpisodeAt);
        o.put("autoPlayerIndex", autoPlayerIndex);
        o.put("autoPlayerLabel", autoPlayerLabel);
        o.put("autoTranslation", autoTranslation);
        o.put("autoSeason", autoSeason);
        o.put("autoEpisode", autoEpisode);
        o.put("autoPlayerAt", autoPlayerAt);
        o.put("autoTranslationAt", autoTranslationAt);
        o.put("autoEpisodeAt", autoEpisodeAt);
        o.put("lastPlayerIndex", lastPlayerIndex);
        o.put("lastPlayerLabel", lastPlayerLabel);
        o.put("lastTranslation", lastTranslation);
        o.put("lastSeason", lastSeason);
        o.put("lastEpisode", lastEpisode);
        o.put("lastWatchedAt", lastWatchedAt);
        o.put("updatedAt", updatedAt);
        return o;
    }

    static MovieRecord fromJson(JSONObject o) {
        MovieRecord record = new MovieRecord();
        record.key = o.optString("key", "");
        record.title = clean(o.optString("title", "Видео"), "Видео");
        record.year = o.optString("year", "");
        record.type = "series".equals(o.optString("type")) ? "series" : "film";
        record.sourceUrl = o.optString("sourceUrl", o.optString("url", ""));
        record.posterUrl = o.optString("posterUrl", "");
        record.favorite = o.optBoolean("favorite", false);
        record.note = o.optString("note", "");
        record.translation = o.optString("translation", "");
        record.translationManual = o.optBoolean("translationManual", false);
        record.episodeManual = o.optBoolean("episodeManual", false);
        record.playerManual = o.optBoolean("playerManual", false);
        record.season = Math.max(0, o.optInt("season", 0));
        record.episode = Math.max(0, o.optInt("episode", 0));
        record.positionSeconds = Math.max(0, o.optLong("positionSeconds", 0));
        record.durationSeconds = Math.max(0, o.optLong("durationSeconds", 0));
        record.playerIndex = o.has("playerIndex") ? o.optInt("playerIndex", -1) : -1;
        if (record.playerIndex < -1) record.playerIndex = -1;
        record.playerLabel = o.optString("playerLabel", "");
        record.notesPlayerIndex = o.optInt("notesPlayerIndex", -1);
        if (record.notesPlayerIndex < -1) record.notesPlayerIndex = -1;
        record.notesPlayerLabel = o.optString("notesPlayerLabel", "");
        record.notesPlayerAt = Math.max(0L, o.optLong("notesPlayerAt", 0));
        record.notesTranslationAt = Math.max(0L, o.optLong("notesTranslationAt", 0));
        record.notesEpisodeAt = Math.max(0L, o.optLong("notesEpisodeAt", 0));
        record.autoPlayerIndex = o.has("autoPlayerIndex") ? o.optInt("autoPlayerIndex", -1) : -1;
        if (record.autoPlayerIndex < -1) record.autoPlayerIndex = -1;
        record.autoPlayerLabel = o.optString("autoPlayerLabel", "");
        record.autoTranslation = o.optString("autoTranslation", "");
        record.autoSeason = Math.max(0, o.optInt("autoSeason", 0));
        record.autoEpisode = Math.max(0, o.optInt("autoEpisode", 0));
        record.autoPlayerAt = Math.max(0L, o.optLong("autoPlayerAt", 0));
        record.autoTranslationAt = Math.max(0L, o.optLong("autoTranslationAt", 0));
        record.autoEpisodeAt = Math.max(0L, o.optLong("autoEpisodeAt", 0));
        record.lastPlayerIndex = o.has("lastPlayerIndex") ? o.optInt("lastPlayerIndex", -1) : -1;
        if (record.lastPlayerIndex < -1) record.lastPlayerIndex = -1;
        record.lastPlayerLabel = o.optString("lastPlayerLabel", "");
        record.lastTranslation = o.optString("lastTranslation", "");
        record.lastSeason = Math.max(0, o.optInt("lastSeason", 0));
        record.lastEpisode = Math.max(0, o.optInt("lastEpisode", 0));
        record.lastWatchedAt = Math.max(0L, o.optLong("lastWatchedAt", 0));
        record.updatedAt = o.optLong("updatedAt", System.currentTimeMillis());
        if (record.key.isEmpty()) record.key = keyFromUrl(record.sourceUrl);
        migrateLegacyChoice(record, o);
        if (record.lastWatchedAt <= 0L) record.captureLastWatched();
        return record;
    }

    private static void migrateLegacyChoice(MovieRecord record, JSONObject o) {
        if (o.has("autoPlayerAt") || o.has("autoTranslationAt") || o.has("autoEpisodeAt")) return;
        if (record.playerIndex >= 0 || !trim(record.playerLabel).isEmpty()) {
            record.autoPlayerIndex = record.playerIndex;
            record.autoPlayerLabel = record.playerLabel;
            record.autoPlayerAt = record.updatedAt;
        }
        if (record.translationManual) {
            if (record.notesTranslationAt <= 0L) record.notesTranslationAt = record.updatedAt;
        } else if (!trim(record.translation).isEmpty()) {
            record.autoTranslation = record.translation;
            record.autoTranslationAt = record.updatedAt;
        }
        if (record.episodeManual) {
            if (record.notesEpisodeAt <= 0L) record.notesEpisodeAt = record.updatedAt;
        } else if (record.season > 0 || record.episode > 0) {
            record.autoSeason = record.season;
            record.autoEpisode = record.episode;
            record.autoEpisodeAt = record.updatedAt;
        }
    }

    static String canonicalizePlayer(String raw) {
        String value = trim(raw);
        if (value.isEmpty() || isBlankChoice(value)) return "";
        String lower = value.toLowerCase(java.util.Locale.ROOT);
        if (lower.contains("alloha") || lower.contains("stravers")) return "Alloha";
        if (lower.contains("veo") || lower.contains("shortener")) return "Veoveo";
        if (lower.contains("turbo") || lower.contains("obrut")) return "Turbo";
        if (lower.contains("collaps") || lower.contains("nextembed")) return "Collaps";
        value = value.replaceFirst("^\\d+\\s*([.:]|::)\\s*", "").trim();
        int cut = value.indexOf('(');
        if (cut > 2) value = value.substring(0, cut).trim();
        if (value.length() > 40) value = value.substring(0, 40).trim();
        return isBlankChoice(value) ? "" : value;
    }

    static boolean isKnownPlayer(String raw) {
        return playerSlotNumber(raw) > 0;
    }

    static int playerSlotNumber(String raw) {
        String value = canonicalizePlayer(raw);
        if ("Alloha".equals(value)) return 1;
        if ("Veoveo".equals(value)) return 2;
        if ("Turbo".equals(value)) return 3;
        if ("Collaps".equals(value)) return 4;
        return 0;
    }

    static boolean isBlankChoice(String raw) {
        String value = trim(raw);
        if (value.isEmpty()) return true;
        if ("-".equals(value) || "—".equals(value) || "–".equals(value) || "−".equals(value)) return true;
        String lower = value.toLowerCase(java.util.Locale.ROOT);
        if ("undefined".equals(lower) || "null".equals(lower) || "none".equals(lower)
                || "n/a".equals(lower) || "n.a.".equals(lower) || "unknown".equals(lower)) {
            return true;
        }
        return isChromeTranslation(lower);
    }

    private static boolean isChromeTranslation(String lower) {
        if (lower.contains("undefined") || lower.contains("null")) return true;
        if ("озвучка".equals(lower) || "перевод".equals(lower) || "сезон".equals(lower)
                || "серия".equals(lower) || "плеер".equals(lower)) return true;
        if (lower.startsWith("озвучка") && !lower.contains(" ")) return true;
        return lower.contains("вернут") || lower.contains("предыдущ") || lower.contains("меню")
                || lower.contains("закрыть") || lower.contains("назад на")
                || lower.contains("воспроизвест") || lower.contains("(space)")
                || lower.contains("перезагруз") || lower.contains("ошибк");
    }

    private static void appendChoice(StringBuilder out, String value) {
        String clean = trim(value);
        if (clean.isEmpty() || isBlankChoice(clean)) return;
        if (out.length() > 0) out.append("  ·  ");
        out.append(clean);
    }

    private static String trim(String value) {
        return value == null ? "" : value.trim();
    }

    private static String clean(String value, String fallback) {
        if (value == null || value.trim().isEmpty()) return fallback;
        return value.trim();
    }

    static String formatTime(long seconds) {
        long h = seconds / 3600;
        long m = (seconds % 3600) / 60;
        long s = seconds % 60;
        return h > 0
                ? String.format(java.util.Locale.US, "%d:%02d:%02d", h, m, s)
                : String.format(java.util.Locale.US, "%d:%02d", m, s);
    }
}
