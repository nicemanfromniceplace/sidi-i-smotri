package com.kinotv.app;

import org.json.JSONArray;
import org.json.JSONObject;

import java.io.ByteArrayOutputStream;
import java.io.InputStream;
import java.net.HttpURLConnection;
import java.net.URL;
import java.nio.charset.StandardCharsets;
import java.text.SimpleDateFormat;
import java.util.ArrayList;
import java.util.Calendar;
import java.util.Collections;
import java.util.Date;
import java.util.List;
import java.util.Locale;
import java.util.regex.Pattern;

/**
 * Ближайшая ещё не вышедшая серия для сериалов пользователя.
 * Даты берутся из публичных shows.Search и shows.GetById (без OAuth и без рейтинга).
 * lists.Episodes — личный календарь, без токена отвечает 401, поэтому не вызывается.
 */
final class MyShowsSchedule {
    private static final String RPC = "https://api.myshows.me/v2/rpc/";
    private static final Pattern NOT_WORD = Pattern.compile("[^\\p{L}\\p{N}]+");

    static final class Query {
        final String title;
        final String year;
        final int kinopoiskId;

        Query(String title, String year, int kinopoiskId) {
            this.title = title == null ? "" : title;
            this.year = year == null ? "" : year;
            this.kinopoiskId = Math.max(0, kinopoiskId);
        }
    }

    static final class Line {
        final String text;
        final long airAtMillis;

        Line(String text, long airAtMillis) {
            this.text = text;
            this.airAtMillis = airAtMillis;
        }
    }

    static final class Result {
        final List<Line> lines;
        final boolean reachedApi;

        Result(List<Line> lines, boolean reachedApi) {
            this.lines = lines;
            this.reachedApi = reachedApi;
        }
    }

    private MyShowsSchedule() {
    }

    static int kinopoiskIdOf(String key) {
        if (key == null) return 0;
        int colon = key.lastIndexOf(':');
        if (colon < 0 || colon + 1 >= key.length()) return 0;
        try {
            return Math.max(0, Integer.parseInt(key.substring(colon + 1)));
        } catch (NumberFormatException ignored) {
            return 0;
        }
    }

    static Result load(List<Query> queries) {
        List<Line> lines = new ArrayList<>();
        boolean reached = false;
        if (queries == null) return new Result(lines, false);
        long now = System.currentTimeMillis();
        int looked = 0;
        for (Query query : queries) {
            if (query == null || query.title.trim().isEmpty()) continue;
            if (looked >= 16) break;
            looked++;
            try {
                JSONObject search = rpc("shows.Search", new JSONObject().put("query", query.title.trim()));
                if (search == null) continue;
                reached = true;
                if (search.has("error")) continue;
                JSONObject show = matchShow(search.optJSONArray("result"), query);
                if (show == null) continue;
                int showId = show.optInt("id", 0);
                if (showId <= 0) continue;
                JSONObject full = rpc("shows.GetById", new JSONObject()
                        .put("showId", showId)
                        .put("withEpisodes", true));
                if (full == null) continue;
                reached = true;
                if (full.has("error")) continue;
                Line line = nextFutureEpisode(query.title.trim(), full.optJSONObject("result"), now);
                if (line != null) lines.add(line);
            } catch (Exception ignored) {
            }
        }
        Collections.sort(lines, (a, b) -> Long.compare(a.airAtMillis, b.airAtMillis));
        return new Result(lines, reached);
    }

    private static Line nextFutureEpisode(String title, JSONObject show, long now) {
        if (show == null) return null;
        JSONArray episodes = show.optJSONArray("episodes");
        if (episodes == null) return null;
        long bestAt = Long.MAX_VALUE;
        int bestSeason = 0;
        int bestEpisode = 0;
        for (int i = 0; i < episodes.length(); i++) {
            JSONObject episode = episodes.optJSONObject(i);
            if (episode == null || episode.optBoolean("isSpecial", false)) continue;
            int season = episode.optInt("seasonNumber", 0);
            int number = episode.optInt("episodeNumber", 0);
            if (season <= 0 || number <= 0) continue;
            long airAt = parseAir(episode.optString("airDate", ""));
            if (airAt <= now || airAt >= bestAt) continue;
            bestAt = airAt;
            bestSeason = season;
            bestEpisode = number;
        }
        if (bestSeason <= 0) return null;
        Calendar calendar = Calendar.getInstance();
        calendar.setTimeInMillis(bestAt);
        String when = String.format(Locale.US, "%02d.%02d",
                calendar.get(Calendar.DAY_OF_MONTH), calendar.get(Calendar.MONTH) + 1);
        String code = String.format(Locale.US, "S%02dE%02d", bestSeason, bestEpisode);
        return new Line(when + " " + title + " " + code, bestAt);
    }

    private static JSONObject matchShow(JSONArray results, Query query) {
        if (results == null) return null;
        JSONObject titleHit = null;
        int titleHits = 0;
        int wantYear = parseYear(query.year);
        for (int i = 0; i < results.length(); i++) {
            JSONObject item = results.optJSONObject(i);
            if (item == null) continue;
            int kp = item.optInt("kinopoiskId", 0);
            if (query.kinopoiskId > 0 && kp == query.kinopoiskId) return item;
            boolean same = sameTitle(query.title, item.optString("title", ""))
                    || sameTitle(query.title, item.optString("titleOriginal", ""));
            if (!same) continue;
            int showYear = item.optInt("year", 0);
            if (wantYear > 0 && showYear > 0 && wantYear != showYear) continue;
            titleHits++;
            if (titleHit == null) titleHit = item;
        }
        return titleHits == 1 ? titleHit : null;
    }

    private static boolean sameTitle(String left, String right) {
        String a = norm(left);
        String b = norm(right);
        return !a.isEmpty() && a.equals(b);
    }

    private static String norm(String value) {
        if (value == null) return "";
        String cleaned = value.toLowerCase(Locale.ROOT).replace('ё', 'е');
        cleaned = cleaned.replaceAll("\\s*\\((мини-)?сериал[^)]*\\)", " ");
        return NOT_WORD.matcher(cleaned).replaceAll(" ").trim();
    }

    private static int parseYear(String year) {
        if (year == null) return 0;
        try {
            int value = Integer.parseInt(year.trim());
            return value >= 1900 && value <= 2100 ? value : 0;
        } catch (NumberFormatException ignored) {
            return 0;
        }
    }

    private static long parseAir(String raw) {
        if (raw == null || raw.trim().isEmpty() || "null".equals(raw)) return 0L;
        String[] patterns = {
                "yyyy-MM-dd'T'HH:mm:ssZ",
                "yyyy-MM-dd'T'HH:mm:ssXXX",
                "yyyy-MM-dd"
        };
        for (String pattern : patterns) {
            try {
                SimpleDateFormat format = new SimpleDateFormat(pattern, Locale.US);
                format.setLenient(false);
                Date date = format.parse(raw.trim());
                if (date != null) return date.getTime();
            } catch (Exception ignored) {
            }
        }
        return 0L;
    }

    private static JSONObject rpc(String method, JSONObject params) throws Exception {
        HttpURLConnection connection = (HttpURLConnection) new URL(RPC).openConnection();
        try {
            connection.setConnectTimeout(12000);
            connection.setReadTimeout(20000);
            connection.setRequestMethod("POST");
            connection.setDoOutput(true);
            connection.setRequestProperty("Content-Type", "application/json; charset=utf-8");
            connection.setRequestProperty("Accept", "application/json");
            connection.setRequestProperty("User-Agent", "Sidi/14.08");
            JSONObject body = new JSONObject();
            body.put("jsonrpc", "2.0");
            body.put("method", method);
            body.put("params", params);
            body.put("id", 1);
            byte[] bytes = body.toString().getBytes(StandardCharsets.UTF_8);
            connection.getOutputStream().write(bytes);
            int code = connection.getResponseCode();
            InputStream stream = code >= 400 ? connection.getErrorStream() : connection.getInputStream();
            String text = readLimited(stream);
            if (text.isEmpty() || text.charAt(0) != '{') return null;
            return new JSONObject(text);
        } finally {
            connection.disconnect();
        }
    }

    private static String readLimited(InputStream stream) throws Exception {
        if (stream == null) return "";
        try (InputStream in = stream; ByteArrayOutputStream out = new ByteArrayOutputStream()) {
            byte[] buffer = new byte[8192];
            int total = 0;
            int read;
            while ((read = in.read(buffer)) >= 0) {
                total += read;
                if (total > 3_000_000) break;
                out.write(buffer, 0, read);
            }
            return out.toString(StandardCharsets.UTF_8.name());
        }
    }
}
