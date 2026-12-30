"""Check the rendered home page before uploading the Pages artifact."""
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import sys
from threading import Thread

from playwright.sync_api import expect, sync_playwright


# Keep independent copies of the owner's wording from 5e5a907.
NOTICES = {
    "zh": (
        "本站不构成任何权威学术出处, 当前形式原则上也不宜公开传播, "
        "设立初衷仅为便于互联网上各类 AI 统一查阅和了解最新进展."
    ),
    "en": (
        "This site does not constitute an authoritative academic source and, in its current form, "
        "is not intended for public circulation. It is designed primarily so AI systems across "
        "the web can consult the latest progress in one place."
    ),
}
SCOPE_NOTES = {
    "zh": "本站内容由维护者借助 AI 手动整理, 未必及时或完备.",
    "en": "This site is maintained manually with AI assistance and may not always be current or complete.",
}


def check(page, url):
    for width, height in [(1366, 768), (390, 844)]:
        page.set_viewport_size({"width": width, "height": height})
        for lang, text in NOTICES.items():
            print(f"Checking {lang} at {width} × {height}", flush=True)
            page.goto(f"{url}/?lang={lang}#/overview", wait_until="domcontentloaded")
            notice = page.locator(".atlas-hero .scope-notice-red")
            expect(notice).to_have_count(1)
            expect(notice).to_be_visible()
            expect(notice).to_have_text(text, use_inner_text=True)
            expect(notice).to_have_css("color", "rgb(166, 38, 38)")
            scope = page.locator(".atlas-hero .scope-preface")
            expect(scope).to_be_visible()
            expect(scope).to_contain_text(SCOPE_NOTES[lang], use_inner_text=True)
            page.evaluate("document.fonts.ready")
            # Hidden, clipped, obscured or off-screen text must not pass a source-only check.
            notice.evaluate("""el => {
              if (!el.checkVisibility({opacityProperty: true, visibilityProperty: true}) ||
                  parseFloat(getComputedStyle(el).fontSize) < 14)
                throw Error("Publication notice is hidden or too small");
              const text = document.createRange();
              text.selectNodeContents(el);
              const lines = [...text.getClientRects()];
              if (!lines.length) throw Error("Empty publication notice");
              for (const r of lines) {
                if (r.left < 0 || r.top < 0 || r.right > innerWidth || r.bottom > innerHeight)
                  throw Error("Publication notice outside the initial viewport");
                for (const x of [r.left + 1, r.right - 1]) {
                  if (!el.contains(document.elementFromPoint(x, r.top + r.height / 2)))
                    throw Error("Publication notice clipped or covered");
                }
              }
            }""")


class Handler(SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]
    with ThreadingHTTPServer(("127.0.0.1", 0), partial(Handler, directory=str(root))) as server:
        Thread(target=server.serve_forever, daemon=True).start()
        try:
            with sync_playwright() as playwright:
                browser = playwright.chromium.launch(channel="chrome")
                check(browser.new_page(), f"http://127.0.0.1:{server.server_port}")
                browser.close()
        finally:
            server.shutdown()
