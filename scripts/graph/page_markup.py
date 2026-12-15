"""How the site's check reads a built page: its text outside code and math, in runs as the page shows them, and the
math delimiters in it that did not pair. graph_batch reads a page this way (math_findings) to say what the site
would show of its math.

A copy of the part of scripts/website/check_blueprint_site.py that does this, so that the graph's tools need no code
of the site; while that file exists, test_page_markup holds each of these definitions to its own there."""

from __future__ import annotations

import html
import re
from html.parser import HTMLParser


# Text in these elements is shown as written, so a `$` in it is meant.
VERBATIM = frozenset({"code", "pre", "script", "style", "textarea"})
# A `$` shaped like a math delimiter: doubled, or attached to a word with TeX syntax in it (`$2^{n}`, `x_i$`). A
# currency amount (`$5`) is not. Markdown drops the backslash of `\$`, so a literal dollar of that shape is written
# as `&#36;` (or in code), which the parser keeps apart from `$`.
DELIMITER = re.compile(r"\$\$|\$[^\s$]*[\\^_{}]|[\\^_{}][^\s$]*\$")
# A backslash still in the rendered text (raw HTML) escapes its dollar.
ESCAPED = re.compile(r"\\\$")
LITERAL_DOLLAR = "\ufffc"
DOLLAR_REFERENCES = frozenset({"#36", "#x24", "#X24", "dollar"})
VOID = frozenset({"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source", "track", "wbr"})
# Text on either side of these elements, or of a verbatim element, does not run together on the page.
BLOCK = frozenset({
    "address", "article", "aside", "blockquote", "br", "dd", "details", "div", "dl", "dt", "figcaption", "figure",
    "footer", "h1", "h2", "h3", "h4", "h5", "h6", "header", "hr", "li", "main", "nav", "ol", "p", "pre", "section",
    "summary", "table", "tbody", "td", "tfoot", "th", "thead", "tr", "ul",
})
BOUNDARY = object()


class PageParser(HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=False)
        self.hrefs: list[str] = []
        self.ids: set[str] = set()
        self.cards: list[str] = []
        # The page's text outside verbatim elements, with None where a math element sits and BOUNDARY between
        # blocks. Text in inline elements (emphasis, links) runs on with its neighbours, as it does on the page.
        self.flow: list[object] = []
        # The open elements, each with whether its text is exempt (verbatim or math, or inside such an element).
        self._open: list[tuple[str, bool]] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        values = dict(attrs)
        classes = (values.get("class") or "").split()
        inside = bool(self._open and self._open[-1][1])
        if not inside and (tag in BLOCK or tag in VERBATIM):
            self.flow.append(BOUNDARY)
        if tag not in VOID:
            if "arithmatex" in classes and not inside:
                self.flow.append(None)
            self._open.append((tag, inside or tag in VERBATIM or "arithmatex" in classes))
        if values.get("id"):
            self.ids.add(values["id"] or "")
        if values.get("href") is not None:
            self.hrefs.append(values["href"] or "")
        if "bp-thmwrapper" in classes and values.get("data-autoform-node-id"):
            self.cards.append(values["data-autoform-node-id"] or "")

    def handle_startendtag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        self.handle_starttag(tag, attrs)
        self.handle_endtag(tag)

    def handle_endtag(self, tag: str) -> None:
        # An element left open inside this one (HTML lets `<p>` and `<li>` close implicitly) closes with it.
        for depth in range(len(self._open) - 1, -1, -1):
            if self._open[depth][0] == tag:
                del self._open[depth:]
                break
        if (tag in BLOCK or tag in VERBATIM) and not (self._open and self._open[-1][1]):
            self.flow.append(BOUNDARY)

    def handle_data(self, data: str) -> None:
        if not (self._open and self._open[-1][1]):
            self.flow.append(data)

    def handle_charref(self, name: str) -> None:
        self._reference(f"#{name}")

    def handle_entityref(self, name: str) -> None:
        self._reference(name)

    def _reference(self, name: str) -> None:
        # `&#36;` is how a page writes a literal dollar; any other reference is just its character.
        self.handle_data(LITERAL_DOLLAR if name in DOLLAR_REFERENCES else html.unescape(f"&{name};"))

    def unpaired_delimiters(self) -> list[str]:
        """Text around a math delimiter that did not pair. Arithmatex leaves the `$` in the text: a `$$` display
        that touches its paragraph renders as `$`, inline math, `$`, and an unclosed span keeps its `$`."""
        runs: list[object] = []
        for item in self.flow:
            if isinstance(item, str) and runs and isinstance(runs[-1], str):
                runs[-1] += item
            else:
                runs.append(item)
        found = []
        for at, run in enumerate(runs):
            if not isinstance(run, str):
                continue
            text = ESCAPED.sub(LITERAL_DOLLAR, run)
            if "$" not in text:
                continue
            before_math = at + 1 < len(runs) and runs[at + 1] is None and text.endswith("$")
            after_math = at > 0 and runs[at - 1] is None and text.startswith("$")
            if before_math or after_math or DELIMITER.search(text):
                found.append(" ".join(run.replace(LITERAL_DOLLAR, "$").split())[:120])
        return found
