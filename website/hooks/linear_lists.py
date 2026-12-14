"""Split Markdown lists into their items in linear time, as Python-Markdown does from 3.11.4.

The site pins Markdown 3.10.3. Its `OListProcessor.get_items`, which `UListProcessor`
inherits, adds each line to its item with `str.format`, copying the whole item every
time, so a list item holding a long nested list costs the square of its length. The
nav that `autoform render` writes is such an item: its Mathematics entry holds
nearly every line of SUMMARY.md, and mkdocs-literate-nav read it for over four hours
on a GitHub runner, until the job's time limit stopped the build.

Markdown 3.11.4 collects each item's lines in a list and joins them once. This hook
gives 3.10.3 that method (adapted from Python-Markdown's markdown/blockprocessors.py,
BSD 3-Clause; see NOTICE). It splits every block into the same items, in the same
order, so the nav and the pages are unchanged. The pin stays because 3.11's other
changes alter what some pages print. On any other version the hook changes nothing:
remove it once the pin moves to 3.11.4 or later.
"""

from __future__ import annotations

import re

import markdown
from markdown.blockprocessors import OListProcessor

# The Markdown release whose quadratic method this replaces.
MARKDOWN_VERSION = "3.10.3"


def get_items(self: OListProcessor, block: str) -> list[str]:
    """Break a block into list items, keeping each item's lines in a list until the end."""

    items: list[list[str]] = []
    for line in block.split("\n"):
        m = self.CHILD_RE.match(line)
        if m:
            # A new list item. The first one gives an ordered list its start.
            if not items and self.TAG == "ol":
                INTEGER_RE = re.compile(r"(\d+)")
                self.STARTSWITH = INTEGER_RE.match(m.group(1)).group()
            items.append([m.group(3)])
        elif self.INDENT_RE.match(line):
            # An indented (possibly nested) item.
            if items[-1][0].startswith(" " * self.tab_length):
                # The previous item was indented too: this line continues it.
                items[-1].append(line)
            else:
                items.append([line])
        else:
            # Another line of the previous item.
            items[-1].append(line)
    return ["\n".join(lines) for lines in items]


def on_config(config):
    """Install the method before mkdocs-literate-nav reads the nav (in `on_files`)."""

    if markdown.__version__ == MARKDOWN_VERSION:
        OListProcessor.get_items = get_items
