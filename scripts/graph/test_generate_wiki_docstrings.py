"""An article's statement is its declaration's own docstring, never source above it."""

from __future__ import annotations

import re
import tempfile
import unittest
import unittest.mock
from pathlib import Path
from unittest.mock import patch

from scripts.graph import extract_v2_lean_dependencies as dependencies
from scripts.graph import generate_wiki as wiki
from scripts.graph import sync_wiki as sync
from autoform_cli.lean import index_project


def doc(source: str) -> str | None:
    lines = source.strip("\n").splitlines()
    return wiki.docstring_before(lines, len(lines) - 1)


class DocstringBefore(unittest.TestCase):
    def test_docstring(self) -> None:
        self.assertEqual(doc("/-- A group. -/\ndef G := 1"), "A group.")

    def test_multiline_docstring_and_attribute(self) -> None:
        self.assertEqual(doc("/-- First line.\n\nSecond paragraph. -/\n@[simp]\ntheorem t : True := trivial"),
                         "First line.\n\nSecond paragraph.")

    def test_nested_comment_inside_docstring(self) -> None:
        self.assertEqual(doc("/-- Uses /- nested -/ text. -/\ndef G := 1"), "Uses /- nested -/ text.")

    def test_section_heading_is_not_a_docstring(self) -> None:
        # The scan used to run up from the heading to the earlier docstring, publishing the code between.
        source = "/-- Push budget. -/\ndef pushBound := 1\n\ntheorem p : True := trivial\n\n/-! ## Monotonicity -/\n\ntheorem eval_mono : True := trivial"
        self.assertIsNone(doc(source))

    def test_plain_comment_is_not_a_docstring(self) -> None:
        self.assertIsNone(doc("/-- Earlier. -/\ndef a := 1\n/- A remark. -/\ndef b := 2"))

    def test_multiline_heading_is_not_a_docstring(self) -> None:
        self.assertIsNone(doc("/-- Earlier. -/\ndef a := 1\n/-!\n## Section\n\nProse.\n-/\ndef b := 2"))

    def test_no_comment(self) -> None:
        self.assertIsNone(doc("def a := 1\n\ndef b := 2"))

    def test_declarations_in_a_mutual_block_are_found(self) -> None:
        source = "mutual\n  /-- Sigma sets. -/\n  def IsSigma : Nat → Prop := fun _ => True\nend"
        lines = source.splitlines()
        found = [(number, match.group("kw"), match.group("name")) for number, match in wiki.declaration_lines(lines)]
        self.assertEqual(found, [(2, "def", "IsSigma")])
        self.assertEqual(wiki.docstring_before(lines, 2), "Sigma sets.")

    def test_a_documented_example_in_a_mutual_docstring_is_no_declaration(self) -> None:
        # Lean nests block comments, so the example's own docstring and definition stay inside the outer one.
        lines = ("mutual\n  /-- Documentation with a nested example.\n  /-- Example only. -/\n  def fake : Nat := 0\n"
                 "  -/\n  def real : Nat := 0\nend").splitlines()
        found = [(number, match.group("name")) for number, match in wiki.declaration_lines(lines)]
        self.assertEqual(found, [(5, "real")])

    def test_text_in_comments_is_no_declaration_and_strings_are_no_comments(self) -> None:
        lines = ('/-!\ntheorem not_code : True := trivial\n-/\ndef s : String := "/-"\n'
                 "-- def commented : Nat := 0\ndef t : Nat := 1").splitlines()
        found = [(number, match.group("name")) for number, match in wiki.declaration_lines(lines)]
        self.assertEqual(found, [(3, "s"), (5, "t")])
        self.assertEqual(len(wiki.code_lines(lines)), len(lines))

    def test_literals_spanning_lines_hide_comment_markers_and_declarations(self) -> None:
        # Lean strings may span lines; a comment marker or a declaration-looking line inside one is text.
        lines = ('/-- A multi-line string containing comment markers as literal characters. -/\n'
                 'def text : String := "first line\n/- literal characters\nlast line"\n\n'
                 '/-- The real value after the string. -/\ndef real : Nat := 1').splitlines()
        self.assertEqual([(n, m.group("name")) for n, m in wiki.declaration_lines(lines)], [(1, "text"), (6, "real")])
        lines = 'def s : String := "a\ndef fake : Nat := 0\nb"\ndef t : Nat := 1'.splitlines()
        self.assertEqual([(n, m.group("name")) for n, m in wiki.declaration_lines(lines)], [(0, "s"), (3, "t")])

    def test_characters_raw_strings_and_primes_are_read_as_lean_reads_them(self) -> None:
        lines = ("def q : Char := '\"'\ndef h2 : Nat := f' 0 -- \"\ndef r : String := r#\"/- no comment\"#\n"
                 'def e : String := "a\\"/-"\ntheorem x\' : True := trivial').splitlines()
        self.assertEqual([m.group("name") for _, m in wiki.declaration_lines(lines)], ["q", "h2", "r", "e", "x'"])

    def test_terms_embedded_in_interpolated_strings_are_code(self) -> None:
        # The term in `s!"{...}"` is code: its own string may hold a comment marker, and a `sorry` in it counts.
        lines = ('def rendered : String := s!"{("/-" : String)}"\n\n/-- The real value. -/\ndef real : Nat := 1').splitlines()
        self.assertEqual([m.group("name") for _, m in wiki.declaration_lines(lines)], ["rendered", "real"])
        self.assertRegex(wiki.without_comments('def unfinished : String := s!"{(sorry : Nat)}"\n'), r"\bsorry\b")
        lines = ('def a : String := s!"x {f "{" ++ g {y := 1}} \\{ z"\ndef e : M Unit := throwError "bad {("/-" : String)}"\n'
                 'def p : String := panic! "{"\ndef b : Nat := 1').splitlines()
        self.assertEqual([m.group("name") for _, m in wiki.declaration_lines(lines)], ["a", "e", "p", "b"])

    def test_interpolation_follows_the_tokens_before_a_string(self) -> None:
        # Lean interpolates a string after s!, m!, f!, throwError, throwErrorAt <term>, dbg_trace and trace[...],
        # whatever whitespace or comments come between; every other string, panic!'s included, is ordinary.
        interpolated = ['s! "{(sorry : Nat)}"', 's!\n  "{(sorry : Nat)}"', 's! /- note -/ "{(sorry : Nat)}"',
                        's! -- note\n "{(sorry : Nat)}"', 'm!"{(sorry : Nat)}"', 'f!"{(sorry : Nat)}"',
                        'throwError "x {(sorry : Nat)}"', 'throwErrorAt stx "x {(sorry : Nat)}"',
                        'throwErrorAt (f x) "x {(sorry : Nat)}"', 'dbg_trace "{(sorry : Nat)}"; 1',
                        'trace[Meta.debug] "{(sorry : Nat)}"', 's!"{s!"{(sorry : Nat)}"}"',
                        's! /- ' + "a long note " * 60 + '-/ "{(sorry : Nat)}"', 's!' + " " * 500 + '\n' * 50 + '"{(sorry : Nat)}"',
                        'throwErrorAt /- ' + "x" * 600 + ' -/ stx -- ' + "y" * 600 + '\n "{(sorry : Nat)}"']
        ordinary = ['"{(sorry : Nat)}"', 'panic!"{(sorry : Nat)}"', 'panic! "{(sorry : Nat)}"', 'xs!"{(sorry : Nat)}"',
                    '-- s!\n "{(sorry : Nat)}"', '"s!" ++ "{(sorry : Nat)}"']
        for value in interpolated:
            with self.subTest(value=value):
                self.assertRegex(wiki.without_comments(f"def a := {value}\n"), r"\bsorry\b")
        for value in ordinary:
            with self.subTest(value=value):
                self.assertNotRegex(wiki.without_comments(f"def a := {value}\n"), r"\bsorry\b")
        for value in ('panic!"{"', 'panic! "{"', 's! "{("/-" : String)}"', 's!\n  "{("/-" : String)}"'):
            with self.subTest(value=value):
                lines = f"def o : String := {value}\n/-- The real value. -/\ndef real : Nat := 1".splitlines()
                self.assertEqual([m.group("name") for _, m in wiki.declaration_lines(lines)], ["o", "real"])

    def test_sorry_in_a_nested_comment_or_a_string_is_no_proof_hole(self) -> None:
        text = '/- /- -/ sorry -/\ntheorem a : True := by exact "sorry" |> fun _ => trivial\n'
        self.assertNotRegex(wiki.without_comments(text), r"\bsorry\b")
        self.assertEqual(wiki.without_comments(text).count("\n"), text.count("\n"))

    def test_indented_prose_outside_a_mutual_block_is_no_declaration(self) -> None:
        source = ("/-- A result.\n  theorem: decidable iff r.e. and co-r.e.\n  lemma with that bound; -/\n"
                  "theorem t : True := trivial\n\nnamespace N\n  def indented : Nat := 1\nend N")
        found = [(number, match.group("name")) for number, match in wiki.declaration_lines(source.splitlines())]
        self.assertEqual(found, [(3, "t")])


    def test_docstring_above_a_multiline_to_additive_attribute(self) -> None:
        # The attribute holds the additive declaration's own docstring; the declaration's is above it.
        source = ("/-- Canonical isomorphism. -/\n@[to_additive\n/-- Additive canonical isomorphism. -/]\n"
                  "noncomputable def e : Nat := 1")
        self.assertEqual(doc(source), "Canonical isomorphism.")

    def test_docstring_above_a_multiline_deprecated_attribute(self) -> None:
        source = "/-- Old name. -/\n@[deprecated foo\n  (since := \"2025-01-01\")]\ntheorem t : True := trivial"
        self.assertEqual(doc(source), "Old name.")

    def test_a_bracketed_line_that_is_no_attribute_ends_the_scan(self) -> None:
        self.assertIsNone(doc("/-- Earlier. -/\ndef a := [1,\n  2]\ndef b := 2"))

    def test_an_indented_declaration_found_by_the_index_counts(self) -> None:
        # Top-level commands may be indented, as under `open ... in`; the index tells them from prose.
        lines = "open Cardinal in\n\n /-- A tree. -/\n def IsTreeAt : Prop := True".splitlines()
        found = [(number, match.group("name")) for number, match in wiki.declaration_lines(lines, {4})]
        self.assertEqual(found, [(3, "IsTreeAt")])
        self.assertEqual(wiki.docstring_before(lines, 3), "A tree.")
        self.assertEqual(list(wiki.declaration_lines(lines)), [])


class SafeMathMarkdown(unittest.TestCase):
    def test_plain_text_math_is_not_a_link(self) -> None:
        self.assertEqual(wiki.safe_math_markdown("⟨f,g⟩ = ∑ [x^{λ+δ}](a_δ f) [x^{λ+δ}](a_δ g)."),
                         "⟨f,g⟩ = ∑ [x^{λ+δ}] (a_δ f) [x^{λ+δ}] (a_δ g).")

    def test_links_stay_links(self) -> None:
        text = "See [the paper](https://arxiv.org/abs/1), [above](#proof) and [the group](../groups/group.md#def)."
        self.assertEqual(wiki.safe_math_markdown(text), text)

    def test_math_spans_are_left_to_the_math_renderer(self) -> None:
        self.assertEqual(wiki.safe_math_markdown("$[a](b) <c$"), "$[a](b) \\lt c$")

    def test_plain_text_math_reads_as_no_markup_the_site_refuses(self) -> None:
        # A brace would open an attribute list, a `<` before a letter an HTML tag: the site would show the page as
        # typed.
        self.assertEqual(wiki.escaped_markdown("satisfies z•_{rec}x=z•_X x."), "satisfies z•\\_\\{rec\\}x=z•\\_X x.")
        self.assertEqual(wiki.escaped_markdown("IsZero(K^j) for every j<a or j>b."),
                         "IsZero(K^j) for every j< a or j>b.")
        # Formulas, code spans and braces already escaped are left as they are.
        for text in ("for $x_{n+1} < a$", "with `Finset.sum {x | p x}`", "the set \\{1, 2\\}", "a < b and b <= c",
                     "\\begin{definition}[Erosion]\nLet $\\mathcal{B}$ hold.\n\\end{definition}",
                     "see <https://example.org/a.pdf> or <mail@example.org>", "a <!-- note {x} --> here",
                     "~~~\nfun {x} => x <y\n~~~", "```lean\ndef f {α} : α → α := id\n```",
                     "\\begin{aligned}\\begin{aligned}a_{1}\\end{aligned}\\end{aligned}"):
            with self.subTest(text=text):
                self.assertEqual(wiki.escaped_markdown(text), text)

    def test_an_underscore_of_plain_text_math_is_no_emphasis(self) -> None:
        # Where Markdown would open or close emphasis on it, an underscore of plain-text math is escaped.
        self.assertEqual(wiki.escaped_markdown("∑_{i_0,…,i_n}X_{i_0,i_1} and (XB_1)_{ij} and z•_X x"),
                         "∑\\_\\{i_0,…,i_n\\}X\\_\\{i_0,i_1\\} and (XB_1)\\_\\{ij\\} and z•\\_X x")
        # Not inside a word, nor where prose means emphasis, nor one escaped already, nor in a formula or code.
        for text in ("E_R and snake_case and __init__", "see _Annals of Math_. and (_this_)", "a \\_ b",
                     "$x_{i}$ and `f_{x}`", "“_important_” and _see `x`_ now"):
            self.assertEqual(wiki.escaped_markdown(text), text)
        # As the site renders them.
        from autoform_cli.ui.publishable import SITE_EXTENSION_CONFIGS, SITE_EXTENSIONS, markdown_renderer
        parser = markdown_renderer.Markdown(extensions=list(SITE_EXTENSIONS), extension_configs=SITE_EXTENSION_CONFIGS)
        self.assertNotIn("<em>", parser.convert(wiki.escaped_markdown("∑_{i_0,…,i_n}X_{i_0,i_1}")))
        parser.reset()
        self.assertIn("<em>Annals</em>", parser.convert(wiki.escaped_markdown("see _Annals_. here")))

    def test_an_asterisk_of_plain_text_math_is_no_emphasis(self) -> None:
        self.assertEqual(wiki.escaped_markdown("log(χ̄*_A + n)) with χ̄*_B and G*H*K"),
                         "log(χ̄\\*\\_A + n)) with χ̄\\*\\_B and G\\*H\\*K")
        for text in ("**Title.** The statement", "a * b and *word*", "* item\n* other", "“_x_” and **bold**",
                     "See _What Is Mathematics?_."):
            self.assertEqual(wiki.escaped_markdown(text), text)

    def test_a_formula_and_a_link_stay_whole_while_other_prose_is_repaired(self) -> None:
        self.assertEqual(wiki.escaped_markdown("j<a and $x_{n}=\\text{https://example.org}$"),
                         "j< a and $x_{n}=\\text{https://example.org}$")
        link = '[the second edition](https://example.org/book "Second edition")'
        self.assertEqual(wiki.escaped_markdown(f"{link} and j<a"), f"{link} and j< a")
        self.assertEqual(wiki.publishable(link), link)
        self.assertEqual(wiki.escaped_markdown("*see `x` now* and j<a"), "*see `x` now* and j< a")
        # A product's star before a group is no emphasis.
        self.assertEqual(wiki.escaped_markdown("j<a.\n\nExpand a*(b+c) + d*(e+f)."),
                         "j< a.\n\nExpand a\\*(b+c) + d\\*(e+f).")
        # Italics that close before a group stay.
        text = "j<a.\n\nLet *f*(x) and *g*(x) be the two coordinate maps."
        self.assertEqual(wiki.escaped_markdown(text), text.replace("j<a", "j< a"))

    def test_a_text_the_site_refuses_is_repaired_wherever_its_markup_is(self) -> None:
        # The check reads the text as written: what looks like a formula between two amounts hides nothing.
        text = "costs $5 then ∑_{i}X_{i,j} and $10"
        self.assertTrue(wiki.site_refuses(wiki.kept_markdown(text)))
        self.assertFalse(wiki.site_refuses(wiki.safe_math_markdown(text)))

    def test_only_what_the_site_refuses_is_escaped(self) -> None:
        # What the site publishes stays as written; what it refuses is escaped, if that is what it then publishes.
        for text in ("the set {1, 2} and B_{n+1}", "a < b and $x_{i}$", "see _Annals_ and z•_X"):
            self.assertFalse(wiki.site_refuses(text))
            self.assertEqual(wiki.safe_math_markdown(text), text)
        self.assertTrue(wiki.site_refuses("Restricted twofold sumset of {0, 1, 2}", heading=True))
        self.assertEqual(wiki.safe_math_markdown("Restricted twofold sumset of {0, 1, 2}", heading=True),
                         "Restricted twofold sumset of \\{0, 1, 2\\}")
        # Nor does a text change that the escapes would not get published.
        with unittest.mock.patch.object(wiki, "site_refuses", return_value=True):
            self.assertEqual(wiki.safe_math_markdown("x {y}"), "x {y}")

    def test_a_long_docstring_is_read_in_time(self) -> None:
        # Deep indentation or many quote markers before no fence, and runs of marks nothing closes, are read in time
        # linear in their length (or close to it), not in every way of splitting them.
        import time
        for text in (" " * 40 + "a diagram {x}", "> " * 40 + "a quote {x}", "\t1. " * 40 + "{x}",
                     "{x}\n" + "    " * 20 + "code\n" * 2000, "`" * 20000 + " {x}", "<!--" * 5000 + " {x}",
                     "\\begin{x}" * 5000 + " {y}", "$$a " * 5000 + "{x}", "```\n" * 5000 + "{x}",
                     "".join("`" * (i % 7 + 1) + "a " for i in range(5000)) + "{x}"):
            started = time.monotonic()
            wiki.escaped_markdown(text)
            wiki.kept_markdown(text)
            self.assertLess(time.monotonic() - started, 2, text[:40])

    def test_code_spans_are_read_as_the_site_reads_them(self) -> None:
        # As Python-Markdown's BACKTICK_RE, which the site renders with: a run closes at the next run of its length,
        # and a run that none closes in full opens with fewer backticks, the rest shown as code.
        from autoform_cli.ui.publishable import SITE_EXTENSION_CONFIGS, SITE_EXTENSIONS, markdown_renderer
        parser = markdown_renderer.Markdown(extensions=list(SITE_EXTENSIONS), extension_configs=SITE_EXTENSION_CONFIGS)
        for text in ("see ``a`b`` here", "``[x](y)` here", "``a_{b}` here", "`a``b` here", "\\``a` here",
                     "``[x](y)` and ``a_{b}` and j", "``[x](y)` here.\n\n``a_{b}` and j",
                     "\\\\`a` here", "``` a ` b `` c ` here", "`a\n\nb` here"):
            parser.reset()
            shown = re.findall(r"<code>(.*?)</code>", parser.convert(text), re.S)
            # A span's opening has as many backticks as its closing; any more before them are code.
            closing = [len(text[:end]) - len(text[:end].rstrip("`")) for _, end in wiki.code_spans(text)]
            mine = [text[begin + k : end - k].strip() for (begin, end), k in zip(wiki.code_spans(text), closing)]
            self.assertEqual([code.replace("&amp;", "&") for code in shown], mine, text)
        # What the site shows as code is not edited when other prose is repaired.
        self.assertEqual(wiki.kept_markdown("``[x](y)` here"), "``[x](y)` here")
        self.assertEqual(wiki.escaped_markdown("``[x](y)` here.\n\n``a_{b}` and j<a"),
                         "``[x](y)` here.\n\n``a_{b}` and j< a")

    def test_code_and_comments_are_read_in_source_order(self) -> None:
        # Whichever opens first takes the text to its end; a delimiter inside it opens nothing.
        self.assertEqual(wiki.escaped_markdown("An <!-- unused ` here --> example `f_{n}` and j<a."),
                         "An <!-- unused ` here --> example `f_{n}` and j< a.")
        self.assertEqual(wiki.escaped_markdown("Use `<!--` when j<a or j>b, and `-->` to close."),
                         "Use `<!--` when j< a or j>b, and `-->` to close.")
        self.assertFalse(wiki.site_refuses(wiki.safe_math_markdown("Use `<!--` when j<a or j>b, and `-->` to close.")))

    def test_environments_are_paired_in_one_reading(self) -> None:
        import itertools, time
        names = ["".join(letters) for letters in itertools.islice(itertools.product("abcdefghij", repeat=4), 3000)]
        text = "".join(f"\\begin{{{name}}}x_{{1}}\\end{{{name}}} " for name in names) + "{y}"
        started = time.monotonic()
        self.assertEqual(wiki.escaped_markdown(text), text[:-3] + "\\{y\\}")
        self.assertLess(time.monotonic() - started, 2)

    def test_what_the_site_shows_or_follows_as_written_stays(self) -> None:
        # Links' destinations, reference definitions and URLs, which the site follows, and code in any block, which it
        # shows as typed.
        for text in ("[Tatum]: https://phys.libretexts.org/Bookshelves/Astronomy_(Tatum)\n",
                     "see [the page](https://en.wikipedia.org/wiki/Foo_(bar))", "at https://x.org/a_{b}",
                     "- item\n\n  ```\n  f {x} <y\n  ```\n", "> ~~~\n> a {b}\n> ~~~\n", "para\n\n    code {x} <y\n"):
            self.assertEqual(wiki.escaped_markdown(text), text)
        # A dollar that opens no formula, as the math renderer reads its dollars, takes none of the code after it.
        self.assertEqual(wiki.escaped_markdown("costs $5 and `x<a` and $y_{n}<b$"),
                         "costs $5 and `x<a` and $y_{n}\\lt b$")
        self.assertEqual(wiki.escaped_markdown("cost $5\n\nand later $ x$ {y}"), "cost $5\n\nand later $ x$ \\{y\\}")

    def test_code_comes_before_formulas(self) -> None:
        # A dollar in a code span opens no formula: the formula after it is still one.
        self.assertEqual(wiki.escaped_markdown("costs `$3` and then $x_{k}<a$ in z_{k}"),
                         "costs `$3` and then $x_{k}\\lt a$ in z\\_\\{k\\}")
        # Nor does link-like text in code change.
        self.assertEqual(wiki.escaped_markdown("use `[a](b)` here"), "use `[a](b)` here")

    def test_the_site_shows_such_a_page(self) -> None:
        from autoform_cli.ui.publishable import publishable_article
        # Docstrings of three pages the fourth graph-sync batch wrote, which the site showed as typed.
        refused = [
            "Let R be a ring in universe r and E_R=R⊗_ℤRᵒᵖ. Let X be an E_R-module with carrier in an\nindependent "
            "universe v. For every z∈E_R and x∈X, the action reconstructed from the endpoint\nrestrictions satisfies "
            "z•_{rec}x=z•_X x. The identity holds for all tensor scalars, extending\nthe pure-tensor formula by "
            "additivity.",
            "The last face sends X⊗B_1⊗⋯⊗B_{n+1} to\n(B_{n+1}X)⊗B_1⊗⋯⊗B_n, using entries\n∑_p(B_{n+1})_{ip}•X_{pj}.",
            "For a category C with zero morphisms and an integer cochain complex K, CochainComplex.bounded\nC K is "
            "equivalent to existence of integers a,b such that IsZero(K^j) for every j<a or j>b.",
        ]
        for prose in refused:
            with self.subTest(prose=prose[:40]):
                self.assertTrue(publishable_article(f"# Result\n\n{prose}\n")[1])
                self.assertEqual(publishable_article(f"# Result\n\n{wiki.safe_math_markdown(prose)}\n")[1], ())
        # A title and a source, which the page writes as they are otherwise, are kept so too.
        target = wiki.Target(
            book="MathlibExt", idx=0, title="Restricted twofold sumset of {0, 1, 2}", slug="result",
            location="Geometry", description="A result.", declaration="theorem", lean="Falconer.result", statement=True,
            proof=True,
            names=["Falconer.result"], citations=["Sutherland, p. 3: \"σₖ(n) = ∑_{d|n} dᵏ\" and \"q = e^{2πiτ}\""],
            module=("MathlibExt", "Geometry", "Falconer"), path=wiki.ROADMAP / "Geometry/result.md")
        self.assertEqual(publishable_article(wiki.render_target(target, None).split("---\n\n", 1)[-1])[1], ())
        # Nor does the site refuse what keeps plain-text math from being a link.
        page = f"# Result\n\n{wiki.safe_math_markdown('∑ [x^{λ+δ}](a_δ f).')}\n"
        self.assertEqual(publishable_article(page)[1], ())


class NameTitle(unittest.TestCase):
    """A page whose docstring opens with no bold title takes its title from its declaration's name."""

    def check(self, cases: dict[str, str], declared=(), folder=()) -> None:
        for name, title in cases.items():
            with self.subTest(name=name):
                self.assertEqual(wiki.name_title(name.split(".")[-1], name, declared, folder), title)

    def test_a_verdict_name_gives_what_it_states(self) -> None:
        self.check({
            "Ext.conjecture_refuted": "Negation of Ext",
            "Ext.NonsoficWanted.nonsoficGroupExistence_holds": "Nonsofic Group Existence",
            "Ext.upper_bound_of_degree_holds": "Upper bound of degree",
            "Ext.ErdosProblem1Wanted.erdos_sumset_refuted": "Negation of Erdos sumset",
        })

    def test_a_generic_verdict_is_titled_by_its_namespace(self) -> None:
        self.check({
            "MathlibExt.Algebra.KotheConjectureWanted.conjecture_refuted": "Negation of Kothe Conjecture",
            "MathlibExt.Algebra.ErdosProblem920Wanted.conjecture_holds": "Erdos Problem 920",
            "MathlibExt.Analysis.ZhaoBound.statement_holds": "Zhao Bound",
            "MathlibExt.Analysis.ZhaoBound.Statement_refuted": "Negation of Zhao Bound",
            "MathlibExt.Analysis.TwoPartWanted.conjecture_two_holds": "Two Part (conjecture two)",
            "MathlibExt.Analysis.TwoPartWanted.question2_refuted": "Negation of Two Part (question 2)",
            "MathlibExt.Analysis.TwoPartWanted.conjectureII_refuted": "Negation of Two Part (conjecture ii)",
            "conjecture_refuted": "Negation of Conjecture",  # no namespace to stand for it
        })

    def test_a_remainder_that_only_starts_like_a_generic_one_is_its_own(self) -> None:
        self.check({
            "Ext.ZWanted.statement_of_bound_holds": "Statement of bound",
            "Ext.ZWanted.problem2017Bound_refuted": "Negation of Problem 2017 Bound",
            "Ext.ZWanted.conjectureWeak_holds": "Conjecture Weak",
            "Ext.ZWanted.mainClaim_holds": "Main Claim",
        })

    def test_a_number_is_split_from_a_word_but_not_from_a_code(self) -> None:
        self.check({
            "Ext.ErdosProblem960Question2Wanted.conjecture_refuted": "Negation of Erdos Problem 960 Question 2",
            "Ext.LittlewoodL1ConjectureWanted.conjecture_holds": "Littlewood L1 Conjecture",
            "Ext.OeisA357513Wanted.a357513_supercongruence_holds": "A357513 supercongruence",
            "Ext.Groups.mathieu23Construction_holds": "Mathieu 23 Construction",
            "Ext.Groups.finitelyManyPSL2_holds": "Finitely Many PSL2",
            "Ext.AMR22Problem2017Wanted.conjecture_refuted": "Negation of AMR22 Problem 2017",
        })

    def test_a_claim_beside_its_own_proposition_repeats_its_title(self) -> None:
        # `X_holds` in a module that also declares `X` (the proposition it asserts, whose page is "X"), in any
        # namespace, is "X (claim)", with X's title exactly; its negation and a generic remainder need no mark.
        declared = {"fourPropAll", "fourPropAll_holds", "conjecture", "conjecture_holds", "Mathieu23Polynomial"}
        self.check({
            "Ext.ConvWanted.fourPropAll_holds": "Four Prop All (claim)",
            "Ext.ConvWanted.fourPropAll_refuted": "Negation of Four Prop All",
            "Ext.KotheConjectureWanted.conjecture_holds": "Kothe Conjecture",
            "Ext.InverseGaloisWanted.Mathieu23Polynomial_holds": "Mathieu23 Polynomial (claim)",
        }, declared)
        self.check({"Ext.OtherWanted.fourPropAll_holds": "Four Prop All"}, {"fourPropAll_holds"})

    def test_a_title_repeating_its_folder_is_a_claim(self) -> None:
        folder = ("Oeis A113255", "Erdos Problem920")
        self.check({
            "Ext.OeisA113255Wanted.conjecture_holds": "Oeis A113255 (claim)",
            "Ext.OeisA113255Wanted.conjecture_refuted": "Negation of Oeis A113255",
            "Ext.OeisA113255Wanted.square_terms_holds": "Square terms",
            "Ext.ErdosProblem920Wanted.conjecture_holds": "Erdos Problem 920 (claim)",
            "Ext.OEISWanted.oeis_a113255_holds": "Oeis a113255 (claim)",
        }, folder=folder)

    def test_other_names_are_humanized_as_before(self) -> None:
        for name in ("plain_statement", "refuted_count", "holds_of_le", "holds", "refuted", "_holds", "_refuted",
                     "upperBound", "x_refuted_twice", "conjecture", "statement_of_bound", "problem2017Bound"):
            with self.subTest(name=name):
                self.assertEqual(wiki.name_title(name, f"Ext.SomeWanted.{name}", {name}, (wiki.humanize(name),)),
                                 wiki.humanize(name))
                self.assertEqual(wiki.name_title(name), wiki.humanize(name))


# A title whose formula holds a LaTeX environment, as on NumberTheory/modular-forms-q-series/hecke-operators.
HECKE = r"Agreement of $[\Gamma_0(N) \begin{pmatrix}1 & 0\\ 0 & p\end{pmatrix} \Gamma_0(N)]_k$"


class TitleBrackets(unittest.TestCase):
    """A title's square brackets show as written, in its page's heading and in a link to the page, and open no link."""

    def test_a_heading_keeps_its_brackets_unless_they_could_open_a_link(self) -> None:
        from autoform_cli.markdown import page_title
        from autoform_cli.ui.publishable import publishable_article

        cases = {  # title: (heading, what the site shows)
            "Regret for costs in [a, b]": ("Regret for costs in [a, b]", "Regret for costs in [a, b]"),
            "Lengths lie in $[0, 1]$": ("Lengths lie in $[0, 1]$", r"Lengths lie in \([0, 1]\)"),
            "The half-open $[0, n)$ and [0, 1)": ("The half-open $[0, n)$ and [0, 1)",
                                                  r"The half-open \([0, n)\) and [0, 1)"),
            "Regret on `[a, b]`": ("Regret on `[a, b]`", "Regret on [a, b]"),
            "The word `R[w]` is reduced": ("The word `R[w]` is reduced", "The word R[w] is reduced"),
            # A link the site follows stays one; the brackets beside it show as written.
            "Bound on [0, 1] ([Hoeffding](https://example.org/h))": (
                "Bound on [0, 1] ([Hoeffding](https://example.org/h))", "Bound on [0, 1] (Hoeffding)"),
            # Brackets that could open a link, an image, a footnote or a wikilink are escaped, in prose only.
            "See [a](b) on $[0, 1]$": (r"See \[a\](b) on $[0, 1]$", r"See [a](b) on \([0, 1]\)"),
            "The [[7, 1, 3]] code": (r"The \[\[7, 1, 3\]\] code", "The [[7, 1, 3]] code"),
            "Image ![x](y.png)": (r"Image !\[x\](y.png)", "Image ![x](y.png)"),
            "Note[^1] on [a, b]": (r"Note\[^1\] on \[a, b\]", "Note[^1] on [a, b]"),
            # A formula is read whole, a LaTeX environment in it included: the site reads no display math in a heading.
            HECKE: (HECKE, r"Agreement of \(" + HECKE[14:-1] + r"\)"),
        }
        for title, (heading, shown) in cases.items():
            with self.subTest(title=title):
                self.assertEqual(wiki.title_heading(title), heading)
                page = f"# {heading}\n\nA statement.\n"
                self.assertEqual(page_title(page), shown)
                self.assertEqual(publishable_article(page)[1], ())
        # A page that defines a link reference could make a bracketed run of its heading a link, its brackets gone.
        body = "\n\nA statement.\n\n[1]: https://example.org/one\n"
        self.assertEqual(page_title("# Bound [1]" + body), "Bound 1")
        self.assertEqual(wiki.title_heading("Bound [1]", body), r"Bound \[1\]")
        self.assertEqual(page_title("# " + wiki.title_heading("Bound [1]", body) + body), "Bound [1]")

    def test_a_label_escapes_the_brackets_of_its_prose_only(self) -> None:
        from autoform_cli.markdown import render_tree

        cases = {  # title: (label, what the link shows)
            "Regret for costs in [a, b]": (r"Regret for costs in \[a, b\]", "Regret for costs in [a, b]"),
            "The interval [0, 1) is half-open": (r"The interval \[0, 1) is half-open",
                                                 "The interval [0, 1) is half-open"),
            # Code and math as written: a backslash would show in code and change the formula.
            "Regret on `[a, b]`": ("Regret on `[a, b]`", "Regret on [a, b]"),
            "The word `R[w]` is reduced": ("The word `R[w]` is reduced", "The word R[w] is reduced"),
            "Comparators inside $[0, n)$": ("Comparators inside $[0, n)$", r"Comparators inside \([0, n)\)"),
            "On $(0,1]$": ("On $(0,1]$", r"On \((0,1]\)"),
            HECKE: (HECKE, r"Agreement of \(" + HECKE[14:-1] + r"\)"),
            # A heading's escapes are not escaped again; a link in the title shows as written.
            r"The \[\[7, 1, 3\]\] code": (r"The \[\[7, 1, 3\]\] code", "The [[7, 1, 3]] code"),
            "Bound ([Hoeffding](https://example.org/h))": (r"Bound (\[Hoeffding\](https://example.org/h))",
                                                           "Bound ([Hoeffding](https://example.org/h))"),
        }
        for title, (label, shown) in cases.items():
            with self.subTest(title=title):
                self.assertEqual(wiki.link_text(title), label)
                tree = render_tree(f"- [{label}](page.md)\n")
                links = list(tree.iter("a"))
                self.assertEqual([link.get("href") for link in links], ["page.md"])
                self.assertEqual("".join(links[0].itertext()), shown)
                self.assertEqual("".join(next(tree.iter("li")).itertext()), shown)


class LabelRest(unittest.TestCase):
    """A bold run a docstring opens with is a label of its own when it ends with a stop or with its line."""

    def test_a_label_gives_what_follows_and_a_sentence_stays_whole(self) -> None:
        cases = {
            "**Conjecture holds.** Every nil ideal is nil.": "Every nil ideal is nil.",
            "**Conjecture holds**. Every nil ideal is nil.": "Every nil ideal is nil.",
            "**Conjecture holds**: every nil ideal is nil.": "Every nil ideal is nil.",
            "**Conjecture holds**\nEvery nil ideal is nil.": "Every nil ideal is nil.",
            "**Conjecture holds.**": "",
            "**Upper bound holds** only when n is even.": None,
            "**Upper bound holds.** only when n is even.": None,
        }
        for text, rest in cases.items():
            with self.subTest(text=text):
                self.assertEqual(wiki.label_rest(text, wiki.BOLD_TITLE.match(text)), rest)

    def test_a_page_shows_what_it_shows_and_the_description_keeps_the_whole_statement(self) -> None:
        target = wiki.Target(
            book="MathlibExt", idx=0, title="Kothe Conjecture", slug="conjecture-holds", location="Algebra",
            description="**Conjecture holds.** Every nil ideal is nil.", declaration="theorem", lean=None,
            statement=True, proof=False, names=[], path=wiki.ROADMAP / "Algebra/conjecture-holds.md",
            shown="Every nil ideal is nil.",
        )
        page = wiki.render_target(target, None)
        self.assertIn("# Kothe Conjecture\n\nEvery nil ideal is nil.\n", page)
        self.assertNotIn("Conjecture holds", page)
        self.assertEqual(target.description, "**Conjecture holds.** Every nil ideal is nil.")


class Citations(unittest.TestCase):
    def _page(self, citations: list[str]) -> str:
        target = wiki.Target(
            book="MathlibExt", idx=0, title="Result", slug="result", location="Geometry", description="A result.",
            declaration="theorem", lean="Falconer.result", statement=True, proof=True, names=["Falconer.result"],
            citations=citations, module=("MathlibExt", "Geometry", "Falconer"), path=wiki.ROADMAP / "Geometry/result.md",
        )
        return wiki.render_target(target, None)

    def test_an_article_without_citations_lists_no_sources(self) -> None:
        page = self._page([])
        self.assertNotIn("## Sources", page)
        self.assertNotIn("origin:", page)

    def test_a_plain_text_citation_is_listed_without_an_origin(self) -> None:
        page = self._page(["W. Rudin, Principles of Mathematical Analysis, Theorem 3.4."])
        self.assertIn("## Sources\n\n- W. Rudin, Principles of Mathematical Analysis, Theorem 3.4.\n", page)
        self.assertNotIn("origin:", page)

    def test_a_linked_citation_makes_the_article_cited(self) -> None:
        page = self._page(["[O. Gorodetsky, *Rigidity of averages*](https://arxiv.org/abs/2608.05191)."])
        self.assertIn("origin: cited\n", page)

    def test_a_bibliography_citation_keeps_the_locator_and_links_the_cited_edition(self) -> None:
        doc = ("A result.\n\n"
               "Source: [L. Tóth, *Proofs, generalizations and analogs of Menon's identity: a survey*\n"
               "(§1.1, (1.2), p. 3)][toth2021menon].")
        statement, citations = wiki.split_docstring(doc)
        self.assertEqual(statement, "A result.")
        page = self._page(citations)
        self.assertIn("origin: cited\n", page)
        self.assertIn("(§1.1, (1.2), p. 3)](<https://arxiv.org/pdf/2110.07271v1>)", page)
        self.assertNotIn("[toth2021menon]", page)
        from autoform_cli.ui.publishable import SITE_EXTENSION_CONFIGS, SITE_EXTENSIONS, markdown_renderer
        parser = markdown_renderer.Markdown(extensions=list(SITE_EXTENSIONS), extension_configs=SITE_EXTENSION_CONFIGS)
        self.assertIn('<a href="https://arxiv.org/pdf/2110.07271v1">', parser.convert(page))

    def test_a_local_markdown_reference_does_not_stop_page_generation(self) -> None:
        citation = "O. R. Pols, [*Stellar Structure and Evolution*][pols], §2.2."
        doc = (f"A result.\n\nSource: {citation}\n\n"
               "[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf")
        _, citations = wiki.split_docstring(doc)
        self.assertEqual(citations, [citation])
        self.assertIn(f"## Sources\n\n- {citation}\n", self._page(citations))

    def test_bibliography_links_resolve_alongside_local_references(self) -> None:
        citation = "[A local source][source]; [L. Tóth, *Menon's identity*][toth2021menon]."
        page = self._page([citation])
        self.assertIn("[A local source][source]", page)
        self.assertIn("[L. Tóth, *Menon's identity*](<https://arxiv.org/pdf/2110.07271v1>)", page)

    def test_citation_syntax_in_code_is_left_alone(self) -> None:
        example = "Use `[label][nonexistent2026]` in a docstring."
        self.assertEqual(wiki.resolve_citation(example), example)

    def test_link_syntax_in_code_is_no_link(self) -> None:
        self.assertNotIn("origin:", self._page(["INTEGERS 25 (2025), Section 1 (definition of `S^[m](n)`)."]))

    def test_internal_ids_alone_are_no_citation(self) -> None:
        doc = ("A group.\n\nSource: concept `jis_sem_000000000000000000000001`; source statements "
               "`jis_000000000000000000000002`, `jis_000000000000000000000003`.")
        self.assertEqual(wiki.split_docstring(doc), ("A group.", []))

    def test_a_citation_of_code_alone_stays(self) -> None:
        self.assertEqual(wiki.split_docstring("A group.\n\nSource: `Mathlib.GroupTheory.Sylow`."),
                         ("A group.", ["`Mathlib.GroupTheory.Sylow`."]))

    def test_a_citation_that_names_a_work_keeps_its_ids(self) -> None:
        citation = "Schork, lines 285-288 (concept `jis_sem_000000000000000000000001`)."
        self.assertEqual(wiki.split_docstring(f"A group.\n\nSource: {citation}"), ("A group.", [citation]))


# A docstring's Sources as a bulleted list, one item wrapped (as in #27007's upper bound).
BULLETED = """**Upper Bound holds.** For $n \\ge 1$, $H(n) = O(n^{3/2})$.

Sources:
- P. Erdős, "On combinatorial problems concerning a theorem of Ramsey and van der Waerden",
  Matematikai Lapok 14 (1963), 29–37: Theorem II, p. 31.
- T. F. Bloom, Erdős Problem #1028, <https://www.erdosproblems.com/1028>, accessed 2026-12-06.
- Formal Conjectures, `FormalConjectures/ErdosProblems/1028.lean`."""


class BulletedSources(unittest.TestCase):
    def test_each_item_is_a_citation_of_its_own(self) -> None:
        parts = wiki.docstring_parts(BULLETED)
        self.assertEqual(parts.citations, [
            'P. Erdős, "On combinatorial problems concerning a theorem of Ramsey and van der Waerden", Matematikai '
            "Lapok 14 (1963), 29–37: Theorem II, p. 31.",
            "T. F. Bloom, Erdős Problem #1028, <https://www.erdosproblems.com/1028>, accessed 2026-12-06.",
            "Formal Conjectures, `FormalConjectures/ErdosProblems/1028.lean`."])
        self.assertEqual(parts.statement, "**Upper Bound holds.** For $n \\ge 1$, $H(n) = O(n^{3/2})$.")

    def test_the_joined_form_is_kept_for_the_digest(self) -> None:
        # Earlier runs joined the whole list into one citation; the docstring digest still reads that form.
        joined = wiki.docstring_parts(BULLETED).joined_citations
        self.assertEqual(len(joined), 1)
        self.assertTrue(joined[0].startswith('- P. Erdős, "On combinatorial') and " - T. F. Bloom, " in joined[0])

    def test_the_page_lists_one_source_per_item(self) -> None:
        parts = wiki.docstring_parts(BULLETED)
        target = wiki.Target(
            book="MathlibExt", idx=0, title="Upper Bound holds", slug="upper-bound-holds", location="Combinatorics",
            description=parts.statement, declaration="theorem", lean=None, statement=True, proof=False, names=[],
            citations=parts.citations, path=wiki.ROADMAP / "Combinatorics/upper-bound-holds.md")
        sources = wiki.render_target(target, None).split("## Sources\n\n", 1)[1]
        self.assertEqual([line[:20] for line in sources.splitlines()],
                         ["- P. Erdős, \"On comb", "- T. F. Bloom, Erdős", "- Formal Conjectures"])
        self.assertNotIn("- - ", sources)

    def test_a_sources_paragraph_that_is_no_list_stays_one_citation(self) -> None:
        for doc in ("A group.\n\nSources: Book A, p. 1;\nBook B, p. 2.",
                    "A group.\n\nSources: see\n- Book A\n- Book B"):
            with self.subTest(doc=doc):
                parts = wiki.docstring_parts(doc)
                self.assertEqual(len(parts.citations), 1)
                self.assertEqual(parts.citations, parts.joined_citations)


class SourceClaims(unittest.TestCase):
    DOC = ("**Lower bound.** Every colouring has imbalance at least $c\\,n^{3/2}$.\n\n"
           'Source claims: Erdős and Spencer proved that "this is best possible up to the constant" (p. 31).\n\n'
           "Source: P. Erdős, Matematikai Lapok 14 (1963).")

    def target(self, doc: str) -> wiki.Target:
        parts = wiki.docstring_parts(doc)
        return wiki.Target(
            book="MathlibExt", idx=0, title="Lower bound", slug="lower-bound", location="Combinatorics",
            description=wiki.safe_math_markdown(wiki.page_body(parts.statement)), declaration="theorem", lean=None,
            statement=True, proof=False, names=[], citations=parts.citations,
            remarks=[wiki.remark_text(claim) for claim in parts.remarks],
            path=wiki.ROADMAP / "Combinatorics/lower-bound.md")

    def test_the_marked_paragraph_leaves_the_statement(self) -> None:
        parts = wiki.docstring_parts(self.DOC)
        self.assertEqual(parts.statement, "**Lower bound.** Every colouring has imbalance at least $c\\,n^{3/2}$.")
        self.assertEqual(parts.remarks,
                         ['Erdős and Spencer proved that "this is best possible up to the constant" (p. 31).'])
        self.assertEqual(parts.citations, ["P. Erdős, Matematikai Lapok 14 (1963)."])

    def test_remarks_follow_the_statement_with_the_opener_and_precede_its_dependencies(self) -> None:
        page = wiki.render_target(self.target(self.DOC), None)
        body = page.split("# Lower bound\n\n", 1)[1]
        self.assertTrue(body.startswith(
            "**Lower bound.** Every colouring has imbalance at least $c\\,n^{3/2}$.\n\n## Remarks\n\n"
            "The source's claims beyond the statement above. Erdős and Spencer proved that \"this is best possible "
            "up to the constant\" (p. 31).\n\n## Depends on\n"), body)
        self.assertLess(body.index("## Depends on"), body.index("## Sources"))

    def test_several_marked_paragraphs_are_one_section(self) -> None:
        doc = "A statement.\n\nSource claims: First claim.\n\nSource claims: Second claim."
        page = wiki.render_target(self.target(doc), None)
        self.assertEqual(page.count("## Remarks"), 1)
        self.assertIn("## Remarks\n\nThe source's claims beyond the statement above. First claim.\n\n"
                      "Second claim.\n\n## Depends on", page)

    def test_a_remark_opens_no_section_of_its_own(self) -> None:
        page = wiki.render_target(self.target("A statement.\n\nSource claims: A claim.\n## Proof\nmore."), None)
        self.assertNotIn("\n## Proof", page)
        self.assertIn("\\## Proof", page)

    def test_the_marker_counts_only_where_it_opens_a_paragraph(self) -> None:
        for doc in ("A statement. Source claims: not a marker here.", "A statement.\n\nThe Source claims: x."):
            with self.subTest(doc=doc):
                parts = wiki.docstring_parts(doc)
                self.assertEqual(parts.remarks, [])
                self.assertEqual(parts.statement, doc)

    def test_a_docstring_without_the_marker_renders_as_before(self) -> None:
        # The statement and citations are those of the earlier split, and the page has no Remarks section.
        for doc in ("A group.", "A group.\n\nSource: `Mathlib.GroupTheory.Sylow`.", "A.\n\nB.\n\nSources: Book."):
            with self.subTest(doc=doc):
                parts = wiki.docstring_parts(doc)
                self.assertEqual((parts.statement, parts.citations), wiki.split_docstring(doc))
                self.assertEqual(parts.remarks, [])
                self.assertNotIn("## Remarks", wiki.render_target(self.target(doc), None))


class ConjectureIndexExclusion(unittest.TestCase):
    """Exercise the real source scanner with nonempty included and excluded roots."""

    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.kept = ("MathlibExt", "CSLibExt", "PhyslibExt", "Domains", "WantedExt")
        self.excluded = ("v1", "autoform", "OpenConjectures", "OpenConjecturesTest")
        for library in (*self.kept, *self.excluded):
            source = self.root / library / "Fixture.lean"
            source.parent.mkdir()
            source.write_text(f"namespace {library}\n/-- A scanner fixture. -/\n"
                              f"def sourceControl : Nat := 1\nend {library}\n")
        self.expected = {f"{library}.sourceControl" for library in self.kept}

    def test_old_exclusions_are_a_failing_control(self) -> None:
        names = set(index_project(self.root, exclude_roots=("v1", "autoform")).declarations)
        self.assertEqual(names, self.expected | {"OpenConjectures.sourceControl",
                                                "OpenConjecturesTest.sourceControl"})

    def test_generation_excludes_conjectures_before_loading_pages(self) -> None:
        class Indexed(Exception):
            pass

        captured = []

        def capture(*args, **kwargs):
            captured.append(set(index_project(*args, **kwargs).declarations))
            raise Indexed

        with patch.object(wiki, "ROOT", self.root), patch.object(wiki, "index_project", side_effect=capture):
            with self.assertRaises(Indexed):
                wiki.generate()
        self.assertEqual(captured, [self.expected])
        self.assertNotIn("OpenConjectures", wiki.LIBRARIES)
        self.assertNotIn("OpenConjecturesTest", wiki.LIBRARIES)

    def test_sync_and_graph_batch_sources_exclude_conjectures(self) -> None:
        for library in self.excluded:
            self.assertFalse(sync.lean_source(f"{library}/Fixture.lean"), library)
        for library in self.kept:
            self.assertTrue(sync.lean_source(f"{library}/Fixture.lean"), library)
        self.assertEqual(set(index_project(self.root, exclude_roots=sync.EXCLUDED).declarations), self.expected)

    def test_dependency_extraction_excludes_conjectures(self) -> None:
        with patch.object(dependencies, "BLUEPRINT", self.root / "blueprint"):
            self.assertEqual(set(dependencies.lean_index().declarations), self.expected)

    def test_lean_facts_excludes_conjectures_before_deriving_credit(self) -> None:
        class Indexed(Exception):
            pass

        captured = []

        def capture(*args, **kwargs):
            captured.append(set(index_project(*args, **kwargs).declarations))
            raise Indexed

        dependency_file = self.root / "dependencies.json"
        dependency_file.write_text('{"articles": {}}')
        with patch.object(wiki, "ROOT", self.root), \
                patch.object(sync, "checkout_problem", return_value=None), \
                patch.object(sync, "read_annotations", return_value={}), \
                patch.object(sync, "pages_without_rows", return_value=[]), \
                patch("autoform_cli.lean.index_project", side_effect=capture):
            with self.assertRaises(Indexed):
                sync.run_lean_facts(dependency_file)
        self.assertEqual(captured, [self.expected])


if __name__ == "__main__":
    unittest.main()
