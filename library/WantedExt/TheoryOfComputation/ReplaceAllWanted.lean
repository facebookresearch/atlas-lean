/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Leftmost-longest replaceAll
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.ReplaceAll

@[expose] public section

namespace Cslib.ReplaceAllWanted

open Cslib.Language.ReplaceAll

/-!
# Leftmost-longest replaceAll

The `replaceAll` function with a regular-expression pattern scans a subject string left to
right and replaces each leftmost and longest match of the pattern by a replacement string; a
pattern denoting only the empty word inserts the replacement between letters and at both
ends.

Let `Σ` be a finite alphabet and `e` a regular expression over `Σ`. The language `L(e)` is
`e.matches'`, Mathlib's `RegularExpression.matches'`, whose defining clauses are the page's
inductive clauses for `L(e)`. The proved library `CSLibExt.Computability.Languages.ReplaceAll`
defines `IsLeftmostLongestMatch`, when a factor of a word is the leftmost and longest
matching of `e` in that word, and `ReplaceAllSpec`, the conjunction of the four defining
equations of `replaceAll`, by induction on the length of the subject. The wanted target
`replaceAll` asks for a function taking the subject, the pattern and the replacement,
together with a proof that it satisfies `ReplaceAllSpec`; this file supplies neither. The four
equations and the examples below are requirements on any solution. The match conditions
inspect `e` only through its language `e.matches'`, while the equations also pass `e` itself
to the function; since equal languages select the same factor and the recursion continues on
the same shorter suffix, the values the equations require depend only on `L(e)`. In
particular, which alternative of a union is tried first plays no role.

Source: T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string
constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2
(POPL), Article 3, 2018, doi:10.1145/3158091; full version arXiv:1711.03363v1,
https://arxiv.org/abs/1711.03363v1: Definition 2.1, Section 3.1, Definition 3.1,
Example 3.2, Definition 3.3 and Example 3.4.
-/

/-- **Leftmost-longest replaceAll.** The wanted target: a function `f` taking the subject,
the pattern and the replacement, together with a proof that `f` satisfies `ReplaceAllSpec`.
This declaration supplies neither. Any solution must satisfy the four equations:
`f u e v = u` if `u` has no factor in `L(e)`; `f u e v = v` if `ε ∈ L(e)` and `u` itself is
the leftmost and longest matching of `e` in `u`; `f u e v = v ++ [a] ++ f u₂ e v` if
`ε ∈ L(e)` with `u = u₁ ++ [a] ++ u₂` and `u₁` the leftmost and longest matching of `e` in
`u`; and `f u e v = u₁ ++ v ++ f u₃ e v` if `ε ∉ L(e)` with `u = u₁ ++ u₂ ++ u₃` and `u₂` the
leftmost and longest matching of `e` in `u`. Any solution must therefore give the page's
values, for example `f abab ab d = dd`, `f baac a+ b = bbc`, `f aaaa ε d = dadadadad` and
`f baac a* b = bbbcb`.

Source: T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string
constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2
(POPL), Article 3, 2018, doi:10.1145/3158091; full version arXiv:1711.03363v1,
https://arxiv.org/abs/1711.03363v1: Definition 2.1, Section 3.1, Definition 3.1,
Example 3.2, Definition 3.3 and Example 3.4. -/
def_wanted replaceAll {α : Type*} [Finite α] :
    { f : List α → RegularExpression α → List α → List α // ReplaceAllSpec f }

end Cslib.ReplaceAllWanted
