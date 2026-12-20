/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SHELLABILITY is NP-complete

Source:
X. Goaoc, P. Paták, Z. Patáková, M. Tancer and U. Wagner, "Shellability is NP-complete",
Journal of the ACM 66 (2019), Article 21, doi:10.1145/3314024 (conference version: SoCG 2018;
preprint arXiv:1711.08436).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ShellabilityDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Shellability

/-!
# SAT reduces to SHELLABILITY

Fix `d ≥ 2`. INSTANCE: a pure `d`-dimensional finite abstract simplicial complex `K`, given by
its facets. QUESTION: is `K` shellable, that is, is there a linear ordering `σ₁, σ₂, …, σₙ` of
the facets of `K` such that, for every `i ≥ 2`, `σᵢ ∩ (⋃_{j < i} σⱼ)` is a pure
`(d - 1)`-dimensional simplicial complex? (Goaoc et al., Section 1; there a simplex `σ` also
stands for the complex of all its faces.)

For each fixed `d ≥ 2` the problem is NP-complete (Goaoc et al., abstract and Theorem 1 with
Corollary 3); membership in NP is their Remark 2 (a shelling order is checkable in polynomial
time).

The decision problem is defined in `CSLibExt.Complexity.NPComplete.ShellabilityDefs`.
Membership in NP is proved in `CSLibExt.Complexity.NPComplete.ShellabilityMemNP`.
This module states the polynomial-time many-one reduction from SAT.
-/

/-- **SAT reduces to SHELLABILITY for pure `d`-dimensional complexes, for every fixed `d ≥ 2`.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Goaoc, Paták, Patáková, Tancer and Wagner (2019). -/
public theorem_wanted satDec_polyManyOneRed_shellability (d : ℕ) (hd : 2 ≤ d) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (shellabilityDec d)

end MetaMathlibExt.Complexity.NPComplete.Shellability
