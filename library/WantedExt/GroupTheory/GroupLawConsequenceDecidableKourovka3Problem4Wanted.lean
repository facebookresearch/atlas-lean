/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Decidability of consequences of group laws (Kourovka Notebook Problem 3.4)

Kourovka Notebook, Archive of Solved Problems, Problem 3.4 (L. A. Bokut'): (well-known problems) (a)
is there an algorithm that decides, for any set of group words `f₁, …, fₘ` (in a fixed set of
variables `x₁, x₂, …`) and a separate word `f`, whether `f = 1` is a consequence of `f₁ = 1, …, fₘ =
1`? (b) Given words `f₁, …, fₘ`, is there an algorithm that decides, for any word `f`, whether `f =
1` is a consequence of `f₁ = 1, …, fₘ = 1`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.RE
public import Mathlib.GroupTheory.FreeGroup.Basic
public import CSLibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4

@[expose] public section

namespace MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.4 (L. A.
Bokut'). UnsolvedMath record UM-00700158 (`KOU-3.4`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Consequence is meant for identities (laws), as in Kleiman's resolution: every group satisfying the
laws `fᵢ = 1` satisfies `f = 1` (by Birkhoff's theorem the same as derivability). Words are lists of
letters `(i, b)` (a `Primcodable` type) read through `FreeGroup.mk`; decidability is
`ComputablePred`.
-/

/-- Kourovka 3.4(a) (L. A. Bokut'): there is an algorithm deciding, for any words `f₁, …, fₘ` and
`f`, whether `f = 1` is a consequence of `f₁ = 1, …, fₘ = 1`. -/
def lawConsequenceUniformlyDecidable : Prop :=
  ComputablePred fun p : List (List (ℕ × Bool)) × List (ℕ × Bool) => IsLawConsequence p.1 p.2

/--
Resolved false: the Kourovka Archive answers 3.4 "No, in both cases", citing Kleiman (Soviet Math.
Dokl. 20 (1979)): there is no uniform algorithm deciding consequence of finitely many group laws.
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.4 (L. A.
Bokut'); resolution: Yu. G. Kleiman, Soviet Math. Dokl. 20 (1979), 115-119, Kourovka Archive,
Problem 3.4: No, in both cases, https://arxiv.org/abs/1401.0300v49.
-/
public theorem_wanted lawConsequenceUniformlyDecidable_refuted : ¬ lawConsequenceUniformlyDecidable

end MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted
