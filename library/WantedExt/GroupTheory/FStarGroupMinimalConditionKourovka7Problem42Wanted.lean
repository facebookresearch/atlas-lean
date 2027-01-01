/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# `F*`-groups with the minimal condition for subgroups (Kourovka Notebook Problem 7.42)

Kourovka Notebook, Archive of Solved Problems, Problem 7.42 (A. N. Ostylovskiĭ): (a) is every
primary `F*`-group with the minimal condition for subgroups almost abelian? (b) does every
`F*`-group with the minimal condition for (abelian) subgroups possess a radicable part?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.PGroup
public import MathlibExt.GroupTheory.FStarGroupMinimalConditionKourovka7Problem42

@[expose] public section

namespace MathlibExt.GroupTheory.FStarGroupMinimalConditionKourovka7Problem42Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 7.42 (A. N.
Ostylovskiĭ). UnsolvedMath record UM-00700439 (`KOU-7.42`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`F_q`- and `F*`-groups follow the definition quoted in the problem (V. P. Shunkov); `π(H)` is the
set of primes that are orders of elements of `H`. The minimal condition is `WellFoundedLT (Subgroup
U)`. In (b) the hypothesis is the minimal condition for all subgroups: it implies the condition for
abelian subgroups, so its refutation is the stronger statement, and the counterexample satisfies it.
"Possesses the radicable part" is read as having a radicable abelian subgroup of finite index
(Chernikov's radicable part).
-/

/-- `U` is primary: it is a `p`-group for some prime `p`. -/
def IsPrimary (U : Type*) [Group U] : Prop :=
  ∃ p : ℕ, p.Prime ∧ IsPGroup p U

/-- `U` is almost abelian: some abelian subgroup has finite index. -/
def IsAlmostAbelian (U : Type*) [Group U] : Prop :=
  ∃ A : Subgroup U, A.FiniteIndex ∧ ∀ x ∈ A, ∀ y ∈ A, x * y = y * x

/-- Kourovka 7.42(a): every primary `F*`-group with the minimal condition for subgroups (no
infinite strictly descending chain of subgroups) is almost abelian. -/
def primaryFStarMinimalAlmostAbelian : Prop :=
  ∀ (U : Type) [Group U], IsPrimary U → IsFStar U → WellFoundedLT (Subgroup U) →
    IsAlmostAbelian U

/--
Resolved false: the Kourovka Archive answers 7.42(a) No. For every large prime `p`, Ol'shanskiĭ's
infinite group all of whose proper nontrivial subgroups are conjugate and of order `p` is a
`p`-group, an `F*`-group (any two subgroups of order `p` are conjugate, and a subgroup of order `p`
is self-normalizing), and satisfies the minimal condition, but every proper subgroup is finite, so
no abelian subgroup has finite index. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved
Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of
Solved Problems, Problem 7.42 (A. N. Ostylovskiĭ); resolution: A. Yu. Ol'shanskiĭ, An infinite group
with subgroups of prime orders, Izv. Akad. Nauk SSSR Ser. Mat. 44 (1980), 309-321; Math. USSR-Izv.
16 (1981), 279-289, main theorem; Kourovka Archive, Problem 7.42.
-/
public theorem_wanted primaryFStarMinimalAlmostAbelian_refuted : ¬ primaryFStarMinimalAlmostAbelian

end MathlibExt.GroupTheory.FStarGroupMinimalConditionKourovka7Problem42Wanted
