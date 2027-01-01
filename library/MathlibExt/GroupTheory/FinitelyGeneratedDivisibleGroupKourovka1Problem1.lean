/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.OrderOfElement
import MathlibExt.GroupTheory.TwoConjugacyClassesFinitelyGeneratedKourovka9Problem10

/-!
# Finitely generated divisible groups (Kourovka Notebook Problem 1.1)

Kourovka Notebook, Problem 1.1 (Yu. A. Bogan): do there exist non-trivial finitely generated
divisible groups? Equivalently, do there exist non-trivial finitely generated divisible simple
groups?

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, Problem 1.1 (Yu. A. Bogan). UnsolvedMath record UM-00700001 (`KOU-1.1`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Divisible means that every element has an `n`-th root for every `n ≥ 1` (the equation `xⁿ = g` is
solvable). The target is the simple form, which the problem states as equivalent: it implies the
first form, and conversely a nontrivial finitely generated group has a maximal normal subgroup
(Zorn), whose quotient is simple, finitely generated and again divisible.

The docstring of `existsFGDivisibleSimpleGroup_holds` credits V. S. Guba's positive answer. The
proof below starts from a nontrivial finitely generated torsion-free group in which any two elements
other than `1` are conjugate
(`TwoConjugacyClassesFinitelyGeneratedKourovka9Problem10Wanted.exists_fg_torsionFree_isConj`).
A normal subgroup with an element other than `1` contains all of them, so the group is simple. If
`g ≠ 1` and `n ≥ 1`, then `g ^ n ≠ 1`, so `g = c * g ^ n * c⁻¹ = (c * g * c⁻¹) ^ n` for some `c`,
and the group is divisible.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FinitelyGeneratedDivisibleGroupKourovka1Problem1Wanted

/-- `G` is divisible: every element has an `n`-th root for every `n ≥ 1`. -/
def IsDivisibleGroup (G : Type) [Group G] : Prop :=
  ∀ g : G, ∀ n : ℕ, 0 < n → ∃ h : G, h ^ n = g

/-- Kourovka 1.1 (Yu. A. Bogan), in the equivalent form stated in the problem: there is a finitely
generated simple group (in particular a nontrivial one) in which every element has an `n`-th root
for every `n ≥ 1`. -/
def existsFGDivisibleSimpleGroup : Prop :=
  ∃ (G : Type) (_ : Group G), Group.FG G ∧ IsSimpleGroup G ∧ IsDivisibleGroup G

/--
Resolved true: Guba constructs a nontrivial finitely generated divisible (complete) group; a simple
quotient of it by a maximal normal subgroup is a finitely generated divisible simple group. Source:
E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook,
Problem 1.1 (Yu. A. Bogan); resolution: V. S. Guba, A finitely generated complete group, Math.
USSR-Izv. 29 (1987), 233-277, main theorem (a nontrivial finitely generated group in which every
element has roots of all degrees).
-/
theorem existsFGDivisibleSimpleGroup_holds : existsFGDivisibleSimpleGroup := by
  obtain ⟨G, inst, fg, tf, a, ha, hconj⟩ :=
    TwoConjugacyClassesFinitelyGeneratedKourovka9Problem10Wanted.exists_fg_torsionFree_isConj
  have hc (x y : G) (hx : x ≠ 1) (hy : y ≠ 1) : IsConj x y := (hconj x hx).trans (hconj y hy).symm
  have : Nontrivial G := ⟨a, 1, ha⟩
  refine ⟨G, inst, fg, ⟨fun H hH => H.bot_or_exists_ne_one.imp_right ?_⟩, fun g n hn => ?_⟩
  · rintro ⟨x, hx, hx1⟩
    refine H.eq_top_iff'.mpr fun y => ?_
    by_cases hy : y = 1
    · exact hy ▸ H.one_mem
    · obtain ⟨g, rfl⟩ := isConj_iff.mp (hc x y hx1 hy)
      exact hH.conj_mem x hx g
  · by_cases hg : g = 1
    · exact ⟨1, by rw [one_pow, hg]⟩
    have hgn : g ^ n ≠ 1 := fun h =>
      isMulTorsionFree_iff_not_isOfFinOrder.mp tf hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, h⟩)
    obtain ⟨c, hc'⟩ := isConj_iff.mp (hc _ _ hgn hg)
    exact ⟨c * g * c⁻¹, by rw [conj_pow, hc']⟩

end MathlibExt.GroupTheory.FinitelyGeneratedDivisibleGroupKourovka1Problem1Wanted
