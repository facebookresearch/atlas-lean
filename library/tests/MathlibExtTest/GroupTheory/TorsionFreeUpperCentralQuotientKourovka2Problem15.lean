/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15

/-!
# Tests for torsion-free groups with a periodic upper central quotient

The theorem is restated for the quotient group: for some torsion-free group `G` and some `n`, the
quotient `G ⧸ Zₙ(G)` is nontrivial and has an exponent (`Monoid.ExponentExists`). The other tests
show that the index `n` in such an example is positive and that `G` is never commutative.
-/

namespace MathlibExtTest.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15

open MathlibExt.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15Wanted

example : ∃ (G : Type) (_ : Group G) (n : ℕ), (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) ∧
    Nontrivial (G ⧸ Subgroup.upperCentralSeries G n) ∧
    Monoid.ExponentExists (G ⧸ Subgroup.upperCentralSeries G n) := by
  obtain ⟨G, _, n, tf, hn, e, he, h⟩ := existsTorsionFreeUpperCentralQuotientBoundedExponent_holds
  refine ⟨G, inferInstance, n, tf, QuotientGroup.nontrivial_iff.2 hn, e, he, fun q ↦ ?_⟩
  induction q using QuotientGroup.induction_on with | H g =>
  rw [← QuotientGroup.mk_pow]
  exact (QuotientGroup.eq_one_iff _).2 (h g)

variable {G : Type} [Group G] {n e : ℕ}

private theorem pos_of_isTorsionFree (tf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g)
    (hn : Subgroup.upperCentralSeries G n ≠ ⊤) (he : 0 < e)
    (h : ∀ g : G, g ^ e ∈ Subgroup.upperCentralSeries G n) : 0 < n := by
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  refine hn (eq_top_iff.2 fun g _ ↦ ?_)
  by_cases hg : g = 1
  · rw [hg]; exact one_mem _
  · exact absurd (isOfFinOrder_iff_pow_eq_one.2 ⟨e, he, by simpa using h g⟩) (tf g hg)

example (tf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) (hn : Subgroup.upperCentralSeries G n ≠ ⊤)
    (he : 0 < e) (h : ∀ g : G, g ^ e ∈ Subgroup.upperCentralSeries G n) :
    ¬ ∀ a b : G, a * b = b * a := by
  intro hc
  refine hn (eq_top_iff.2 fun g _ ↦ ?_)
  have h1 : g ∈ Subgroup.upperCentralSeries G 1 := by
    rw [Subgroup.upperCentralSeries_one]
    exact Subgroup.mem_center_iff.2 fun a ↦ hc a g
  exact Subgroup.upperCentralSeries_mono G (pos_of_isTorsionFree tf hn he h) h1

end MathlibExtTest.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15
