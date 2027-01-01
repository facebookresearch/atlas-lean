/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.CheapComplements
public import MathlibExt.MeasureTheory.ScottishBook163.FiniteMass

/-!
# The real-valued submeasure on the clopens

The real-valued level-one limiting price is monotone, subadditive on unions, and zero on the
empty clopen. Every nonnegative finitely additive real measure on the clopens that vanishes
at bottom and is absolutely continuous with respect to this price is identically zero.

## References

* [M. Talagrand, *Maharam's problem* (§4, Theorem 4.1, pathology assertion)][talagrand2006maharam]
-/

@[expose] public section

namespace MathlibExt.MeasureTheory.Talagrand

/-- Real-valued price of a clopen event computed from level one of the limiting construction. -/
noncomputable def mass (X : Event) : ℝ := (limitCost 1 X).toReal

/-- All limiting costs are finite, not just the ones at small marks. -/
theorem limitCost_ne_top (k : ℕ) (X : Event) : limitCost k X ≠ ⊤ :=
  coverCost_ne_top (C := limitFamily k) Set.subset_union_left X

/-- The limiting submeasure vanishes at the bottom event. -/
@[simp] theorem mass_bot : mass ⊥ = 0 := by simp [mass, limitCost]

/-- Increasing the set cannot lower its limiting price. -/
theorem mass_mono : Monotone mass := fun _ y h ↦
  ENNReal.toReal_mono (limitCost_ne_top 1 y) (coverCost_mono _ h)

/-- Subadditivity of the limiting real-valued price. -/
theorem mass_sup_le (x y : Event) : mass (x ⊔ y) ≤ mass x + mass y := by
  unfold mass
  rw [← ENNReal.toReal_add (limitCost_ne_top 1 x) (limitCost_ne_top 1 y)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨limitCost_ne_top 1 x, limitCost_ne_top 1 y⟩)
    (coverCost_sup_le _ x y)

/-- No nonzero, nonnegative, finitely additive measure is absolutely continuous with respect
to this particular limiting submeasure on the clopen algebra. -/
theorem mass_pathological (m : Event → ℝ) (h0 : m ⊥ = 0) (hn : ∀ x, 0 ≤ m x)
    (ha : ∀ x y, Disjoint x y → m (x ⊔ y) = m x + m y)
    (hac : ∀ ε > 0, ∃ δ > 0, ∀ x, mass x ≤ δ → m x ≤ ε) : m = 0 := by
  have htop := BooleanSubmeasure.zero_of_small_complements mass (fun _ ↦ limit_cheap_complements 1)
    m h0 hn ha hac
  funext x
  have he := ha x xᶜ disjoint_compl_right
  rw [sup_compl_eq_top, htop] at he
  apply le_antisymm _ (hn x)
  linarith [hn xᶜ]

end MathlibExt.MeasureTheory.Talagrand
