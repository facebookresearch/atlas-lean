/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.FiniteRank
public import MathlibExt.MeasureTheory.ScottishBook163.Stabilization

/-!
# Compactness of bounded-rank marked covers

Fix `n`. Across all finite stages, only finitely many marks have weight less than `32`, carrier
of rank at most `n`, and all indices at most `n`. If an event has a cover by such marks of
total weight at most `r` at stage `(k,p)` for almost every `p` in the level ultrafilter, then
its limiting cost at level `k` is at most `r`.

## References

* [M. Talagrand, *Maharam's problem* (§6, Lemmas 6.3 and 6.5)][talagrand2006maharam]
-/

@[expose] public section

open Finset Filter
open scoped NNReal ENNReal

namespace MathlibExt.MeasureTheory.Talagrand

private theorem cheap_weight_cases {x : Mark Event} {k p : ℕ} (hx : x ∈ stage k p)
    (hw : x.weight < 32) : ∃ r < x.indices.card, ∃ b : Bool,
    x.weight = price r (if b then baseBudget r else thinBudget r) x.indices.card := by
  by_cases h : x ∈ baseFamily
  · obtain ⟨r, _, hne, _, _, heq, _⟩ := h
    refine ⟨r, ?_, true, heq⟩
    by_contra! hr
    have hc := hr.trans (r.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ r + 6)))
    exact hw.not_ge (heq ▸ base_price_ge (card_pos.mpr hne) hc)
  · obtain ⟨r, _, _, hm⟩ := exists_layer_of_mem_stage h k p hx
    exact ⟨r, level_lt_card_of_cheap_thin hm hw, false, hm.2.2.2.1⟩

/-- One finite set contains all the cheap marks, at all stages, whose carriers and marked
coordinates are bounded by the given rank. -/
theorem exists_finset_cheap_marks (n : ℕ) : ∃ G : Finset (Mark Event), ∀ k p x,
    x ∈ stage k p → x.weight < 32 → AtRank n x.carrier → x.indices ⊆ range (n + 1) → x ∈ G := by
  classical
  let E := (finite_atRank n).toFinset
  let R := range (n + 1)
  let make (q : (Event × Finset ℕ) × (ℕ × Bool)) : Mark Event :=
    ⟨q.1.1, q.1.2, price q.2.1 (if q.2.2 then baseBudget q.2.1 else thinBudget q.2.1) q.1.2.card⟩
  refine ⟨((E ×ˢ R.powerset) ×ˢ (R ×ˢ univ)).image make, ?_⟩
  intro k p x hx hw hr hi
  obtain ⟨r, hri, b, he⟩ := cheap_weight_cases hx hw
  have hbd : r < n + 1 := hri.trans_le ((card_le_card hi).trans_eq (card_range _))
  refine mem_image.mpr ⟨((x.carrier, x.indices), (r, b)), ?_, ?_⟩
  · simp [E, R, hr, hi, hbd]
  · cases x
    simpa [make] using he.symm

/-- If cheap covers of uniformly bounded rank and index support exist at almost every stage,
the limit admits a cover of the same price bound. -/
theorem limitCost_le_of_bounded_covers {k n : ℕ} {X : Event} {r : ℝ≥0∞}
    (h : ∀ᶠ p in levels.toFilter, ∃ F : Finset (Mark Event), Covers (stage k p) X F ∧
      (∑ x ∈ F, (x.weight : ℝ≥0∞)) ≤ r ∧
      ∀ x ∈ F, x.weight < 32 ∧ AtRank n x.carrier ∧ x.indices ⊆ range (n + 1)) :
    limitCost k X ≤ r := by
  classical
  obtain ⟨G, hG⟩ := exists_finset_cheap_marks n
  have he : ∀ᶠ p in levels.toFilter, ∃ F ∈ (↑G.powerset : Set (Finset (Mark Event))),
      Covers (stage k p) X F ∧ (∑ x ∈ F, (x.weight : ℝ≥0∞)) ≤ r ∧ ∀ x ∈ F, x.weight < 32 := by
    refine h.mono fun p ⟨F, hF, hb, hloc⟩ ↦
      ⟨F, mem_powerset.mpr ?_, hF, hb, fun x hx ↦ (hloc x hx).1⟩
    exact fun x hx ↦ hG k p x (hF.1 hx) (hloc x hx).1 (hloc x hx).2.1 (hloc x hx).2.2
  obtain ⟨F, _, hF⟩ := (Ultrafilter.eventually_exists_mem_iff G.powerset.finite_toSet).mp he
  obtain ⟨_, hcov, hw, hsmall⟩ := hF.exists
  refine (coverCost_le (C := limitFamily k) ⟨?_, hcov.2⟩).trans hw
  exact fun x hx ↦ (cheap_mem_limitFamily_iff (hsmall x hx)).mpr (hF.mono fun _ hp ↦ hp.1.1 hx)

end MathlibExt.MeasureTheory.Talagrand
