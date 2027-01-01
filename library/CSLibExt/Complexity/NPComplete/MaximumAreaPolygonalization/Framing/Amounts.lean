/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Framing.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower bounds on the two triangles of a change of site
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing

open Boundary
open PartitionIntoCliquesCubicPlanar.Hardness (realPt)

variable {ι : Type} {d : Drawing} {s : ι → Site} {adj : ι → ι → Prop} {r : ι}

/-- The difference `n ^ 780 - n ^ 775` at the drawing scale `n`. -/
def fee (d : Drawing) : ℤ := scale d.bound ^ 780 - scale d.bound ^ 775

/-- For a board, `pow_lt_pow_right₀` gives positivity of the fee. -/
theorem fee_pos (h : Board d s adj r) : 0 < fee d := by
  have hn := GapEstimates.scale_ge h.large
  exact sub_pos.mpr (pow_lt_pow_right₀ (by omega) (by decide))

/-- On a board, the number of sites including the start is at most the scale. -/
theorem count_le (h : Board d s adj r) : (d.rest.length : ℤ) + 1 ≤ scale d.bound := by
  have hb := h.large
  have hc : (d.rest.length : ℤ) + 1 ≤ (d.bound : ℤ) ^ 3 := by exact_mod_cast h.count
  exact hc.trans (pow_le_pow_right₀ (by omega) (show 3 ≤ 50 by decide))

/-- On a board, the budget lies in `[0, scale ^ 799)`. -/
theorem budget_bounds (h : Board d s adj r) :
    0 ≤ budget d ∧ budget d < scale d.bound ^ 799 := by
  have hn := GapEstimates.scale_ge h.large
  have hc := count_le h
  unfold budget
  refine ⟨by positivity, ?_⟩
  have ht := GapEstimates.step hn (show 781 < 799 by decide)
  rw [show scale d.bound ^ 781 = scale d.bound * scale d.bound ^ 780 from pow_succ' _ 780,
    ← mul_assoc] at ht
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by omega) (by positivity)) ht

/-- For a finite board the budget is less than twice the fee per site,
summed over all sites. -/
theorem budget_gap [Fintype ι] (h : Board d s adj r) :
    (budget d : ℝ) < (Fintype.card ι : ℝ) * (2 * (fee d : ℝ)) := by
  classical
  obtain ⟨l, hl, hall, hs⟩ := h.enumeration
  have hu : l.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (hall i)
  have hm := congrArg List.length hs
  rw [List.length_map, List.length_cons, ← List.toFinset_card_of_nodup hl, hu,
    Finset.card_univ] at hm
  have hn := GapEstimates.scale_ge h.large
  have hc := count_le h
  have ht : 2 * ((d.rest.length : ℤ) + 1) * scale d.bound ^ 775 < scale d.bound ^ 780 := by
    have hh := GapEstimates.step hn (show 776 < 780 by decide)
    rw [show scale d.bound ^ 776 = scale d.bound * scale d.bound ^ 775 from pow_succ' _ 775,
      ← mul_assoc] at hh
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by omega) (by positivity)) hh
  rw [hm, Nat.cast_succ]
  suffices budget d < ((d.rest.length : ℤ) + 1) * (2 * fee d) by exact_mod_cast this
  unfold budget fee
  linarith only [ht]

variable {a c : Pin d s}

private theorem cross (h : Board d s adj r) (he : Estimates d.bound (scale d.bound))
    (hs : a.site ≠ c.site) (ha : a.site ≠ r ∨ adj a.site c.site) (v : Bool) :
    fee d ≤ |charge d.bound a.mark c.mark v| ∧
      (|charge d.bound a.mark c.mark v| ≤ budget d → adj a.site c.site) := by
  have hn := GapEstimates.scale_ge h.large
  have ha₀ := a.small h he.coarseBound
  have hc₀ := c.small h he.coarseBound
  obtain ⟨j, hj, hne, hr, heq⟩ := facing h a
  by_cases hjc : j = c.site
  · subst j
    have hu := he.aligned _ _ ha₀ hc₀ hr heq v
    have ht := (abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm _ _).trans_le hu)
    rw [abs_mul, ha₀.2.2.2.2.2, one_mul, abs_of_nonneg (by positivity)] at ht
    exact ⟨by unfold fee; omega, fun _ => hj⟩
  have har : a.site ≠ r := by
    intro e
    have hm := (h.edges _ _).mp hj
    have hm' := (h.edges _ _).mp (ha.resolve_left (not_not.mpr e))
    simp only [e, h.start, neighbors, h.terminal, List.mem_singleton] at hm hm'
    exact hjc (h.different (hm.trans hm'.symm))
  have h₀ : a.mark.x ≠ (0, 0) := by
    rw [← h.origin, ← h.start]
    exact h.different.ne har
  have hd : det a.port.ray (direction d.bound a.mark c.mark) ≠ 0 := by
    rw [heq]
    exact independent h he hne hjc hs.symm
  have hm := he.missed _ _ ha₀ hc₀ h₀ hd v
  have ht := pow_le_pow_right₀ (a := scale d.bound) (by omega) (show 780 ≤ 799 by decide)
  have hp : 0 ≤ scale d.bound ^ 775 := by positivity
  exact ⟨by unfold fee; omega, fun hu => ((budget_bounds h).2.not_ge (hm.trans hu)).elim⟩

private theorem same_site (h : Board d s adj r) (he : Estimates d.bound (scale d.bound))
    (hne : a ≠ c) (hs : a.site = c.site) (v : Bool) : charge d.bound a.mark c.mark v ≠ 0 := by
  have hn := GapEstimates.scale_ge h.large
  have ha : a.mark.x ≠ (0, 0) := by
    rw [← h.origin, ← h.start]
    intro hx
    have hr : a.site = r := h.different hx
    exact hne (root_unique h hr (hs.symm.trans hr))
  have hm := he.same _ _ (a.small h he.coarseBound) (c.small h he.coarseBound) ha
    (congrArg (fun i => (s i).pos) hs) v
  intro hz
  rw [hz, zero_sub, abs_neg, abs_mul, abs_of_nonneg (by positivity)] at hm
  have ht := le_mul_of_one_le_right (show 0 ≤ scale d.bound ^ 740 by positivity)
    (Int.one_le_abs (offset_ne h he hne hs))
  exact (pow_lt_pow_right₀ (a := scale d.bound) (by omega)
    (show 735 < 740 by decide)).not_ge (ht.trans hm)

/-- For integer grid points, the real turn is the cast of the integer triangle determinant. -/
theorem turn_pt (x y z : Z) : turn (Tiles.pt x) (Tiles.pt y) (Tiles.pt z) = (tri x y z : ℝ) := by
  simp [turn_eq, term, Tiles.pt, realPt, tri_eq_det, det]
  ring

private theorem abs_pair (a c : Pin d s) (u v : Bool) :
    |turn (a.vertex u) (a.vertex (!u)) (c.vertex v)| =
      (|charge d.bound a.mark c.mark v| : ℤ) := by
  rw [Int.cast_abs]
  cases u
  · exact congrArg abs (turn_pt _ _ _)
  · rw [turn_cycle, turn_swap, abs_neg]
    exact congrArg abs (turn_pt _ _ _)

/-- For distinct pins of a board satisfying the scale estimates, the two
vertices of the first and either vertex of the second have nonzero turn. -/
theorem pair_ne (h : Board d s adj r) (he : Estimates d.bound (scale d.bound))
    (hne : a ≠ c) (u v : Bool) : turn (a.vertex u) (a.vertex (!u)) (c.vertex v) ≠ 0 := by
  by_cases hs : a.site = c.site
  · rw [← abs_ne_zero, abs_pair, Int.cast_ne_zero, abs_ne_zero]
    exact same_site h he hne hs v
  by_cases ha : a.site = r
  · obtain ⟨h₁, h₂⟩ := base_ends h ha
    have hi := inside h he c (fun e => hs (ha.trans e.symm)) v
    have hx : 0 < (c.vertex v).1 := by
      linarith only [hi.2.2.1, hi.2.2.2, (anchors h he).pos]
    have hp : 0 < (rise d : ℝ) := (anchors h he).pos
    cases u <;> simp [h₁, h₂, turn_eq, term, Anchors.B, hx.ne', hp.ne']
  have ht := (fee_pos h).trans_le (cross h he hs (.inl ha) v).1
  rw [← abs_ne_zero, abs_pair, Int.cast_ne_zero]
  exact ht.ne'

private theorem sum_bound (h : Board d s adj r) (he : Estimates d.bound (scale d.bound))
    (hs : a.site ≠ c.site) (u v : Bool)
    (ht : |charge d.bound a.mark c.mark v| + |charge d.bound c.mark a.mark u| ≤ budget d) :
    adj a.site c.site ∧ 2 * fee d ≤
      |charge d.bound a.mark c.mark v| + |charge d.bound c.mark a.mark u| := by
  have had : adj a.site c.site := by
    by_cases ha : a.site = r
    · have hc : c.site ≠ r := fun e => hs (ha.trans e.symm)
      exact h.symmetric _ _ ((cross h he hs.symm (.inl hc) u).2
        ((le_add_of_nonneg_left (abs_nonneg _)).trans ht))
    exact (cross h he hs (.inl ha) v).2 ((le_add_of_nonneg_right (abs_nonneg _)).trans ht)
  rw [two_mul]
  exact ⟨had, add_le_add (cross h he hs (.inr had) v).1
    (cross h he hs.symm (.inr (h.symmetric _ _ had)) u).1⟩

/-- On a board with the scale estimates, if the toll between two pairs
at different sites fits the budget, the sites are adjacent and the toll
is at least twice the fee, for either orientation of either pair. -/
theorem change (h : Board d s adj r) (he : Estimates d.bound (scale d.bound))
    (hs : a.site ≠ c.site) (u v : Bool)
    (ht : toll (a.vertex u, a.vertex (!u)) (c.vertex v, c.vertex (!v)) ≤ (budget d : ℝ)) :
    adj a.site c.site ∧ 2 * (fee d : ℝ) ≤
      toll (a.vertex u, a.vertex (!u)) (c.vertex v, c.vertex (!v)) := by
  simp only [toll, turn_swap (a.vertex u) (c.vertex v) (a.vertex (!u)),
    turn_swap (a.vertex u) (c.vertex (!v)) (a.vertex (!u)),
    turn_cycle (a.vertex u) (c.vertex v) (c.vertex (!v)), abs_neg, abs_pair] at ht ⊢
  rcases min_choice
    ((|charge d.bound a.mark c.mark v| : ℤ) + (|charge d.bound c.mark a.mark (!u)| : ℤ) : ℝ)
    ((|charge d.bound a.mark c.mark (!v)| : ℤ) + (|charge d.bound c.mark a.mark u| : ℤ) : ℝ)
    with e | e
  · rw [e] at ht ⊢
    exact_mod_cast sum_bound h he hs (!u) v (by exact_mod_cast ht)
  · rw [e] at ht ⊢
    exact_mod_cast sum_bound h he hs u (!v) (by exact_mod_cast ht)

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing
