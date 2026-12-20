/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite posterior event mass after truncation

A nonnegative correction to the denominator represents an estimate of the omitted weight,
not necessarily its true value. This distinction matters even if the retained set contains
almost all the weight. The bounds below apply to any event, including a marginal event.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.Bayesian

/-- For real weights on a type with decidable equality, a finite retained set `S`, a finite
 event `E` and a correction `r`, sum the weights of `E ∩ S` and divide by the retained weight
 plus `r`. Division by zero gives zero; at `r = 0` this is ordinary renormalization.
Sources: Wen, Lee, Luca and Pique-Regi (2016), Eq. 4 and Appendix C,
https://doi.org/10.1016/j.ajhg.2016.03.029; event form derived here. -/
noncomputable def truncatedEventMass {ι : Type*} [DecidableEq ι] (w : ι → ℝ)
    (S E : Finset ι) (r : ℝ) : ℝ := (∑ i ∈ E ∩ S, w i) / ((∑ i ∈ S, w i) + r)

private theorem abs_ratio_error {a b x y r : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hy : 0 ≤ y) (hyb : y ≤ b) (hr : 0 ≤ r) :
    |x / (a + r) - (x + y) / (a + b)| ≤ max (b / (a + b)) (r / (a + r)) := by
  have hab : 0 < a + b := add_pos_of_pos_of_nonneg ha (hy.trans hyb)
  have har : 0 < a + r := add_pos_of_pos_of_nonneg ha hr
  let q := x / a
  let u := b / (a + b)
  let v := r / (a + r)
  have hq : 0 ≤ q := div_nonneg hx ha.le
  have hq' : q ≤ 1 := (div_le_one ha).2 hxa
  have hu : 0 ≤ u := div_nonneg (hy.trans hyb) hab.le
  have hv : 0 ≤ v := div_nonneg hr har.le
  have hz : 0 ≤ y / (a + b) := div_nonneg hy hab.le
  have hz' : y / (a + b) ≤ u := div_le_div_of_nonneg_right hyb hab.le
  have hsub : x / (a + r) - (x + y) / (a + b) = (u - v) * q - y / (a + b) := by
    dsimp [u, v, q]
    field_simp [ha.ne', hab.ne', har.ne']
    ring
  rw [hsub, abs_le]
  change -max u v ≤ _ ∧ _ ≤ max u v
  constructor
  · rcases le_total u v with h | h
    · rw [max_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hq')]
    · rw [max_eq_left h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) hq]
  · apply le_trans _ (le_max_left u v)
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hq'), mul_nonneg hv hq]

/-- On a finite type with decidable equality, let `w` be nonnegative, the weight `a` retained
 in `S` positive, the omitted weight `b`, and the tail correction `r` nonnegative. For every
 event `E`, the absolute error from retaining only its part in `S` and dividing by `a+r` is
 at most `max (b/(a+b)) (r/(a+r))`. In particular, with zero correction it is at most the
 true omitted posterior mass; that bound is attained on the omitted event.
Sources: Derived here from finite sums and the two normalizers in Wen, Lee, Luca and Pique-Regi
(2016), Eqs. 3–4 and Appendix C, https://doi.org/10.1016/j.ajhg.2016.03.029. -/
theorem abs_truncatedEventMass_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (S E : Finset ι) (ha : 0 < ∑ i ∈ S, w i) {r : ℝ} (hr : 0 ≤ r) :
    |truncatedEventMass w S E r - (∑ i ∈ E, w i) / ∑ i, w i| ≤
      max ((∑ i ∈ Sᶜ, w i) / ∑ i, w i) (r / ((∑ i ∈ S, w i) + r)) := by
  have hsplit : (∑ i ∈ E ∩ S, w i) + (∑ i ∈ E \ S, w i) = ∑ i ∈ E, w i := by
    have hset : E \ (E ∩ S) = E \ S := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      grind
    simpa only [hset, add_comm] using
      (Finset.sum_sdiff (f := w) (Finset.inter_subset_left : E ∩ S ⊆ E))
  have hdiff : E \ S ⊆ Sᶜ := fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
  unfold truncatedEventMass
  rw [← hsplit, ← Finset.sum_add_sum_compl S w]
  exact abs_ratio_error ha (Finset.sum_nonneg fun i _ => hw i)
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i _ _ => hw i)
    (Finset.sum_nonneg fun i _ => hw i)
    (Finset.sum_le_sum_of_subset_of_nonneg hdiff fun i _ _ => hw i) hr

end MathlibExt.Probability.Statistics.Bayesian
