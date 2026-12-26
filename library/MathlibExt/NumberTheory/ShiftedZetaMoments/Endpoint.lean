/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Absorbing the inverse squared distance sum at the endpoint

In the differential inequality of `endpoint_bound`, take `1 ≤ l`, `1/2 ≤ x ≤ 2` and
`H, S ≥ 0`. Adding elementary antiderivatives accounts for the two decaying errors on
`[x, 2]`. The signed inequality `h(x) + S / l ≤ H` at the left endpoint absorbs the term
involving `S`. Bounds on `l L(2)`, `-p(2)` and `-h(2)` control the right endpoint.
-/

public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Set

/-- Let `1 ≤ l`, `1/2 ≤ x ≤ 2`, and `H,S ≥ 0`. Suppose `L' = -h`, `p' = -q`, `h' = d`
on `[x,2]`, with `l h + d ≤ q + 86 H + 168 l H exp(-l (t-1/2)/2) + S exp(-l (t-1/2))`.
If `h(x) + S / l ≤ H` and each of `l L(2), -p(2), -h(2)` is at most `H`, then
`l L(x) ≤ p(x) + 512 H`. -/
theorem endpoint_bound {l x H S : ℝ} {L h p : ℝ → ℝ} (hl : 1 ≤ l) (hx : 1 / 2 ≤ x)
    (hx' : x ≤ 2) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hd : ∀ t ∈ Icc x 2, ∃ d q : ℝ, HasDerivAt L (-h t) t ∧ HasDerivAt h d t ∧
      HasDerivAt p (-q) t ∧ l * h t + d ≤ q + 86 * H +
        168 * l * H * Real.exp (-l * ((t - 1 / 2) / 2)) + Real.exp (-l * (t - 1 / 2)) * S)
    (hleft : h x + S / l ≤ H) (hL : l * L 2 ≤ H) (hp : -p 2 ≤ H) (hh : -h 2 ≤ H) :
    l * L x ≤ p x + 512 * H := by
  let A := fun t : ℝ => Real.exp (-l * ((t - 1 / 2) / 2))
  let B := fun t : ℝ => Real.exp (-l * (t - 1 / 2))
  let F := fun t : ℝ => l * L t - h t - p t + 86 * H * t - 336 * H * A t - S / l * B t
  have hl' : 0 < l := by linarith
  have hF (t) (ht : t ∈ Icc x 2) : ∃ u, HasDerivAt F u t ∧ 0 ≤ u := by
    obtain ⟨d, q, h₁, h₂, h₃, h₄⟩ := hd t ht
    have hshift := (hasDerivAt_id' t).sub_const (1 / 2)
    have ha := (((hshift.div_const 2).const_mul (-l)).exp).const_mul (336 * H)
    have hb := ((hshift.const_mul (-l)).exp).const_mul (S / l)
    have hc := (((h₁.const_mul l).sub h₂).sub h₃).add ((hasDerivAt_id' t).const_mul (86 * H))
    refine ⟨_, (hc.sub ha).sub hb, ?_⟩
    have he : S / l * (Real.exp (-l * (t - 1 / 2)) * (-l * 1)) =
        -(Real.exp (-l * (t - 1 / 2)) * S) := by field_simp
    linarith
  have hdiff : DifferentiableOn ℝ F (Icc x 2) := fun t ht =>
    (hF t ht).choose_spec.1.differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdiff.continuousOn
    (hdiff.mono interior_subset) (fun t ht => by
      obtain ⟨u, hu, hu'⟩ := hF t (interior_subset ht)
      rwa [hu.deriv])
  have hle := hmono (left_mem_Icc.mpr hx') (right_mem_Icc.mpr hx') hx'
  have hA : A x ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by linarith) (by linarith))
  have hB : B x ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by linarith) (by linarith))
  have hS' := div_nonneg hS hl'.le
  unfold F at hle
  linarith [mul_le_of_le_one_right hH hA, mul_le_of_le_one_right hS' hB,
    mul_nonneg hH (show 0 ≤ A 2 from (Real.exp_pos _).le),
    mul_nonneg hS' (show 0 ≤ B 2 from (Real.exp_pos _).le),
    mul_nonneg hH (by linarith : 0 ≤ x)]

end MathlibExt.NumberTheory.ShiftedZetaMoments
