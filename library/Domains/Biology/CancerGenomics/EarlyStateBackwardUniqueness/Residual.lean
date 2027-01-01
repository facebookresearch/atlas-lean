/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Operator
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # The lower order remainder of the projected system

Only the value bound on the potential derivative enters the estimate for the negative
norm of the chemical potential. This avoids multiplying two time-dependent bounds.
-/

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev

open Set WithLp
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable {n : ℕ} {Ω : Set (E n)} {χ F C D P A Q : ℝ}
  {Z U S G : V Ω} {Y W R H₀ : H Ω}

/-- Coefficient in the residual estimate: `F` controls the potential value difference,
`C` the treatment, `D` the potential jet difference, and `P,A,Q` the three contributions
to the projected proliferation bound. -/
@[expose] public noncomputable def cost (χ F C D P A Q : ℝ) : ℝ :=
  2 * (P + A + Q * (F + χ + 2)) + C + (F + χ + 2) + 1 + D + shift χ + χ

private lemma Difference.mu_bound (h : Difference χ Z U S G Y W R H₀)
    (hχ : 0 ≤ χ) (hf : ‖G.fst‖ ≤ F * ‖Z.fst‖) (hF : 0 ≤ F) :
    ‖J Ω U.fst‖ ≤ (F + χ + 2) * (‖Z‖ + ‖S.fst‖) := by
  rw [h.chem]
  have hz : ‖Z.fst‖ ≤ ‖Z‖ := WithLp.norm_fst_le _ Z
  have ht := (norm_sub_le (J Ω G.fst - χ • J Ω S.fst + Z) (J Ω Z.fst)).trans
    (add_le_add ((norm_add_le _ Z).trans (add_le_add (norm_sub_le _ _) le_rfl))
      ((J_norm_le _).trans hz))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ] at ht
  linarith only [ht, (J_norm_le _).trans (hf.trans (mul_le_mul_of_nonneg_left hz hF)),
    mul_le_mul_of_nonneg_left (J_norm_le S.fst) hχ, mul_nonneg hF (norm_nonneg S.fst),
    mul_nonneg hχ (norm_nonneg Z), norm_nonneg S.fst]

private lemma Difference.source_bound (h : Difference χ Z U S G Y W R H₀)
    (hχ : 0 ≤ χ) (hf : ‖G.fst‖ ≤ F * ‖Z.fst‖) (hF : 0 ≤ F)
    (hp : 0 ≤ P) (ha : 0 ≤ A) (hq : 0 ≤ Q)
    (hr : ‖J Ω R‖ ≤ P * ‖Z.fst‖ + A * ‖S.fst‖ + Q * ‖J Ω U.fst‖) :
    ‖J Ω R‖ ≤ (P + A + Q * (F + χ + 2)) * (‖Z‖ + ‖S.fst‖) := by
  rw [add_mul, add_mul P A, mul_assoc Q]
  exact hr.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ((WithLp.norm_fst_le _ Z).trans
      (le_add_of_nonneg_right (norm_nonneg _))) hp)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) ha))
    (mul_le_mul_of_nonneg_left (h.mu_bound hχ hf hF) hq))

private lemma Difference.residual_norm (h : Difference χ Z U S G Y W R H₀) (hχ : 0 ≤ χ) :
    ‖project Y W + principal χ Z U S G‖ ≤ 2 * ‖J Ω R‖ + ‖H₀‖ + ‖J Ω U.fst‖ + ‖Z‖ + ‖G‖ +
      shift χ * (‖Z‖ + ‖S.fst‖) + χ * ‖Z‖ := by
  let a := J Ω R - J Ω H₀ + J Ω U.fst + Z - G + shift χ • J Ω Z.fst
  let b := -J Ω R - χ • J Ω Z.fst + shift χ • J Ω S.fst
  have he : project Y W + principal χ Z U S G = toLp 2 (a, b) := by
    rw [project, principal, ← toLp_add]
    congr 1
    apply Prod.ext
    · change J Ω Y + (U + Z - G + shift χ • J Ω Z.fst) = a
      unfold a
      rw [← h.first]
      abel
    · change J Ω W + (S - χ • Z + shift χ • J Ω S.fst) = b
      rw [← add_assoc, h.second]
  have hp : ‖(toLp 2 (a, b) : Pair Ω)‖ ≤ ‖a‖ + ‖b‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [prod_norm_sq_eq_of_L2, toLp_fst, toLp_snd]
    nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)]
  have hk : 0 ≤ shift χ := by unfold shift; positivity
  have hz := (J_norm_le Z.fst).trans (WithLp.norm_fst_le _ Z)
  have ha : ‖a‖ ≤ ‖J Ω R‖ + ‖H₀‖ + ‖J Ω U.fst‖ + ‖Z‖ + ‖G‖ + shift χ * ‖Z‖ := by
    dsimp [a]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add le_rfl (J_norm_le _))) le_rfl)) le_rfl)) le_rfl)) ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left hz hk
  have hb : ‖b‖ ≤ ‖J Ω R‖ + χ * ‖Z‖ + shift χ * ‖S.fst‖ := by
    dsimp [b]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
    · rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz hχ)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
      exact mul_le_mul_of_nonneg_left (J_norm_le _) hk
  rw [he]
  linarith only [ha, hb, hp]

private lemma Difference.residual_le (h : Difference χ Z U S G Y W R H₀)
    (hχ : 0 ≤ χ) (hF : 0 ≤ F) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hp : 0 ≤ P) (ha : 0 ≤ A) (hq : 0 ≤ Q)
    (hf : ‖G.fst‖ ≤ F * ‖Z.fst‖) (hc' : ‖H₀‖ ≤ C * ‖Z.fst‖) (hd' : ‖G‖ ≤ D * ‖Z‖)
    (hr : ‖J Ω R‖ ≤ P * ‖Z.fst‖ + A * ‖S.fst‖ + Q * ‖J Ω U.fst‖) :
    ‖project Y W + principal χ Z U S G‖ ≤ cost χ F C D P A Q * (‖Z‖ + ‖S.fst‖) := by
  have hz := mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ Z) hc
  unfold cost
  linarith only [h.residual_norm hχ, h.mu_bound hχ hf hF, h.source_bound hχ hf hF hp ha hq hr,
    hc'.trans hz, hd', norm_nonneg S.fst, mul_nonneg hc (norm_nonneg S.fst),
    mul_nonneg hd (norm_nonneg S.fst), mul_nonneg hχ (norm_nonneg S.fst)]

/-- For a difference system with nonnegative `χ` and nonnegative coefficients bounding
the potential value and jet differences, treatment difference and projected proliferation
as stated, the squared residual is at most four times the squared cost times the
shifted pairing with the projected state. -/
public theorem Difference.residual (h : Difference χ Z U S G Y W R H₀)
    (hχ : 0 ≤ χ) (hF : 0 ≤ F) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hp : 0 ≤ P) (ha : 0 ≤ A) (hq : 0 ≤ Q)
    (hf : ‖G.fst‖ ≤ F * ‖Z.fst‖) (hc' : ‖H₀‖ ≤ C * ‖Z.fst‖) (hd' : ‖G‖ ≤ D * ‖Z‖)
    (hr : ‖J Ω R‖ ≤ P * ‖Z.fst‖ + A * ‖S.fst‖ + Q * ‖J Ω U.fst‖) :
    ‖project Y W + principal χ Z U S G‖ ^ 2 ≤
      4 * cost χ F C D P A Q ^ 2 * ⟪principal χ Z U S G, project Z.fst S.fst⟫ := by
  have hl : (‖Z‖ + ‖S.fst‖) ^ 2 ≤ 4 * ⟪principal χ Z U S G, project Z.fst S.fst⟫ := by
    nlinarith only [h.coercive, sq_nonneg (‖Z‖ - ‖S.fst‖), sq_nonneg ‖project Z.fst S.fst‖]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (h.residual_le hχ hF hc hd hp ha hq hf hc' hd' hr) 2).trans ?_
  rw [mul_pow, mul_assoc 4, mul_left_comm 4]
  exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
