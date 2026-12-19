/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQPotential
public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingBudgetInverse
import MathlibExt.GameTheory.MechanismDesign.JQContinuumEstimates
import MathlibExt.GameTheory.MechanismDesign.JQPotentialUpdate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slack after one DIMINISH step at one price (JQ Lemma 22, inequality (8))

Lemma 22 of Jin, Lu, Qi, Tang and Xiao, *Tight approximation ratio of anonymous pricing*
(arXiv:1811.00763v1, §5.5, proof in Appendix H) bounds the slack in inequality (E2) of the proof of
Lemma 20 from below. In the `k`-th process of SUBROUTINE, buyer `k`'s CDF value `F = F_k(p)`
becomes `F̄ = F̄_k(p)` by lowering its potential by `∆_k > 0`, and the threshold of the continuous
component moves from `γ = γ_k` to `γ̄ = γ̄_k` with `R(γ̄) = R(γ) + ∆_k`. Inequality (8) reads
`γ - [F + p (1 - F)] - (p - 1) (F̄ - F) / (e^{Q(γ̄) - Q(γ)} - 1) ≥ γ*² ∆* / κ*`.

`le_slack_of_diminish` proves (8) at one price `p`, with `R`, `Q` and `pricingPotential` the
canonical functions. Correspondence with the source:

* `1 < v* ≤ p ≤ γ*` and `1 < γ̄ < γ ≤ γ*`: the chain `γ* ≥ γ_k > γ̄_k ≥ ū_k ≥ p ≥ v̄_k ≥ v* > 1`
  at the start of Appendix H (under `∆_k > 0`); here `p ≤ γ` is not assumed, it follows from the
  slack hypothesis;
* `R(γ̄) = R(γ) + ∆` with `∆ ≤ ∆*`: the definition of `γ̄_k` and `∆_k ≤ ∆ ≤ ∆*` (Algorithm 3 and
  line (4) of Algorithm 2);
* `∆* = (v* - 1) / (3 γ*²) κ* δ*`, `0 < κ* ≤ 1`, `0 < δ* ≤ 1/2`: line (6) of Algorithm 1 and
  Lemmas 13 and 34;
* `F̄ = p F / (p e^{-∆} + (p - 1) F (1 - e^{-∆}))` with `0 < F ≤ 1`: Eq. (3) is the equality of
  potentials `Ψ(p, F̄) = Ψ(p, F) - ∆_k` (Algorithm 3, lines 4 and 8), and this price-value form
  follows by rearranging it, as in the proof of Lemma 33 (Appendix H). For `p > 1`, a nonnegative
  decrement and both values in `(0, 1]`, `pricingPotential_sub_iff` gives the equivalence. The
  slack bound below instead assumes the displayed formula at `p`, without a range premise on `F̄`;
* `R(γ) + Ψ(p, F) ≤ R(p) - δ*`: in the proof of Lemma 36 the source derives this single-buyer
  form, `R(γ_k) - R(p̂) ≤ -δ*` with `R(p̂) = R(p) - Ψ(p, {F_k})`, from the induction hypothesis
  `R(γ) + Ψ(p, {F_i}_{i=1}^n) ≤ R(p) - δ*`; here it is a hypothesis.

The denominator `e^{Q(γ̄) - Q(γ)} - 1` is positive because `γ̄ < γ` and `Q` decreases. At
`γ̄ = γ` (so `∆ = 0`) it is `0`, and Lean's `x / 0 = 0` turns the third term into `0`; the source
excludes this case (`∆_k > 0`). The proof follows Parts I–III of Appendix H (Lemmas 32–36),
with the inequality of Lemma 28.1 (Appendix B.3) and the convexity of `R` (Lemma 3); those steps
are private. The comparison `R(a) - R(b) ≤ b (Q(a) - Q(b))` is the public `Q_sub_le_R_sub_le`.
This is an inequality between real numbers; no probability law is constructed.
-/

@[expose] public section

open Real Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

/-! ### Analytic facts about `R` and `Q` (Lemma 3 and Lemma 28.1) -/

/-- Second derivative of `R`: `R''(p) = 2 (p² + 1) / (p (p² - 1)²)` on `(1, ∞)` (Lemma 3.1). -/
private theorem hasDerivAt_RDeriv {p : ℝ} (hp : 1 < p) :
    HasDerivAt RDeriv (2 * (p ^ 2 + 1) / (p * (p ^ 2 - 1) ^ 2)) p := by
  have hp0 : p ≠ 0 := by linarith
  have hp2 : p ^ 2 ≠ 0 := by positivity
  have hd : p ^ 2 - 1 ≠ 0 := by nlinarith
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
  have hq : HasDerivAt (fun x : ℝ => x ^ 2 / (x ^ 2 - 1))
      ((2 * p * (p ^ 2 - 1) - p ^ 2 * (2 * p)) / (p ^ 2 - 1) ^ 2) p :=
    h1.div (h1.sub_const 1) hd
  have hlog := hq.log (div_pos (by positivity) (by nlinarith)).ne'
  have h2 : HasDerivAt (fun x : ℝ => 2 / (x ^ 2 - 1))
      (-(2 * (2 * p)) / (p ^ 2 - 1) ^ 2) p := by
    have := (hasDerivAt_const p (2 : ℝ)).div (h1.sub_const 1) hd
    convert this using 1
    ring
  have hsub := hlog.sub h2
  unfold RDeriv
  convert hsub using 1
  field_simp
  ring

/-- `R'` is strictly increasing on `(1, ∞)` (`R` is strictly convex, Lemma 3.1). -/
private theorem strictMonoOn_RDeriv : StrictMonoOn RDeriv (Ioi 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1)
    (fun x hx => (hasDerivAt_RDeriv hx).continuousAt.continuousWithinAt) (fun x hx => ?_)
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_RDeriv hx).deriv]
  have hx0 : 0 < x := by linarith [mem_Ioi.1 hx]
  have hd : 0 < x ^ 2 - 1 := by nlinarith [mem_Ioi.1 hx]
  positivity

/-- Upper bound on `|R'(p)|`: `-R'(p) ≤ 1 / (p² - p)` for `p > 1` (Lemma 3.3). -/
private theorem neg_RDeriv_le_inv_sq_sub {p : ℝ} (hp : 1 < p) : -RDeriv p ≤ 1 / (p ^ 2 - p) := by
  obtain ⟨h0, h1⟩ := inv_sq_mem hp
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p ^ 2 := by positivity
  have hd : 0 < p ^ 2 - 1 := by nlinarith
  have hsub : 0 < p ^ 2 - p := by nlinarith
  have hlog : Real.log (1 - (p ^ 2)⁻¹) ≤ -(p ^ 2)⁻¹ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - (p ^ 2)⁻¹ by linarith)
    linarith
  have heq : Real.log (p ^ 2 / (p ^ 2 - 1)) = -Real.log (1 - (p ^ 2)⁻¹) := by
    have : 1 - (p ^ 2)⁻¹ = (p ^ 2 / (p ^ 2 - 1))⁻¹ := by field_simp
    rw [this, Real.log_inv, neg_neg]
  have h1' : -RDeriv p ≤ 2 / (p ^ 2 - 1) - 1 / p ^ 2 := by
    rw [RDeriv, heq]
    have : (p ^ 2)⁻¹ = 1 / p ^ 2 := by rw [one_div]
    linarith
  have h2' : 2 / (p ^ 2 - 1) - 1 / p ^ 2 ≤ 1 / (p ^ 2 - p) := by
    rw [sub_le_iff_le_add]
    have : 2 / (p ^ 2 - 1) ≤ 1 / (p ^ 2 - p) + 1 / p ^ 2 := by
      rw [div_add_div _ _ hsub.ne' hp2.ne', div_le_div_iff₀ hd (mul_pos hsub hp2)]
      nlinarith
    exact this
  exact h1'.trans h2'

/-- Convexity of `R`: `R a - R b ≤ (b - a) * (-R'(a))` for `1 < a ≤ b`. -/
private theorem R_sub_R_le_mul_neg_RDeriv {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    R a - R b ≤ (b - a) * (-RDeriv a) := by
  have hd : ∀ x, 1 < x → HasDerivAt (fun t => R t + (t - a) * (-RDeriv a))
      (RDeriv x - RDeriv a) x := by
    intro x hx
    have h1 := hasDerivAt_R' hx
    have h2 := ((hasDerivAt_id' x).sub_const a).mul_const (-RDeriv a)
    exact (h1.add h2).congr_deriv (by ring)
  have hmono : MonotoneOn (fun t => R t + (t - a) * (-RDeriv a)) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (hd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx =>
        (hd x (ha.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hxi := interior_subset hx
    rw [(hd x (ha.trans_le hxi.1)).deriv]
    have := strictMonoOn_RDeriv.monotoneOn ha (ha.trans_le hxi.1) hxi.1
    linarith
  have := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only [sub_self, zero_mul, add_zero] at this
  linarith

/-- `-R'(y) ≤ 1 / (y - 1)²` for `y > 1`, from `-R'(y) ≤ 1 / (y² - y)`. -/
private theorem neg_RDeriv_le_inv_sq_sub_one {y : ℝ} (hy : 1 < y) :
    -RDeriv y ≤ 1 / (y - 1) ^ 2 :=
  (neg_RDeriv_le_inv_sq_sub hy).trans (one_div_le_one_div_of_le (by nlinarith) (by nlinarith))

/-- **Lemma 28.1 (Appendix B.3).** For all `1 < x ≤ y`,
`1 - exp (-(R x - R y)) ≤ (1 - x / y) * (x + exp (R x - R y) - 1) / (x - 1)²`. -/
private theorem one_sub_exp_neg_R_sub_le {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    1 - Real.exp (-(R x - R y)) ≤
      (1 - x / y) * (x + Real.exp (R x - R y) - 1) / (x - 1) ^ 2 := by
  have hRxRy : 0 ≤ R x - R y :=
    sub_nonneg.2 (strictAntiOn_R.antitoneOn hx (hx.trans_le hxy) hxy)
  -- Step 1: `R x - R y ≤ (1 - x / y) * x / (x - 1)²`
  have hG : R x - R y ≤ (1 - x / y) * x / (x - 1) ^ 2 := by
    let G : ℝ → ℝ := fun t => R x - R t - (1 - x / t) * x / (x - 1) ^ 2
    have hGd : ∀ t, 1 < t →
        HasDerivAt G (-RDeriv t - x ^ 2 / (t ^ 2 * (x - 1) ^ 2)) t := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith
      have hx1 : x - 1 ≠ 0 := by linarith
      have h1 := (hasDerivAt_R' ht).const_sub (R x)
      have h2 : HasDerivAt (fun u : ℝ => (1 - x / u) * x / (x - 1) ^ 2)
          (x ^ 2 / (t ^ 2 * (x - 1) ^ 2)) t := by
        have hdiv : HasDerivAt (fun u : ℝ => x / u) (-x / t ^ 2) t :=
          ((hasDerivAt_const t x).div (hasDerivAt_id' t) ht0).congr_deriv (by ring)
        have hsub := hdiv.const_sub 1
        have hmul := (hsub.mul_const x).div_const ((x - 1) ^ 2)
        exact hmul.congr_deriv (by field_simp)
      exact (h1.sub h2).congr_deriv (by ring)
    have hGanti : AntitoneOn G (Ici x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici x)
        (fun t ht => (hGd t (hx.trans_le ht)).continuousAt.continuousWithinAt)
        (fun t ht =>
          (hGd t (hx.trans_le (interior_subset ht))).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      rw [interior_Ici] at ht
      have ht1 : 1 < t := hx.trans ht
      rw [(hGd t ht1).deriv]
      have h1 := neg_RDeriv_le_inv_sq_sub_one ht1
      have h2 : 1 / (t - 1) ^ 2 ≤ x ^ 2 / (t ^ 2 * (x - 1) ^ 2) := by
        have hx1 : 0 < x - 1 := by linarith
        have ht1' : 0 < t - 1 := by linarith
        have ht0 : 0 < t := by linarith
        rw [div_le_div_iff₀ (pow_pos ht1' 2) (mul_pos (pow_pos ht0 2) (pow_pos hx1 2))]
        have hlin : t * (x - 1) ≤ x * (t - 1) := by nlinarith [ht.out]
        have hmul : (t * (x - 1)) ^ 2 ≤ (x * (t - 1)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlin 2
        linarith
      linarith
    have hGx : G x = 0 := by
      simp only [G, sub_self, div_self (show x ≠ 0 by linarith), zero_mul, zero_div]
    have := hGanti (mem_Ici.2 le_rfl) hxy hxy
    rw [hGx] at this
    simp only [G] at this
    linarith
  -- Step 2: combine `1 - exp(-z) ≤ z` and `exp(z) - 1 ≥ 0`
  have h1 : 1 - Real.exp (-(R x - R y)) ≤ R x - R y := by
    have := Real.add_one_le_exp (-(R x - R y))
    linarith
  have h2 : (1 - x / y) * x / (x - 1) ^ 2 ≤
      (1 - x / y) * (x + Real.exp (R x - R y) - 1) / (x - 1) ^ 2 := by
    have hy0 : 0 < y := by linarith
    have h1xy : 0 ≤ 1 - x / y := sub_nonneg.2 ((div_le_one hy0).2 hxy)
    have hexp : 0 ≤ Real.exp (R x - R y) - 1 := sub_nonneg.2 (Real.one_le_exp hRxRy)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) h1xy) (sq_nonneg _)
  exact h1.trans (hG.trans h2)

/-! ### Lemmas 32–36 (Appendix H) -/

/-- **Lemmas 33 and 34.** Under `1 < p`, `0 < F ≤ 1`, `0 ≤ D ≤ 1/2`, and
the diminished CDF formula, `F' - F ≤ 2 D² + (F + p (1 - F)) (D / p) F`. -/
private theorem cdf_diff_le {p F F' D : ℝ} (hp : 1 < p) (hF0 : 0 < F) (hF1 : F ≤ 1)
    (hD0 : 0 ≤ D) (hD1 : D ≤ 1 / 2)
    (hF' : F' = p * F / (p * Real.exp (-D) + (p - 1) * F * (1 - Real.exp (-D)))) :
    F' - F ≤ 2 * D ^ 2 + (F + p * (1 - F)) * (D / p) * F := by
  have hp0 : 0 < p := by linarith
  set t : ℝ := (F + p * (1 - F)) / p with htdef
  have ht0 : 0 ≤ t := div_nonneg (by nlinarith) hp0.le
  have ht1 : t ≤ 1 := by
    rw [htdef, div_le_one hp0]
    nlinarith
  have hden_eq : p * Real.exp (-D) + (p - 1) * F * (1 - Real.exp (-D)) =
      p * (1 - t * (1 - Real.exp (-D))) := by
    rw [htdef]
    field_simp
    ring
  have hexp_le : 1 - Real.exp (-D) ≤ D := by
    have := Real.add_one_le_exp (-D)
    linarith
  have hexp_ge : 0 ≤ 1 - Real.exp (-D) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have htD : t * D ≤ 1 / 2 := by nlinarith
  have h1tD : 0 < 1 - t * D := by linarith
  have h1te : 1 - t * D ≤ 1 - t * (1 - Real.exp (-D)) := by
    nlinarith [mul_le_mul_of_nonneg_left hexp_le ht0]
  have hF'_le : F' ≤ F / (1 - t * D) := by
    rw [hF', hden_eq, mul_div_mul_left _ _ hp0.ne']
    exact div_le_div_of_nonneg_left hF0.le h1tD h1te
  have hdiff1 : F' - F ≤ (t * D) / (1 - t * D) * F := by
    have : F / (1 - t * D) - F = (t * D) / (1 - t * D) * F := by
      field_simp
      ring
    linarith
  have hquad : (t * D) / (1 - t * D) ≤ 2 * (t * D) ^ 2 + t * D := by
    rw [div_le_iff₀ h1tD]
    have htD0 : 0 ≤ t * D := mul_nonneg ht0 hD0
    nlinarith [mul_nonneg (sq_nonneg (t * D)) (show 0 ≤ 1 - 2 * (t * D) by linarith)]
  have hdiff2 : (t * D) / (1 - t * D) * F ≤ (2 * (t * D) ^ 2 + t * D) * F :=
    mul_le_mul_of_nonneg_right hquad hF0.le
  have htail : 2 * (t * D) ^ 2 * F ≤ 2 * D ^ 2 := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have : 2 * (t * D) ^ 2 * F = 2 * (t ^ 2 * F) * D ^ 2 := by ring
    rw [this]
    have ht2F : t ^ 2 * F ≤ 1 := by nlinarith
    nlinarith [sq_nonneg D]
  have hlin : t * D * F = (F + p * (1 - F)) * (D / p) * F := by
    rw [htdef]
    ring
  linarith

/-- **Lemma 32.** Bounds the third term of (8) using
`e^{Q(γ') - Q(γ)} - 1 ≥ Δ / γ` and `cdf_diff_le`. -/
private theorem mul_sub_div_exp_sub_le {γs Ds γ γ' D p F F' : ℝ} (hp : 1 < p) (hpγs : p ≤ γs)
    (hγ' : 1 < γ') (hγ'γ : γ' < γ) (hγ : γ ≤ γs) (hR : R γ' = R γ + D)
    (hDs : D ≤ Ds) (hD1 : D ≤ 1 / 2) (hF0 : 0 < F) (hF1 : F ≤ 1)
    (hF' : F' = p * F / (p * Real.exp (-D) + (p - 1) * F * (1 - Real.exp (-D)))) :
    (p - 1) * (F' - F) / (Real.exp (Q γ' - Q γ) - 1) ≤
      2 * γs ^ 2 * Ds + γ * (F + p * (1 - F)) * (1 - 1 / p) * F := by
  have hDpos : 0 < D := by
    have := strictAntiOn_R hγ' (hγ'.trans hγ'γ) hγ'γ
    linarith
  have hγ0 : 0 < γ := by linarith
  have hQdiff : D / γ ≤ Q γ' - Q γ := by
    have h := (Q_sub_le_R_sub_le hγ' hγ'γ.le).2
    rw [hR, add_sub_cancel_left] at h
    rw [div_le_iff₀ hγ0]
    linarith
  have hden_ge : D / γ ≤ Real.exp (Q γ' - Q γ) - 1 := by
    have := Real.add_one_le_exp (Q γ' - Q γ)
    linarith
  have hden_pos : 0 < Real.exp (Q γ' - Q γ) - 1 := lt_of_lt_of_le (div_pos hDpos hγ0) hden_ge
  have hcd := cdf_diff_le hp hF0 hF1 hDpos.le hD1 hF'
  have hnum_le : (p - 1) * (F' - F) ≤
      (p - 1) * (2 * D ^ 2 + (F + p * (1 - F)) * (D / p) * F) :=
    mul_le_mul_of_nonneg_left hcd (by linarith)
  have hdiv : (p - 1) * (F' - F) / (Real.exp (Q γ' - Q γ) - 1) ≤
      (p - 1) * (2 * D ^ 2 + (F + p * (1 - F)) * (D / p) * F) / (D / γ) := by
    have hnum_nonneg : 0 ≤ (p - 1) * (2 * D ^ 2 + (F + p * (1 - F)) * (D / p) * F) := by
      have hp0 : 0 < p := by linarith
      have : 0 ≤ F + p * (1 - F) := by nlinarith
      positivity
    exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
      (div_le_div_of_nonneg_left hnum_nonneg (div_pos hDpos hγ0) hden_ge)
  have hsimp : (p - 1) * (2 * D ^ 2 + (F + p * (1 - F)) * (D / p) * F) / (D / γ) =
      2 * (p - 1) * γ * D + γ * (F + p * (1 - F)) * (1 - 1 / p) * F := by
    have hp0 : p ≠ 0 := by linarith
    have hDne : D ≠ 0 := hDpos.ne'
    field_simp
  rw [hsimp] at hdiv
  have hquad : 2 * (p - 1) * γ * D ≤ 2 * γs ^ 2 * Ds := by
    have h1 : (p - 1) * γ ≤ γs ^ 2 := by nlinarith
    nlinarith
  linarith

/-- **Lemma 35.** If `R(p̂) = R(p) - ln(1 + p (1 - F) / F)` with
`p > 1`, `p̂ > 1` and `0 < F ≤ 1`, then `1 / p̂ ≤ 1 / (F + p (1 - F)) - (1 - 1 / p) F`. -/
private theorem one_div_le_of_R_eq_sub {p pHat F : ℝ} (hp : 1 < p) (hpHat : 1 < pHat) (hF0 : 0 < F)
    (hF1 : F ≤ 1)
    (hRp : R pHat = R p - Real.log (1 + p * (1 - F) / F)) :
    1 / pHat ≤ 1 / (F + p * (1 - F)) - (1 - 1 / p) * F := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have harg : 1 ≤ 1 + p * (1 - F) / F := by
    have : 0 ≤ p * (1 - F) / F := div_nonneg (mul_nonneg hp0.le (by linarith)) hF0.le
    linarith
  have hlog0 : 0 ≤ Real.log (1 + p * (1 - F) / F) := Real.log_nonneg harg
  have hp_le : p ≤ pHat := by
    by_contra h
    push Not at h
    have := strictAntiOn_R hpHat hp h
    linarith
  set z : ℝ := Real.exp (R p - R pHat) with hzdef
  have hz_eq : z = 1 + p * (1 - F) / F := by
    rw [hzdef, show R p - R pHat = Real.log (1 + p * (1 - F) / F) by linarith,
      Real.exp_log (by linarith)]
  have hz1 : 1 ≤ z := by linarith
  have hzpos : 0 < z := by linarith
  have hpz : 0 < p + z - 1 := by linarith
  have hF_eq : F = p / (p + z - 1) := by
    rw [eq_div_iff hpz.ne']
    have : (z - 1) * F = p * (1 - F) := by
      have : z - 1 = p * (1 - F) / F := by linarith
      rw [this, div_mul_cancel₀ _ hF0.ne']
    linarith
  have hFp_eq : F + p * (1 - F) = p * z / (p + z - 1) := by
    rw [hF_eq]
    field_simp
    ring
  have hineq := one_sub_exp_neg_R_sub_le hp hp_le
  have hexp_inv : Real.exp (-(R p - R pHat)) = z⁻¹ := by
    rw [hzdef, Real.exp_neg]
  rw [hexp_inv, ← hzdef] at hineq
  have hpHat0 : 0 < pHat := by linarith
  -- Algebraic equivalence with `1 - z⁻¹ ≤ (1 - p / pHat) * (p + z - 1) / (p - 1)²`
  have hrw : 1 / (F + p * (1 - F)) - (1 - 1 / p) * F - 1 / pHat =
      (p - 1) ^ 2 / (p * (p + z - 1)) *
        ((1 - p / pHat) * (p + z - 1) / (p - 1) ^ 2 - (1 - z⁻¹)) := by
    rw [hFp_eq, hF_eq]
    field_simp
    ring
  have hnonneg : 0 ≤ 1 / (F + p * (1 - F)) - (1 - 1 / p) * F - 1 / pHat := by
    rw [hrw]
    exact mul_nonneg (by positivity) (sub_nonneg.2 hineq)
  linarith

/-- **Lemma 36.** If `R(γ) + δ* ≤ R(p̂)` with `p̂ > 1`, `γ > 1`,
`δ* > 0`, then `p̂ ≤ γ` and `(p̂² - p̂) δ* ≤ γ - p̂`. -/
private theorem le_and_mul_le_of_R_add_le {pHat γ δs : ℝ} (hpHat : 1 < pHat) (hγ : 1 < γ)
    (hδ0 : 0 < δs)
    (hslack : R γ + δs ≤ R pHat) :
    pHat ≤ γ ∧ (pHat ^ 2 - pHat) * δs ≤ γ - pHat := by
  have hle : pHat ≤ γ := by
    by_contra h
    push Not at h
    have := strictAntiOn_R hγ hpHat h
    linarith
  refine ⟨hle, ?_⟩
  have h1 : δs ≤ (γ - pHat) * (-RDeriv pHat) := by
    have := R_sub_R_le_mul_neg_RDeriv hpHat hle
    linarith
  have h2 := neg_RDeriv_le_inv_sq_sub hpHat
  have hsub : 0 < pHat ^ 2 - pHat := by nlinarith
  have h3 : δs ≤ (γ - pHat) / (pHat ^ 2 - pHat) := by
    calc δs ≤ (γ - pHat) * (-RDeriv pHat) := h1
      _ ≤ (γ - pHat) * (1 / (pHat ^ 2 - pHat)) :=
          mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hle)
      _ = (γ - pHat) / (pHat ^ 2 - pHat) := by ring
  rw [le_div_iff₀ hsub] at h3
  linarith

private theorem le_slack_aux {γs Ds δs κ vs γ γ' D p F F' : ℝ}
    (hvs : 1 < vs) (hpv : vs ≤ p) (hpγs : p ≤ γs)
    (hγ' : 1 < γ') (hγ'γ : γ' < γ) (hγ : γ ≤ γs)
    (hR : R γ' = R γ + D) (hDs : D ≤ Ds)
    (hδ0 : 0 < δs) (hδ1 : δs ≤ 1 / 2)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    (hF0 : 0 < F) (hF1 : F ≤ 1)
    (hF' : F' = p * F / (p * Real.exp (-D) + (p - 1) * F * (1 - Real.exp (-D))))
    (hslack : R γ + Real.log (1 + p * (1 - F) / F) ≤ R p - δs) :
    γs ^ 2 * Ds / κ ≤
      γ - (F + p * (1 - F)) - (p - 1) * (F' - F) / (Real.exp (Q γ' - Q γ) - 1) := by
  have hp : 1 < p := hvs.trans_le hpv
  have hγ1 : 1 < γ := hγ'.trans hγ'γ
  have hγs1 : 1 < γs := hγ1.trans_le hγ
  -- Deduce `D ≤ 1 / 2` from `D ≤ Ds` and `Ds = (vs - 1) / (3 γs²) * κ * δs ≤ δs ≤ 1/2`
  have hDs_le_δs : Ds ≤ δs := by
    rw [hDs_def]
    have hfrac : (vs - 1) / (3 * γs ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [hpv.trans hpγs]
    have hprod : (vs - 1) / (3 * γs ^ 2) * κ ≤ 1 := by
      have : 0 ≤ (vs - 1) / (3 * γs ^ 2) := div_nonneg (by linarith) (by positivity)
      nlinarith
    nlinarith
  have hD1 : D ≤ 1 / 2 := hDs.trans (hDs_le_δs.trans hδ1)
  -- Part I: Lemma 32
  have hpart1 := mul_sub_div_exp_sub_le hp hpγs hγ' hγ'γ hγ hR hDs hD1 hF0 hF1 hF'
  have hFp_ge : 1 ≤ F + p * (1 - F) := by nlinarith
  have hγ0 : 0 < γ := by linarith
  have hrew1 : γ - (F + p * (1 - F)) -
      (2 * γs ^ 2 * Ds + γ * (F + p * (1 - F)) * (1 - 1 / p) * F) =
      -2 * γs ^ 2 * Ds + γ * (F + p * (1 - F)) *
        (-1 / γ + 1 / (F + p * (1 - F)) - (1 - 1 / p) * F) := by
    have hFp0 : F + p * (1 - F) ≠ 0 := by linarith
    field_simp
    ring
  -- Part II: define `pHat = Rinv (R p - Ψ(p, F))` and apply Lemmas 35 and 36
  have hRp_pos : 0 < R p - Real.log (1 + p * (1 - F) / F) := by
    have := R_pos hγ1
    linarith
  set pHat : ℝ := Rinv (R p - Real.log (1 + p * (1 - F) / F)) with hpHatdef
  have hpHat1 : 1 < pHat := one_lt_Rinv hRp_pos
  have hRpHat : R pHat = R p - Real.log (1 + p * (1 - F) / F) := R_Rinv hRp_pos
  have hpart2 := one_div_le_of_R_eq_sub hp hpHat1 hF0 hF1 hRpHat
  have ⟨hpHat_le_γ, hpart3⟩ := le_and_mul_le_of_R_add_le hpHat1 hγ1 hδ0 (by linarith)
  have hinv_nonneg : 0 ≤ 1 / pHat - 1 / γ :=
    sub_nonneg.2 (one_div_le_one_div_of_le (by linarith) hpHat_le_γ)
  have hpart2_step :
      -2 * γs ^ 2 * Ds + (γ - pHat) / pHat ≤
        -2 * γs ^ 2 * Ds + γ * (F + p * (1 - F)) *
          (-1 / γ + 1 / (F + p * (1 - F)) - (1 - 1 / p) * F) := by
    have h1 : 1 / pHat - 1 / γ ≤ -1 / γ + 1 / (F + p * (1 - F)) - (1 - 1 / p) * F := by
      linarith [show (-1 : ℝ) / γ = -(1 / γ) by ring]
    have h2 : γ * (1 / pHat - 1 / γ) ≤ γ * (F + p * (1 - F)) * (1 / pHat - 1 / γ) := by
      have : γ ≤ γ * (F + p * (1 - F)) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hinv_nonneg
    have h3 : γ * (F + p * (1 - F)) * (1 / pHat - 1 / γ) ≤
        γ * (F + p * (1 - F)) * (-1 / γ + 1 / (F + p * (1 - F)) - (1 - 1 / p) * F) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : (γ - pHat) / pHat = γ * (1 / pHat - 1 / γ) := by
      have hpHat0 : pHat ≠ 0 := by linarith
      field_simp
    linarith
  -- Part III: bound `(γ - pHat) / pHat ≥ (pHat - 1) * δs ≥ (vs - 1) * δs = 3 γs² Ds / κ`
  have hp_le_pHat : p ≤ pHat := by
    have harg : 1 ≤ 1 + p * (1 - F) / F := by
      have : 0 ≤ p * (1 - F) / F := div_nonneg (mul_nonneg (by linarith) (by linarith)) hF0.le
      linarith
    have hlog0 : 0 ≤ Real.log (1 + p * (1 - F) / F) := Real.log_nonneg harg
    by_contra h
    push Not at h
    have := strictAntiOn_R hpHat1 hp h
    linarith
  have hpart3_div : (pHat - 1) * δs ≤ (γ - pHat) / pHat := by
    rw [le_div_iff₀ (by linarith)]
    have : (pHat - 1) * δs * pHat = (pHat ^ 2 - pHat) * δs := by ring
    linarith
  have hvs_bound : (vs - 1) * δs ≤ (pHat - 1) * δs :=
    mul_le_mul_of_nonneg_right (by linarith) hδ0.le
  have hDs_eq : (vs - 1) * δs = 3 * (γs ^ 2 * Ds / κ) := by
    rw [hDs_def]
    have hγs0 : γs ≠ 0 := by linarith
    field_simp
  have hDs0 : 0 ≤ Ds := by
    rw [hDs_def]
    have : 0 < vs - 1 := by linarith
    positivity
  have hfinal : γs ^ 2 * Ds / κ ≤ -2 * γs ^ 2 * Ds + 3 * (γs ^ 2 * Ds / κ) := by
    have hκ_ge : 1 ≤ 1 / κ := (one_le_div hκ0).2 hκ1
    have : 2 * (γs ^ 2 * Ds) ≤ 2 * (γs ^ 2 * Ds / κ) := by
      have : γs ^ 2 * Ds * 1 ≤ γs ^ 2 * Ds * (1 / κ) :=
        mul_le_mul_of_nonneg_left hκ_ge (by positivity)
      simpa [div_eq_mul_inv] using this
    linarith
  linarith


/-- **Lower bound on the slack after a potential decrease at one price.** Let
`1 < v* ≤ p ≤ γ*`, `1 < γ̄ < γ ≤ γ*`, `R(γ̄) = R(γ) + ∆` with
`∆ ≤ ∆* = (v* - 1) / (3 γ*²) κ* δ*`, `0 < κ* ≤ 1`, `0 < δ* ≤ 1/2` and `0 < F(p) ≤ 1`, and let
`F̄(p) = p F(p) / (p e^{-∆} + (p - 1) F(p) (1 - e^{-∆}))`.
If the one-buyer slack `R(γ) + Ψ(p, F) ≤ R(p) - δ*` holds, then
`γ*² ∆* / κ* ≤ γ - (F(p) + p (1 - F(p))) - (p - 1) (F̄(p) - F(p)) / (e^{Q(γ̄) - Q(γ)} - 1)`.

In DIMINISH the authors use old and new CDF values in the update interval `0 < p ≤ ū`. Here the
new value at `p` is specified by the displayed formula; it need not be in `(0, 1]`. The one-buyer
slack is assumed here; the paper derives it from its global induction hypothesis
`R(γ) + Ψ(p, {F_i}) ≤ R(p) - δ*`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.5, Lemma 22, Eq. (8), proved in
Appendix H; the one-buyer slack is derived there in the proof of Lemma 36. -/
theorem le_slack_of_diminish {F F' : ℝ → ℝ} {γs Ds δs κ vs γ γ' D p : ℝ}
    (hvs : 1 < vs) (hpv : vs ≤ p) (hpγs : p ≤ γs)
    (hγ' : 1 < γ') (hγ'γ : γ' < γ) (hγ : γ ≤ γs)
    (hR : R γ' = R γ + D) (hDs : D ≤ Ds)
    (hδ0 : 0 < δs) (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    (hF0 : 0 < F p) (hF1 : F p ≤ 1)
    (hF' : F' p = p * F p / (p * Real.exp (-D) + (p - 1) * F p * (1 - Real.exp (-D))))
    (hslack : R γ + pricingPotential F p ≤ R p - δs) :
    γs ^ 2 * Ds / κ ≤
      γ - (F p + p * (1 - F p)) - (p - 1) * (F' p - F p) / (Real.exp (Q γ' - Q γ) - 1) := by
  rw [pricingPotential_eq_log] at hslack
  exact le_slack_aux hvs hpv hpγs hγ' hγ'γ hγ hR hDs hδ0 hδ1 hκ0 hκ1 hDs_def hF0 hF1 hF' hslack

end MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
