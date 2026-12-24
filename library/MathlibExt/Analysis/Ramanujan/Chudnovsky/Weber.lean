/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import MathlibExt.Analysis.Ramanujan.Chudnovsky.KleinJ

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# Weber's modular functions

Weber's functions through Mathlib's Dedekind `η`:
`f(z) = e^{-πi/24} η((z+1)/2)/η(z)`, `f₁(z) = η(z/2)/η(z)`, `f₂(z) = √2 η(2z)/η(z)`.
They are holomorphic and nonvanishing on the upper half-plane, are permuted by `z ↦ z + 1`
and `z ↦ -1/z` up to roots of unity, satisfy Weber's identity `(f²⁴ - 16)³ = j f²⁴`, and have
the cusp behaviour `f(z) e^{2πiz/48} → 1`.

## Proof of Weber's identity

The transformation laws follow from those of `η`; the law under `z ↦ -1/z` is evaluated with
the square-root branch fixed by the sign of an imaginary or real part. The functions
`A = f²⁴`, `B = -f₁²⁴` and `C = -f₂²⁴` are permuted by `z ↦ z + 1` and `z ↦ -1/z`, so their
elementary symmetric functions are invariant under `SL₂(ℤ)`. Multiplied by `Δ`, each of
`A + B + C`, `ABC` and `AB + AC + BC + j` is a cusp form of weight `12`, hence a multiple of `Δ`,
so these three functions are constant. The product formulas at the cusp give `A + B + C = 48`
and `ABC = 4096`; the value of the third constant, `768`, is read off at `z = i`, where
`f₁(i) = f₂(i)` and `j(i) = 1728`. Weber's identity is then `(t - A)(t - B)(t - C) = 0` at
`t = A`.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §12.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open Complex Filter
open scoped Real Topology MatrixGroups ModularForm

noncomputable section

/-- **Weber's function $\mathfrak f$.** $\mathfrak f(z) = e^{-\pi i/24}\,\eta((z+1)/2)/\eta(z)$. -/
def weberF (z : ℂ) : ℂ := cexp (-(π * I / 24)) * ModularForm.eta ((z + 1) / 2) / ModularForm.eta z

/-- **Weber's function $\mathfrak f_1$.** $\mathfrak f_1(z) = \eta(z/2)/\eta(z)$. -/
def weberF1 (z : ℂ) : ℂ := ModularForm.eta (z / 2) / ModularForm.eta z

/-- **Weber's function $\mathfrak f_2$.** $\mathfrak f_2(z) = \sqrt2\,\eta(2z)/\eta(z)$. -/
def weberF2 (z : ℂ) : ℂ := ((√2 : ℝ) : ℂ) * ModularForm.eta (2 * z) / ModularForm.eta z

/-! ### The Dedekind eta function -/

private lemma eta_add_one (z : ℂ) :
    ModularForm.eta (z + 1) = cexp (π * I / 12) * ModularForm.eta z := by
  have h1 : cexp (2 * π * I * (z + 1)) = cexp (2 * π * I * z) := by
    rw [show 2 * π * I * (z + 1) = 2 * π * I * z + 2 * π * I by ring, exp_add, exp_two_pi_mul_I,
      mul_one]
  have h2 : cexp (2 * π * I * (z + 1) / 24) = cexp (π * I / 12) * cexp (2 * π * I * z / 24) := by
    rw [← exp_add]; congr 1; ring
  simp only [ModularForm.eta, ModularForm.eta_q_eq_pow, Function.Periodic.qParam, ofReal_ofNat]
  rw [h1, h2, mul_assoc]

private lemma eta_add_two (z : ℂ) :
    ModularForm.eta (z + 2) = cexp (π * I / 6) * ModularForm.eta z := by
  rw [show z + 2 = z + 1 + 1 by ring, eta_add_one, eta_add_one, ← mul_assoc, ← exp_add]
  congr 2; ring

private lemma eta_sub_two (z : ℂ) :
    ModularForm.eta (z - 2) = cexp (-(π * I / 6)) * ModularForm.eta z := by
  have := eta_add_two (z - 2)
  rw [sub_add_cancel] at this
  rw [this, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

private lemma eta_neg_inv {z : ℂ} (hz : 0 < z.im) :
    ModularForm.eta (-1 / z) = (Complex.sqrt I)⁻¹ * (Complex.sqrt z * ModularForm.eta z) := by
  simpa using ModularForm.eta_comp_eq_csqrt_I_inv (show z ∈ {z : ℂ | 0 < z.im} from hz)

private lemma eta_ne_zero' {z : ℂ} (hz : 0 < z.im) : ModularForm.eta z ≠ 0 :=
  ModularForm.eta_ne_zero hz

private lemma sqrt_sq' (x : ℂ) : Complex.sqrt x ^ 2 = x := by
  simp [Complex.sqrt]

private lemma re_sqrt_pos {x : ℂ} (hx : x.im ≠ 0) : 0 < (Complex.sqrt x).re := by
  rw [Complex.sqrt, cpow_inv_two_re]
  apply Real.sqrt_pos.2
  have := abs_re_lt_norm.2 hx
  have := neg_abs_le x.re
  linarith

private lemma im_sqrt_pos {x : ℂ} (hx : 0 < x.im) : 0 < (Complex.sqrt x).im := by
  rw [Complex.sqrt, cpow_inv_two_im_eq_sqrt hx.le]
  apply Real.sqrt_pos.2
  have := abs_re_lt_norm.2 hx.ne'
  have := le_abs_self x.re
  linarith

private lemma eq_of_sq_eq_of_re_pos {x y : ℂ} (h : x ^ 2 = y ^ 2) (hx : 0 < x.re)
    (hy : 0 < y.re) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact h
  · rw [h, neg_re] at hx; linarith

private lemma eq_of_sq_eq_of_im_pos {x y : ℂ} (h : x ^ 2 = y ^ 2) (hx : 0 < x.im)
    (hy : 0 < y.im) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact h
  · rw [h, neg_im] at hx; linarith

-- `ε = e^{πi/24}`; every root of unity below is a power of it.
private lemma exp_eq_eps_pow (k : ℕ) : cexp (π * I * k / 24) = cexp (π * I / 24) ^ k := by
  rw [← exp_nat_mul]; congr 1; ring

private lemma exp_12 : cexp (π * I / 12) = cexp (π * I / 24) ^ 2 := by
  rw [← exp_eq_eps_pow]; congr 1; push_cast; ring

private lemma exp_6 : cexp (π * I / 6) = cexp (π * I / 24) ^ 4 := by
  rw [← exp_eq_eps_pow]; congr 1; push_cast; ring

private lemma exp_neg' (x : ℂ) : cexp (-x) = (cexp x)⁻¹ := Complex.exp_neg x

private lemma I_eq_eps_pow : I = cexp (π * I / 24) ^ 12 := by
  rw [← exp_eq_eps_pow, show (π : ℂ) * I * ((12 : ℕ) : ℂ) / 24 = π / 2 * I by push_cast; ring,
    exp_mul_I]
  simp [cos_pi_div_two, sin_pi_div_two]

private lemma sqrt_I_eq : Complex.sqrt I = cexp (π * I / 24) ^ 6 := by
  rw [sqrt_eq_exp I_ne_zero, log_I, ← exp_eq_eps_pow]; congr 1; push_cast; ring

private lemma eps_ne_zero : cexp (π * I / 24) ≠ 0 := exp_ne_zero _

/-- **$\mathfrak f$ does not vanish.** For $z$ in the upper half-plane, $\mathfrak f(z) \ne 0$. -/
theorem weberF_ne_zero {z : ℂ} (hz : 0 < z.im) : weberF z ≠ 0 := by
  have h2 : 0 < ((z + 1) / 2).im := by simp; linarith
  exact div_ne_zero (mul_ne_zero (exp_ne_zero _) (eta_ne_zero' h2)) (eta_ne_zero' hz)

/-- **Translation of $\mathfrak f$.** $\mathfrak f(z+1) = e^{-\pi i/24} \mathfrak f_1(z)$. -/
theorem weberF_add_one {z : ℂ} (hz : 0 < z.im) :
    weberF (z + 1) = cexp (-(π * I / 24)) * weberF1 z := by
  have h0 := eta_ne_zero' hz
  have h1 : 0 < (z / 2).im := by simp; linarith
  have h1' := eta_ne_zero' h1
  rw [weberF, weberF1, show (z + 1 + 1) / 2 = z / 2 + 1 by ring, eta_add_one, eta_add_one]
  have := eps_ne_zero
  field_simp

/-- **Translation of $\mathfrak f_1$.** $\mathfrak f_1(z+1) = e^{-\pi i/24} \mathfrak f(z)$. -/
theorem weberF1_add_one {z : ℂ} (hz : 0 < z.im) :
    weberF1 (z + 1) = cexp (-(π * I / 24)) * weberF z := by
  have h0 := eta_ne_zero' hz
  rw [weberF, weberF1, eta_add_one, exp_neg', exp_12]
  have := eps_ne_zero
  field_simp

/-- **Inversion of $\mathfrak f$.** $\mathfrak f(-1/z) = \mathfrak f(z)$. -/
theorem weberF_neg_inv {z : ℂ} (hz : 0 < z.im) : weberF (-1 / z) = weberF z := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  set a := (z + 1) / 2 - 1 with ha
  have ha' : 0 < a.im := by simp [a]; linarith
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha'
  have hb' : 0 < (-1 / a).im := by
    rw [neg_div, neg_im, div_im]
    simp only [one_im, zero_mul, zero_div, one_re, one_mul, zero_sub, neg_neg]
    exact div_pos ha' (normSq_pos.2 ha0)
  set c := -1 / a - 2 with hc
  have hc' : 0 < c.im := by simpa [c] using hb'
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc'
  have hz1 : z - 1 ≠ 0 := fun h => by
    have : z = 1 := by linear_combination h
    simp [this] at hz
  have hceq : c = -2 * z / (z - 1) := by
    simp only [c, a]
    rw [show (z + 1) / 2 - 1 = (z - 1) / 2 by ring]
    field_simp; ring
  have key : (-1 / z + 1) / 2 = -1 / c := by
    rw [hceq]; field_simp; ring
  -- `√a √c = I √z`
  have hsq : Complex.sqrt a * Complex.sqrt c = I * Complex.sqrt z := by
    apply eq_of_sq_eq_of_im_pos
    · rw [mul_pow, mul_pow, sqrt_sq', sqrt_sq', sqrt_sq', I_sq, hc]
      field_simp
      simp only [a]; ring
    · rw [mul_im]
      have := re_sqrt_pos ha'.ne'
      have := re_sqrt_pos hc'.ne'
      have := im_sqrt_pos ha'
      have := im_sqrt_pos hc'
      positivity
    · simpa using re_sqrt_pos hz.ne'
  have e1 : ModularForm.eta ((z + 1) / 2) = cexp (π * I / 12) * ModularForm.eta a := by
    rw [← eta_add_one]; congr 1; simp [a]
  rw [weberF, weberF, key, eta_neg_inv hc', eta_neg_inv hz, hc, eta_sub_two, eta_neg_inv ha', e1,
    exp_neg', exp_neg', exp_12, exp_6, sqrt_I_eq]
  have := eps_ne_zero
  have h0 := eta_ne_zero' hz
  have h0a := eta_ne_zero' ha'
  have hsz : Complex.sqrt z ≠ 0 := by
    intro h; have := sqrt_sq' z; rw [h] at this; simp at this; exact hz0 this.symm
  rw [← hc]
  field_simp
  rw [mul_comm, hsq]
  exact congrArg (· * _) I_eq_eps_pow

/-- **Inversion of $\mathfrak f_1$.** $\mathfrak f_1(-1/z) = \mathfrak f_2(z)$. -/
theorem weberF1_neg_inv {z : ℂ} (hz : 0 < z.im) : weberF1 (-1 / z) = weberF2 z := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have h2z : 0 < (2 * z).im := by simp; linarith
  have hs : Complex.sqrt (2 * z) = ((√2 : ℝ) : ℂ) * Complex.sqrt z := by
    apply eq_of_sq_eq_of_re_pos
    · rw [mul_pow, sqrt_sq', sqrt_sq', ← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
    · exact re_sqrt_pos h2z.ne'
    · rw [re_ofReal_mul]; exact mul_pos (by positivity) (re_sqrt_pos hz.ne')
  have hsz : Complex.sqrt z ≠ 0 := by
    intro h; have := sqrt_sq' z; rw [h] at this; simp at this; exact hz0 this.symm
  rw [weberF1, weberF2, show -1 / z / 2 = -1 / (2 * z) by field_simp, eta_neg_inv h2z,
    eta_neg_inv hz, hs]
  have := eta_ne_zero' hz
  have : Complex.sqrt I ≠ 0 := by rw [sqrt_I_eq]; exact pow_ne_zero _ eps_ne_zero
  field_simp

private lemma differentiableAt_eta_comp {z : ℂ} {g : ℂ → ℂ} (hg : DifferentiableAt ℂ g z)
    (h : 0 < (g z).im) : DifferentiableAt ℂ (fun w => ModularForm.eta (g w)) z :=
  (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet h).comp z hg

/-- **Holomorphy of $\mathfrak f$.** Weber's function $\mathfrak f$ is holomorphic on the upper
half-plane. -/
theorem differentiableOn_weberF : DifferentiableOn ℂ weberF upperSet := by
  intro z hz
  have hz' : 0 < z.im := hz
  have h2 : 0 < ((z + 1) / 2).im := by simp; linarith
  have e1 := differentiableAt_eta_comp (g := fun w : ℂ => (w + 1) / 2) (by fun_prop) h2
  have e0 := differentiableAt_eta_comp (g := fun w : ℂ => w) differentiableAt_id hz'
  exact ((e1.const_mul _).div e0 (eta_ne_zero' hz')).differentiableWithinAt

/-! ### Product formulas -/

private lemma multipliableLocallyUniformlyOn_one_add_pow (e : ℕ → ℕ) (he : ∀ n, n + 1 ≤ e n) :
    MultipliableLocallyUniformlyOn (fun n (q : ℂ) => 1 + q ^ e n) (Metric.ball (0 : ℂ) 1) := by
  use fun q => ∏' n, (1 + q ^ e n)
  apply hasProdLocallyUniformlyOn_of_forall_compact Metric.isOpen_ball
  intro K hK hcK
  rcases K.eq_empty_or_nonempty with hN | hN
  · simpa [hasProdUniformlyOn_iff_tendstoUniformlyOn, hN] using tendstoUniformlyOn_empty
  · obtain ⟨q₀, hq₀, _, HB⟩ := hcK.exists_sSup_image_eq_and_ge hN
      (show ContinuousOn (fun q : ℂ ↦ ‖q‖) K by fun_prop)
    have hq₀1 : ‖q₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hK hq₀
    refine ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _)
      hq₀1)).hasProdUniformlyOn_nat_one_add hcK (.of_forall fun n x hx ↦ ?_) (fun _ ↦ by fun_prop)
    have hx : ‖x‖ ≤ ‖q₀‖ := HB x hx
    rw [norm_pow]
    calc ‖x‖ ^ e n ≤ ‖x‖ ^ (n + 1) :=
          pow_le_pow_of_le_one (norm_nonneg _) (hx.trans hq₀1.le) (he n)
      _ ≤ ‖q₀‖ ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) hx _

private lemma differentiableOn_tprod_one_add_pow (e : ℕ → ℕ) (he : ∀ n, n + 1 ≤ e n) :
    DifferentiableOn ℂ (fun q : ℂ => ∏' n, (1 + q ^ e n)) (Metric.ball (0 : ℂ) 1) :=
  (multipliableLocallyUniformlyOn_one_add_pow e he).hasProdLocallyUniformlyOn.differentiableOn
    (.of_forall fun _ ↦ by simpa [Finset.prod_fn] using
      DifferentiableOn.finsetProd (fun _ _ ↦ by fun_prop)) Metric.isOpen_ball

private lemma multipliable_one_add_pow (e : ℕ → ℕ) (he : ∀ n, n + 1 ≤ e n) {q : ℂ}
    (hq : ‖q‖ < 1) : Multipliable fun n => 1 + q ^ e n :=
  (multipliableLocallyUniformlyOn_one_add_pow e he).multipliable (by simpa using hq)

/-- The odd product `∏ (1 + s^{2k+1})`. -/
private def oddProd (s : ℂ) : ℂ := ∏' k : ℕ, (1 + s ^ (2 * k + 1))

/-- The product `∏ (1 + q^{n+1})`. -/
private def succProd (q : ℂ) : ℂ := ∏' n : ℕ, (1 + q ^ (n + 1))

private lemma differentiableOn_oddProd : DifferentiableOn ℂ oddProd (Metric.ball 0 1) :=
  differentiableOn_tprod_one_add_pow (fun k => 2 * k + 1) (fun n => by lia)

private lemma differentiableOn_succProd : DifferentiableOn ℂ succProd (Metric.ball 0 1) :=
  differentiableOn_tprod_one_add_pow (fun k => k + 1) (fun _ => le_rfl)

private lemma oddProd_zero : oddProd 0 = 1 := by simp [oddProd]

private lemma succProd_zero : succProd 0 = 1 := by simp [succProd]

private lemma norm_cexp_pi_I_mul_lt_one {z : ℂ} (hz : 0 < z.im) : ‖cexp (π * I * z)‖ < 1 := by
  rw [norm_exp]
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, zero_mul,
    mul_im, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

private lemma two_pi_eq_sq (z : ℂ) : cexp (2 * π * I * z) = cexp (π * I * z) ^ 2 := by
  rw [← exp_nat_mul]; congr 1; push_cast; ring

private lemma eta_eq_prod (z : ℂ) :
    ModularForm.eta z = cexp (2 * π * I * z / 24) *
      ∏' n : ℕ, (1 - (cexp (π * I * z) ^ 2) ^ (n + 1)) := by
  simp only [ModularForm.eta, ModularForm.eta_q_eq_pow, Function.Periodic.qParam, ofReal_ofNat,
    two_pi_eq_sq]

private lemma weberF_eq_prod {z : ℂ} (hz : 0 < z.im) :
    weberF z = cexp (-(π * I * z / 24)) * oddProd (cexp (π * I * z)) := by
  set s := cexp (π * I * z) with hs
  have hs1 : ‖s‖ < 1 := norm_cexp_pi_I_mul_lt_one hz
  have hs2 : ‖s ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg s]
  have hshift : cexp (2 * π * I * ((z + 1) / 2)) = -s := by
    rw [show 2 * π * I * ((z + 1) / 2) = π * I * z + π * I by ring, exp_add, exp_pi_mul_I]; ring
  have hsplit : ∏' n : ℕ, (1 - (-s) ^ (n + 1)) =
      oddProd s * ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1)) := by
    rw [← tprod_even_mul_odd (f := fun n : ℕ => 1 - (-s) ^ (n + 1))]
    · congr 1
      · refine tprod_congr fun k => ?_
        rw [Odd.neg_pow ⟨k, rfl⟩]; ring
      · refine tprod_congr fun k => ?_
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, neg_sq]
    · refine (multipliable_one_add_pow (fun k => 2 * k + 1) (fun n => by lia) hs1).congr
        fun k => ?_
      rw [Odd.neg_pow ⟨k, rfl⟩]; ring
    · refine (ModularForm.multipliable_one_sub_pow hs2).congr fun k => ?_
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, neg_sq]
  have hT : ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1)) ≠ 0 := by
    have := ModularForm.eta_tprod_ne_zero (show z ∈ {z : ℂ | 0 < z.im} from hz)
    simpa [ModularForm.eta_q_eq_pow, two_pi_eq_sq] using this
  rw [weberF, ModularForm.eta, eta_eq_prod]
  simp only [ModularForm.eta_q_eq_pow, Function.Periodic.qParam, ofReal_ofNat, hshift, hsplit]
  rw [← hs]
  field_simp
  have e : cexp (-(π * I / 24)) * cexp (π * I * (z + 1) / 24) =
      cexp (π * I * 2 * z / 24) * cexp (-(π * I * z / 24)) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  linear_combination (oddProd s) * e

/-- **Product formula for $\mathfrak f^2$.**
$\mathfrak f(z)^2 = e^{-2\pi i z/24} \prod_{n \ge 1} (1 + e^{\pi i (2n-1) z})^2$. -/
theorem weberF_sq_eq_tprod {z : ℂ} (hz : 0 < z.im) :
    weberF z ^ 2 =
      cexp (-(2 * π * I * z / 24)) * ∏' n : ℕ, (1 + cexp (π * I * z) ^ (2 * n + 1)) ^ 2 := by
  rw [weberF_eq_prod hz, mul_pow, oddProd, ← Multipliable.tprod_pow, ← exp_nat_mul]
  · congr 2; push_cast; ring
  · exact multipliable_one_add_pow (fun k => 2 * k + 1) (fun n => by lia)
      (norm_cexp_pi_I_mul_lt_one hz)

private lemma norm_cexp_two_pi_I_mul_lt_one {z : ℂ} (hz : 0 < z.im) :
    ‖cexp (2 * π * I * z)‖ < 1 := by
  rw [two_pi_eq_sq, norm_pow]
  have := norm_cexp_pi_I_mul_lt_one hz
  nlinarith [norm_nonneg (cexp (π * I * z))]

private lemma weberF2_eq_prod {z : ℂ} (hz : 0 < z.im) :
    weberF2 z = ((√2 : ℝ) : ℂ) * cexp (2 * π * I * z / 24) * succProd (cexp (2 * π * I * z)) := by
  set q := cexp (2 * π * I * z) with hq
  have hq1 : ‖q‖ < 1 := norm_cexp_two_pi_I_mul_lt_one hz
  have h2 : cexp (2 * π * I * (2 * z)) = q ^ 2 := by
    rw [hq, ← exp_nat_mul]; congr 1; push_cast; ring
  have hsplit : ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1)) =
      (∏' n : ℕ, (1 - q ^ (n + 1))) * succProd q := by
    rw [succProd, ← Multipliable.tprod_mul (ModularForm.multipliable_one_sub_pow hq1)
      (multipliable_one_add_pow (fun k => k + 1) (fun _ => le_rfl) hq1)]
    refine tprod_congr fun n => ?_
    ring
  have hT : ∏' n : ℕ, (1 - q ^ (n + 1)) ≠ 0 := by
    have := ModularForm.eta_tprod_ne_zero (show z ∈ {z : ℂ | 0 < z.im} from hz)
    simpa [ModularForm.eta_q_eq_pow] using this
  rw [weberF2, ModularForm.eta, ModularForm.eta]
  simp only [ModularForm.eta_q_eq_pow, Function.Periodic.qParam, ofReal_ofNat, h2, hsplit]
  rw [← hq]
  field_simp
  have e : cexp (2 ^ 2 * π * I * z / 24) = cexp (2 * π * I * z / 24) ^ 2 := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [e]; ring

/-- **Product formula for $\mathfrak f_2^2$.**
$\mathfrak f_2(z)^2 = 2 e^{2\pi i z/12} \prod_{n \ge 1} (1 + e^{2\pi i n z})^2$. -/
theorem weberF2_sq_eq_tprod {z : ℂ} (hz : 0 < z.im) :
    weberF2 z ^ 2 =
      2 * cexp (2 * π * I * z / 12) * ∏' n : ℕ, (1 + cexp (2 * π * I * z) ^ (n + 1)) ^ 2 := by
  rw [weberF2_eq_prod hz, mul_pow, mul_pow, ← ofReal_pow, Real.sq_sqrt (by norm_num), succProd,
    ← Multipliable.tprod_pow, ← exp_nat_mul]
  · push_cast; congr 3; ring
  · exact multipliable_one_add_pow (fun k => k + 1) (fun _ => le_rfl)
      (norm_cexp_two_pi_I_mul_lt_one hz)

private lemma eventually_im_pos : ∀ᶠ z : ℂ in comap Complex.im atTop, 0 < z.im :=
  tendsto_comap.eventually (eventually_gt_atTop 0)

private lemma tendsto_cexp_mul_I {c : ℝ} (hc : 0 < c) :
    Tendsto (fun z : ℂ => cexp (c * I * z)) (comap Complex.im atTop) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have : (fun z : ℂ => ‖cexp (c * I * z)‖) = fun z => Real.exp (-(c * z.im)) := by
    ext z; rw [norm_exp]; simp
  rw [this]
  exact Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
    (tendsto_const_mul_atTop_of_pos hc).2 tendsto_comap

private lemma continuousAt_oddProd : ContinuousAt oddProd 0 :=
  (differentiableOn_oddProd.differentiableAt (Metric.ball_mem_nhds 0 one_pos)).continuousAt

private lemma continuousAt_succProd : ContinuousAt succProd 0 :=
  (differentiableOn_succProd.differentiableAt (Metric.ball_mem_nhds 0 one_pos)).continuousAt

/-- **The cusp behaviour of $\mathfrak f$.** $\mathfrak f(z)\,e^{2\pi i z/48} \to 1$ as
$\operatorname{Im} z \to \infty$. -/
theorem tendsto_weberF_mul :
    Tendsto (fun z : ℂ => weberF z * cexp (2 * π * I * z / 48)) (comap Complex.im atTop)
      (𝓝 1) := by
  have h := continuousAt_oddProd.tendsto.comp (tendsto_cexp_mul_I Real.pi_pos)
  rw [oddProd_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_im_pos] with z hz
  have e : cexp (-(π * I * z / 24)) * cexp (2 * π * I * z / 48) = 1 := by
    rw [← exp_add, show -(π * I * z / 24) + 2 * π * I * z / 48 = 0 by ring, exp_zero]
  rw [Function.comp_apply, weberF_eq_prod hz]
  linear_combination (-oddProd (cexp (π * I * z))) * e

/-! ### Derivative of the odd product at `0` -/

private lemma logDeriv_one_add_pow_zero (k : ℕ) :
    logDeriv (fun s : ℂ => 1 + s ^ (2 * k + 1)) 0 = if k = 0 then 1 else 0 := by
  rw [logDeriv_apply]
  simp only [deriv_const_add', deriv_pow_field, ne_eq, add_eq_zero, mul_eq_zero, one_ne_zero,
    and_false, not_false_eq_true, zero_pow, add_zero, div_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp [hk.ne', zero_pow (show 2 * k ≠ 0 by lia)]

private lemma hasDerivAt_oddProd_zero : HasDerivAt oddProd 1 0 := by
  have hmem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hsum : HasSum (fun k : ℕ => logDeriv (fun s : ℂ => 1 + s ^ (2 * k + 1)) 0) 1 := by
    simp_rw [logDeriv_one_add_pow_zero]
    exact hasSum_ite_eq 0 1
  have h := logDeriv_tprod_eq_tsum Metric.isOpen_ball hmem
    (f := fun k (s : ℂ) => 1 + s ^ (2 * k + 1)) (fun k => by simp)
    (fun k => by fun_prop) hsum.summable
    (multipliableLocallyUniformlyOn_one_add_pow (fun k => 2 * k + 1) (fun n => by lia))
    (by simp)
  rw [hsum.tsum_eq] at h
  have hd : DifferentiableAt ℂ oddProd 0 :=
    differentiableOn_oddProd.differentiableAt (Metric.ball_mem_nhds 0 one_pos)
  change logDeriv oddProd 0 = 1 at h
  rw [logDeriv_apply, oddProd_zero, div_one] at h
  exact h ▸ hd.hasDerivAt

/-! ### Level-one invariants -/

private lemma tendsto_coe_atImInfty :
    Tendsto (fun τ : UpperHalfPlane => (τ : ℂ)) UpperHalfPlane.atImInfty
      (comap Complex.im atTop) :=
  tendsto_comap_iff.2 tendsto_comap

/-- A function that is holomorphic on the upper half-plane, invariant under `z ↦ z + 1` and
`z ↦ -1/z`, and such that `g Δ → 0` at the cusp, is constant. -/
private lemma exists_const_of_invariant {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g upperSet)
    (hT : ∀ z : ℂ, 0 < z.im → g (z + 1) = g z) (hS : ∀ z : ℂ, 0 < z.im → g (-1 / z) = g z)
    (hlim : Tendsto (fun z => g z * Deltac z) (comap Complex.im atTop) (𝓝 0)) :
    ∃ c : ℂ, ∀ z : ℂ, 0 < z.im → g z = c := by
  have hfS : (fun τ : UpperHalfPlane => g τ * ModularForm.discriminant τ) ∣[(12 : ℤ)]
      ModularGroup.S = fun τ : UpperHalfPlane => g τ * ModularForm.discriminant τ := by
    ext τ
    have hΔ := congrFun ModularForm.discriminant_S_invariant τ
    rw [ModularForm.SL_slash_apply] at hΔ ⊢
    have hg' : g ↑(ModularGroup.S • τ) = g τ := by
      rw [UpperHalfPlane.modular_S_smul]
      simpa [neg_div, inv_neg] using hS τ τ.im_pos
    rw [mul_assoc, hΔ, hg']
  have hfT : (fun τ : UpperHalfPlane => g τ * ModularForm.discriminant τ) ∣[(12 : ℤ)]
      ModularGroup.T = fun τ : UpperHalfPlane => g τ * ModularForm.discriminant τ := by
    ext τ
    have hΔ := congrFun ModularForm.discriminant_T_invariant τ
    rw [ModularForm.SL_slash_apply] at hΔ ⊢
    have hg' : g ↑(ModularGroup.T • τ) = g τ := by
      rw [UpperHalfPlane.modular_T_smul]
      simpa [add_comm] using hT τ τ.im_pos
    rw [mul_assoc, hΔ, hg']
  set f : UpperHalfPlane → ℂ := fun τ => g τ * ModularForm.discriminant τ with hf
  have hΔholo : DifferentiableOn ℂ Deltac upperSet :=
    UpperHalfPlane.mdifferentiable_iff.1 (CuspForm.discriminant.holo')
  have hzero : UpperHalfPlane.IsZeroAtImInfty f := by
    have := hlim.comp tendsto_coe_atImInfty
    refine this.congr fun τ => ?_
    simp [hf, Deltac, UpperHalfPlane.ofComplex_apply]
  let F : CuspForm 𝒮ℒ 12 :=
    { toFun := f
      slash_action_eq' := fun A hA => by
        obtain ⟨A, rfl⟩ := hA
        exact SlashInvariantForm.slash_action_generators_SL2Z hfS hfT A
      holo' := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        refine (hg.mul hΔholo).congr fun z hz => ?_
        simp [hf, Deltac, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
      zero_at_cusps' := fun hc => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
        intro γ _
        rw [SlashInvariantForm.slash_action_generators_SL2Z hfS hfT]
        exact hzero }
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve F
  refine ⟨c, fun z hz => ?_⟩
  have := congrArg (fun G : CuspForm 𝒮ℒ 12 => G ⟨z, hz⟩) hc
  simp only [smul_apply, CuspForm.coe_discriminant, smul_eq_mul] at this
  have hne := ModularForm.discriminant_ne_zero ⟨z, hz⟩
  have h2 : F ⟨z, hz⟩ = g z * ModularForm.discriminant ⟨z, hz⟩ := rfl
  rw [h2] at this
  exact (mul_right_cancel₀ hne this).symm

/-! ### Weber's identity -/

private lemma differentiableOn_weberF1 : DifferentiableOn ℂ weberF1 upperSet := by
  intro z hz
  have hz' : 0 < z.im := hz
  have h2 : 0 < (z / 2).im := by simp; linarith
  have e1 := differentiableAt_eta_comp (g := fun w : ℂ => w / 2) (by fun_prop) h2
  have e0 := differentiableAt_eta_comp (g := fun w : ℂ => w) differentiableAt_id hz'
  exact (e1.div e0 (eta_ne_zero' hz')).differentiableWithinAt

private lemma differentiableOn_weberF2 : DifferentiableOn ℂ weberF2 upperSet := by
  intro z hz
  have hz' : 0 < z.im := hz
  have h2 : 0 < (2 * z).im := by simp; linarith
  have e1 := differentiableAt_eta_comp (g := fun w : ℂ => 2 * w) (by fun_prop) h2
  have e0 := differentiableAt_eta_comp (g := fun w : ℂ => w) differentiableAt_id hz'
  exact ((e1.const_mul _).div e0 (eta_ne_zero' hz')).differentiableWithinAt

private lemma weberF2_add_one {z : ℂ} (hz : 0 < z.im) :
    weberF2 (z + 1) = cexp (π * I / 12) * weberF2 z := by
  have h0 := eta_ne_zero' hz
  rw [weberF2, weberF2, show 2 * (z + 1) = 2 * z + 2 by ring, eta_add_two, eta_add_one, exp_12,
    exp_6]
  have := eps_ne_zero
  field_simp

private lemma eps_pow_24 : cexp (π * I / 24) ^ 24 = -1 := by
  rw [show 24 = 12 * 2 by rfl, pow_mul, ← I_eq_eps_pow, I_sq]

private lemma exp_neg_pow_24 : cexp (-(π * I / 24)) ^ 24 = -1 := by
  rw [exp_neg', inv_pow, show 24 = 12 * 2 by rfl, pow_mul, ← I_eq_eps_pow, I_sq]; norm_num

-- The three level-two functions `𝔣²⁴`, `-𝔣₁²⁴`, `-𝔣₂²⁴`, permuted by `T` and `S`.
private def wA (z : ℂ) : ℂ := weberF z ^ 24
private def wB (z : ℂ) : ℂ := -weberF1 z ^ 24
private def wC (z : ℂ) : ℂ := -weberF2 z ^ 24

private lemma wA_add_one {z : ℂ} (hz : 0 < z.im) : wA (z + 1) = wB z := by
  rw [wA, wB, weberF_add_one hz, mul_pow, exp_neg_pow_24]; ring

private lemma wB_add_one {z : ℂ} (hz : 0 < z.im) : wB (z + 1) = wA z := by
  rw [wA, wB, weberF1_add_one hz, mul_pow, exp_neg_pow_24]; ring

private lemma wC_add_one {z : ℂ} (hz : 0 < z.im) : wC (z + 1) = wC z := by
  rw [wC, wC, weberF2_add_one hz, mul_pow, exp_12, ← pow_mul, show 2 * 24 = 24 * 2 by rfl,
    pow_mul, eps_pow_24]; norm_num

private lemma neg_inv_neg_inv {z : ℂ} (hz : 0 < z.im) : -1 / (-1 / z) = z := by
  have : z ≠ 0 := fun h => by simp [h] at hz
  field_simp

private lemma im_neg_inv_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  have : z ≠ 0 := fun h => by simp [h] at hz
  rw [neg_div, neg_im, div_im]
  simp only [one_im, zero_mul, zero_div, one_re, one_mul, zero_sub, neg_neg]
  exact div_pos hz (normSq_pos.2 this)

private lemma wA_neg_inv {z : ℂ} (hz : 0 < z.im) : wA (-1 / z) = wA z := by
  rw [wA, wA, weberF_neg_inv hz]

private lemma wB_neg_inv {z : ℂ} (hz : 0 < z.im) : wB (-1 / z) = wC z := by
  rw [wB, wC, weberF1_neg_inv hz]

private lemma wC_neg_inv {z : ℂ} (hz : 0 < z.im) : wC (-1 / z) = wB z := by
  have := weberF1_neg_inv (im_neg_inv_pos hz)
  rw [neg_inv_neg_inv hz] at this
  rw [wB, wC, this]

private lemma differentiableOn_wA : DifferentiableOn ℂ wA upperSet :=
  differentiableOn_weberF.pow 24

private lemma differentiableOn_wB : DifferentiableOn ℂ wB upperSet :=
  (differentiableOn_weberF1.pow 24).neg

private lemma differentiableOn_wC : DifferentiableOn ℂ wC upperSet :=
  (differentiableOn_weberF2.pow 24).neg

/-! #### The functions near the cusp, in the variable `s = e^{πiz}` -/

-- `dProd q = ∏ (1 - q^{n+1})^{24}`, so that `Δ = q dProd(q)`.
private def dProd (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1)) ^ 24

private lemma continuousAt_dProd : ContinuousAt dProd 0 :=
  (ModularForm.differentiableOn_tprod_one_sub_pow_pow 24 |>.differentiableAt
    (Metric.ball_mem_nhds 0 one_pos)).continuousAt

private lemma dProd_zero : dProd 0 = 1 := by simp [dProd]

private lemma wA_eq {z : ℂ} (hz : 0 < z.im) :
    wA z = oddProd (cexp (π * I * z)) ^ 24 / cexp (π * I * z) := by
  have e : cexp (-(π * I * z / 24)) ^ 24 = (cexp (π * I * z))⁻¹ := by
    rw [← exp_nat_mul, ← exp_neg]; congr 1; push_cast; ring
  rw [wA, weberF_eq_prod hz, mul_pow, e, div_eq_mul_inv, mul_comm]

private lemma wB_eq {z : ℂ} (hz : 0 < z.im) :
    wB z = oddProd (-cexp (π * I * z)) ^ 24 / -cexp (π * I * z) := by
  have h1 : 0 < (z + 1).im := by simpa using hz
  rw [← wA_add_one hz, wA_eq h1]
  have : cexp (π * I * (z + 1)) = -cexp (π * I * z) := by
    rw [mul_add, mul_one, exp_add, exp_pi_mul_I]; ring
  rw [this]

private lemma wC_eq {z : ℂ} (hz : 0 < z.im) :
    wC z = -(4096 * cexp (π * I * z) ^ 2 * succProd (cexp (π * I * z) ^ 2) ^ 24) := by
  rw [wC, weberF2_eq_prod hz, mul_pow, mul_pow, ← two_pi_eq_sq, ← exp_nat_mul,
    show (24 : ℕ) = 2 * 12 by rfl, pow_mul (((√2 : ℝ) : ℂ)), ← ofReal_pow,
    Real.sq_sqrt (by norm_num)]
  push_cast
  congr 3
  · norm_num
  · congr 1; ring

private lemma Deltac_eq {z : ℂ} (hz : 0 < z.im) :
    Deltac z = cexp (π * I * z) ^ 2 * dProd (cexp (π * I * z) ^ 2) := by
  have h := ModularForm.discriminant_eq_q_prod ⟨z, hz⟩
  simp only [Deltac, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  rw [h]
  simp [Function.Periodic.qParam, ModularForm.eta_q_eq_pow, dProd, ← two_pi_eq_sq]

-- `s = e^{πiz}` tends to `0` through nonzero values.
private lemma tendsto_s :
    Tendsto (fun z : ℂ => cexp (π * I * z)) (comap Complex.im atTop) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_cexp_mul_I Real.pi_pos, .of_forall fun _ => exp_ne_zero _⟩

private lemma tendsto_wA_add_wB :
    Tendsto (fun z => wA z + wB z) (comap Complex.im atTop) (𝓝 48) := by
  set k : ℂ → ℂ := fun s => oddProd s ^ 24 - oddProd (-s) ^ 24 with hk
  have hd : HasDerivAt (fun s => oddProd s ^ 24) 24 0 := by
    simpa [oddProd_zero] using hasDerivAt_oddProd_zero.fun_pow 24
  have hd' : HasDerivAt (fun s => oddProd (-s) ^ 24) (-24) 0 := by
    have h1 : HasDerivAt (fun s => oddProd s ^ 24) 24 (-0) := by simpa using hd
    have := h1.comp (0 : ℂ) (hasDerivAt_neg 0)
    simpa [Function.comp_def] using this
  have hk' : HasDerivAt k 48 0 := by
    have := hd.sub hd'
    norm_num at this
    exact this
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hk').comp tendsto_s
  refine hslope.congr' ?_
  filter_upwards [eventually_im_pos] with z hz
  rw [Function.comp_apply, slope_def_field, wA_eq hz, wB_eq hz]
  have := exp_ne_zero (π * I * z)
  simp only [hk, neg_zero, oddProd_zero, one_pow, sub_self, sub_zero]
  field_simp
  ring

private lemma tendsto_comp_s {Φ : ℂ → ℂ} (hΦ : ContinuousAt Φ 0) :
    Tendsto (fun z => Φ (cexp (π * I * z))) (comap Complex.im atTop) (𝓝 (Φ 0)) :=
  hΦ.tendsto.comp (tendsto_cexp_mul_I Real.pi_pos)

private lemma continuousAt_sq_comp {Φ : ℂ → ℂ} (hΦ : ContinuousAt Φ 0) :
    ContinuousAt (fun s : ℂ => Φ (s ^ 2)) 0 :=
  hΦ.comp_of_eq (continuous_pow 2).continuousAt (by simp)

private lemma continuousAt_neg_comp {Φ : ℂ → ℂ} (hΦ : ContinuousAt Φ 0) :
    ContinuousAt (fun s : ℂ => Φ (-s)) 0 :=
  hΦ.comp_of_eq continuous_neg.continuousAt (by simp)

private lemma tendsto_wC : Tendsto wC (comap Complex.im atTop) (𝓝 0) := by
  have hc : ContinuousAt (fun s : ℂ => -(4096 * s ^ 2 * succProd (s ^ 2) ^ 24)) 0 :=
    ((continuousAt_const.mul (continuous_pow 2).continuousAt).mul
      ((continuousAt_sq_comp continuousAt_succProd).pow 24)).neg
  have := tendsto_comp_s hc
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    neg_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_im_pos] with z hz
  rw [wC_eq hz]

private lemma tendsto_Deltac : Tendsto Deltac (comap Complex.im atTop) (𝓝 0) := by
  have hc : ContinuousAt (fun s : ℂ => s ^ 2 * dProd (s ^ 2)) 0 :=
    (continuous_pow 2).continuousAt.mul (continuousAt_sq_comp continuousAt_dProd)
  have := tendsto_comp_s hc
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at this
  refine this.congr' ?_
  filter_upwards [eventually_im_pos] with z hz
  rw [Deltac_eq hz]

private lemma tendsto_wA_mul_wB_mul_Deltac :
    Tendsto (fun z => wA z * wB z * Deltac z) (comap Complex.im atTop) (𝓝 (-1)) := by
  have hc : ContinuousAt
      (fun s : ℂ => -(oddProd s ^ 24 * oddProd (-s) ^ 24 * dProd (s ^ 2))) 0 :=
    (((continuousAt_oddProd.pow 24).mul ((continuousAt_neg_comp continuousAt_oddProd).pow 24)).mul
      (continuousAt_sq_comp continuousAt_dProd)).neg
  have := tendsto_comp_s hc
  simp only [neg_zero, oddProd_zero, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, dProd_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_im_pos] with z hz
  rw [wA_eq hz, wB_eq hz, Deltac_eq hz]
  have := exp_ne_zero (π * I * z)
  field_simp

private lemma tendsto_wA_mul_wB_mul_wC :
    Tendsto (fun z => wA z * wB z * wC z) (comap Complex.im atTop) (𝓝 4096) := by
  have hc : ContinuousAt
      (fun s : ℂ => oddProd s ^ 24 * oddProd (-s) ^ 24 * succProd (s ^ 2) ^ 24) 0 :=
    ((continuousAt_oddProd.pow 24).mul ((continuousAt_neg_comp continuousAt_oddProd).pow 24)).mul
      ((continuousAt_sq_comp continuousAt_succProd).pow 24)
  have := (tendsto_comp_s hc).const_mul 4096
  simp only [neg_zero, oddProd_zero, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, succProd_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_im_pos] with z hz
  rw [wA_eq hz, wB_eq hz, wC_eq hz]
  have := exp_ne_zero (π * I * z)
  field_simp

private instance : (comap Complex.im atTop).NeBot :=
  atTop_neBot.comap_of_surj (fun y => ⟨y * I, by simp⟩)

/-! #### The three symmetric functions are level-one invariants -/

private lemma kleinJ_add_one {z : ℂ} (hz : 0 < z.im) : kleinJ (z + 1) = kleinJ z := by
  have := kleinJ_moebius 1 1 0 1 (by norm_num) hz
  simpa using this

private lemma kleinJ_neg_inv {z : ℂ} (hz : 0 < z.im) : kleinJ (-1 / z) = kleinJ z := by
  have := kleinJ_moebius 0 (-1) 1 0 (by norm_num) hz
  simpa using this

private lemma e1_eq {z : ℂ} (hz : 0 < z.im) : wA z + wB z + wC z = 48 := by
  obtain ⟨c, hc⟩ := exists_const_of_invariant (g := fun z => wA z + wB z + wC z)
    ((differentiableOn_wA.add differentiableOn_wB).add differentiableOn_wC)
    (fun z hz => by rw [wA_add_one hz, wB_add_one hz, wC_add_one hz]; ring)
    (fun z hz => by rw [wA_neg_inv hz, wB_neg_inv hz, wC_neg_inv hz]; ring)
    (by simpa using (tendsto_wA_add_wB.add tendsto_wC).mul tendsto_Deltac)
  have h1 : Tendsto (fun z => wA z + wB z + wC z) (comap Complex.im atTop) (𝓝 c) :=
    tendsto_const_nhds.congr' (eventually_im_pos.mono fun z hz => (hc z hz).symm)
  have h2 := tendsto_nhds_unique h1 (by simpa using tendsto_wA_add_wB.add tendsto_wC)
  rw [hc z hz, h2]

private lemma e3_eq {z : ℂ} (hz : 0 < z.im) : wA z * wB z * wC z = 4096 := by
  obtain ⟨c, hc⟩ := exists_const_of_invariant (g := fun z => wA z * wB z * wC z)
    ((differentiableOn_wA.mul differentiableOn_wB).mul differentiableOn_wC)
    (fun z hz => by rw [wA_add_one hz, wB_add_one hz, wC_add_one hz]; ring)
    (fun z hz => by rw [wA_neg_inv hz, wB_neg_inv hz, wC_neg_inv hz]; ring)
    (by simpa using tendsto_wA_mul_wB_mul_wC.mul tendsto_Deltac)
  have h1 : Tendsto (fun z => wA z * wB z * wC z) (comap Complex.im atTop) (𝓝 c) :=
    tendsto_const_nhds.congr' (eventually_im_pos.mono fun z hz => (hc z hz).symm)
  rw [hc z hz, tendsto_nhds_unique h1 tendsto_wA_mul_wB_mul_wC]

private lemma exists_e2_eq : ∃ c : ℂ, ∀ z : ℂ, 0 < z.im →
    -(wA z * wB z + wA z * wC z + wB z * wC z) - kleinJ z = c := by
  refine exists_const_of_invariant
    ((((differentiableOn_wA.mul differentiableOn_wB).add
      (differentiableOn_wA.mul differentiableOn_wC)).add
      (differentiableOn_wB.mul differentiableOn_wC)).neg.sub differentiableOn_kleinJ)
    (fun z hz => by
      rw [wA_add_one hz, wB_add_one hz, wC_add_one hz, kleinJ_add_one hz]; ring)
    (fun z hz => by
      rw [wA_neg_inv hz, wB_neg_inv hz, wC_neg_inv hz, kleinJ_neg_inv hz]; ring) ?_
  have hlim := (tendsto_wA_mul_wB_mul_Deltac.add
    ((tendsto_wC.mul tendsto_wA_add_wB).mul tendsto_Deltac)).neg.sub (tendsto_E4c.pow 3)
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_im_pos] with z hz
  have hΔ := Deltac_ne_zero hz
  simp only [kleinJ]
  field_simp
  ring

/-! #### The value at `i` -/

private lemma oddProd_ofReal {r : ℝ} (hr : |r| < 1) :
    oddProd (r : ℂ) = ((∏' k : ℕ, (1 + r ^ (2 * k + 1)) : ℝ) : ℂ) := by
  have hs : Summable fun k : ℕ => ‖r ^ (2 * k + 1)‖ := by
    have hg := summable_geometric_of_lt_one (norm_nonneg r) (by simpa using hr)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hg
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) (by simpa using hr.le) (by lia)
  have hm : Multipliable fun k : ℕ => 1 + r ^ (2 * k + 1) := multipliable_one_add_of_summable hs
  have := hm.hasProd.map Complex.ofRealHom Complex.continuous_ofReal
  have h2 := this.tprod_eq
  simp only [Function.comp_def, ofRealHom_eq_coe] at h2
  push_cast at h2
  rw [oddProd, h2]

private lemma kleinJ_I : kleinJ I = 1728 := by
  have hI : 0 < I.im := by simp
  have h6 : E6c I = 0 := by
    have := E6c_moebius 0 (-1) 1 0 (by norm_num) hI
    have e : ((0 : ℤ) * I + (-1 : ℤ)) / ((1 : ℤ) * I + (0 : ℤ)) = I := by
      push_cast; rw [div_eq_iff (by simp)]; simp
    rw [e] at this
    push_cast at this
    rw [show (1 * I + 0) ^ 6 = -1 by
      rw [one_mul, add_zero, show 6 = 2 * 3 by rfl, pow_mul, I_sq]; norm_num] at this
    linear_combination this / 2
  have hsq := E6c_sq hI
  rw [h6] at hsq
  have hΔ := Deltac_ne_zero hI
  rw [kleinJ, div_eq_iff hΔ]
  linear_combination -hsq

private lemma weberF1_I_pow_ne : weberF1 I ^ 24 ≠ -16 := by
  have hI : 0 < I.im := by simp
  set r : ℝ := Real.exp (-π) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
  have hs : cexp (π * I * I) = (r : ℂ) := by
    rw [hr, ofReal_exp, mul_assoc, I_mul_I]; push_cast; ring_nf
  have h := wB_eq hI
  rw [hs, wB, ← ofReal_neg, oddProd_ofReal (by rw [abs_neg, abs_of_pos hr0]; exact hr1)] at h
  set t : ℝ := ∏' k : ℕ, (1 + (-r) ^ (2 * k + 1))
  have hX : weberF1 I ^ 24 = ((t ^ 24 / r : ℝ) : ℂ) := by
    rw [ofReal_neg, div_neg, neg_inj] at h
    push_cast
    exact h
  rw [hX]
  intro h16
  have : t ^ 24 / r = -16 := by exact_mod_cast h16
  have : 0 ≤ t ^ 24 / r := div_nonneg (by positivity) hr0.le
  linarith

/-- **Weber's identity.** On the upper half-plane,
$(\mathfrak f^{24} - 16)^3 = j\,\mathfrak f^{24}$. -/
theorem weber_identity {z : ℂ} (hz : 0 < z.im) :
    (weberF z ^ 24 - 16) ^ 3 = kleinJ z * weberF z ^ 24 := by
  have hI : 0 < I.im := by simp
  obtain ⟨c, hc⟩ := exists_e2_eq
  -- The constant is `-768`, read off at `z = i`, where `𝔣₁(i) = 𝔣₂(i)`.
  have hc' : c = -768 := by
    have h12 : weberF2 I = weberF1 I := by
      rw [← weberF1_neg_inv hI, show -1 / I = I by rw [div_eq_iff I_ne_zero, I_mul_I]]
    have h1 := e1_eq hI
    have h3 := e3_eq hI
    have h2 := hc I hI
    rw [kleinJ_I] at h2
    simp only [wB, wC, h12] at h1 h2 h3
    set X := weberF1 I ^ 24
    have hX : X = 8 := by
      have hne : X + 16 ≠ 0 := fun h => weberF1_I_pow_ne (by linear_combination h)
      have : (X - 8) * (X + 16) ^ 2 = 0 := by linear_combination (-X ^ 2 / 2) * h1 + h3 / 2
      rcases mul_eq_zero.1 this with h | h
      · linear_combination h
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) hne
    have hA : wA I = 64 := by rw [hX] at h1; linear_combination h1
    rw [hX, hA] at h2
    linear_combination -h2
  have h1 := e1_eq hz
  have h2 := hc z hz
  have h3 := e3_eq hz
  rw [hc'] at h2
  change (wA z - 16) ^ 3 = kleinJ z * wA z
  linear_combination wA z ^ 2 * h1 + wA z * h2 + h3

end

end MathlibExt.Analysis.Ramanujan.Chudnovsky
