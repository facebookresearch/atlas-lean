/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Theta transformation at a rational cusp

Split the theta sum into residue classes modulo a positive denominator. The two-variable
theta functional equation transforms each progression. Completing a finite square then
cancels the extra phase in each Fourier coefficient, giving an exact transformation.
-/

namespace MetaMathlibExt.RegularOverpartitionDyadicDensity

open Complex
local notation "π" => Real.pi

variable {p : ℕ} [NeZero p]
local notation "ψ" => (ZMod.stdAddChar (N := p))

/-- The sum of the standard complex additive character at `b r²` over residues `r`
modulo a positive natural number `p`. -/
@[expose] public noncomputable def squareSum (b : ZMod p) : ℂ :=
  ∑ r : ZMod p, ψ (b * r ^ 2)

private theorem complete_square {a b : ZMod p} (h : 4 * a * b = -1) (m : ZMod p) :
    ∑ r : ZMod p, ψ (b * r ^ 2 + m * r - a * m ^ 2) = squareSum b := by
  conv_rhs => rw [squareSum, ← Equiv.sum_comp (Equiv.addRight (-2 * a * m))]
  refine Finset.sum_congr rfl fun r _ => congrArg ψ ?_
  change _ = b * (r + -2 * a * m) ^ 2
  linear_combination (r * m - a * m ^ 2) * h

private theorem sum_progressions (z : ℂ) (hz : 0 < z.im) (p : ℕ) [NeZero p] :
    jacobiTheta z = ∑ r : ZMod p, ∑' n : ℤ,
      cexp (π * I * ((n : ℂ) * p + r.val) ^ 2 * z) := by
  let e : ZMod p × ℤ ≃ ℤ := (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv p).symm.toEquiv).trans
      (Int.divModEquiv p).symm)
  let f (n : ℤ) := cexp (π * I * (n : ℂ) ^ 2 * z)
  have hf : Summable f := by
    simpa [f, jacobiTheta₂_term] using (summable_jacobiTheta₂_term_iff 0 z).mpr hz
  have hval (r : ZMod p) : ((ZMod.finEquiv p).symm.toEquiv r).val = r.val := by
    cases p with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ p => rfl
  change ∑' n, f n = _
  have hs : Summable (fun c => f (e c)) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f, hs.tsum_prod, tsum_fintype]
  simp only [Prod.map, Prod.swap, e, Equiv.trans_apply, Equiv.prodComm_apply,
    Equiv.prodCongr_apply, Equiv.refl_apply,
    Int.divModEquiv_symm_apply, hval, f, Int.cast_add, Int.cast_mul, Int.cast_natCast]

private theorem theta_split {z t : ℂ} (hz : 0 < z.im) (ht : t ≠ 0) (b : ℤ)
    (he : z = 2 * b / p + t / (p : ℂ) ^ 2) :
    jacobiTheta z = 1 / (-I * t) ^ (1 / 2 : ℂ) *
      ∑ r : ZMod p, ψ (b * r ^ 2) * jacobiTheta₂ (r.val / (p : ℂ)) (-1 / t) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [sum_progressions z hz p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  let x : ℂ := r.val / (p : ℂ)
  have inner : (∑' n : ℤ, cexp (π * I * ((n : ℂ) * p + r.val) ^ 2 * z)) =
      ψ (b * r ^ 2) * cexp (π * I * x ^ 2 * t) * jacobiTheta₂ (x * t) t := by
    rw [jacobiTheta₂, ← tsum_mul_left]
    apply tsum_congr
    intro n
    have phase := ZMod.stdAddChar_coe (N := p) (b * (n * p + r.val) ^ 2)
    push_cast at phase
    rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val] at phase
    rw [phase, jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add, he]
    congr 1
    dsimp [x]
    field_simp
    ring
  rw [inner, jacobiTheta₂_functional_equation, mul_div_cancel_right₀ _ ht,
    show -↑π * I * (x * t) ^ 2 / t = -(↑π * I * x ^ 2 * t) by field_simp,
    Complex.exp_neg]
  change _ = _ * (_ * jacobiTheta₂ x _)
  field_simp

private theorem phase_cancellation {w : ℂ} (hw : 0 < w.im) (a b : ℤ)
    (hab : 4 * (a : ZMod p) * b = -1) :
    (∑ r : ZMod p, ψ (b * r ^ 2) *
      jacobiTheta₂ (r.val / (p : ℂ)) (w - 2 * a / p)) =
        squareSum (b : ZMod p) * jacobiTheta w := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hi : 0 < (w - 2 * a / p : ℂ).im := by
    rw [show 2 * a / (p : ℂ) = ↑(2 * a / (p : ℝ)) by push_cast; rfl]
    simpa using hw
  let f (r : ZMod p) (n : ℤ) := ψ (b * r ^ 2) *
    jacobiTheta₂_term n (r.val / (p : ℂ)) (w - 2 * a / p)
  have hs (r : ZMod p) (_ : r ∈ Finset.univ) : Summable (f r) :=
    ((summable_jacobiTheta₂_term_iff _ _).mpr hi).mul_left _
  simp only [jacobiTheta₂, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs, jacobiTheta, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [← complete_square hab (n : ZMod p), Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have phase := ZMod.stdAddChar_coe (N := p) (n * r.val - a * n ^ 2)
  push_cast at phase
  rw [ZMod.natCast_zmod_val] at phase
  dsimp only [f]
  rw [add_sub_assoc, AddChar.map_add_eq_mul, phase, jacobiTheta₂_term,
    mul_assoc (ψ (b * r ^ 2)),
    ← Complex.exp_add]
  congr 2
  field_simp
  ring

/-- Ratio of the principal complex square roots of `-i z` and `-i w`. -/
@[expose] public noncomputable def thetaFactor (z w : ℂ) : ℂ :=
  (-I * z) ^ (1 / 2 : ℂ) / (-I * w) ^ (1 / 2 : ℂ)

/-- The square of the ratio of principal square roots is `z / w`, with division
by zero interpreted as zero. -/
public theorem thetaFactor_sq (z w : ℂ) : thetaFactor z w ^ 2 = z / w := by
  rw [thetaFactor, div_pow, one_div]
  have he (x : ℂ) : (x ^ (2 : ℂ)⁻¹) ^ 2 = x := by
    simp
  rw [he, he, mul_div_mul_left _ _ (neg_ne_zero.mpr I_ne_zero)]

private theorem factor_scale {a : ℝ} (ha : 0 < a) (z w : ℂ) :
    thetaFactor (a * z) (a * w) = thetaFactor z w := by
  have h (x : ℂ) : (-I * (a * x)) ^ (1 / 2 : ℂ) =
      (a : ℂ) ^ (1 / 2 : ℂ) * (-I * x) ^ (1 / 2 : ℂ) := by
    rw [mul_left_comm]
    apply Complex.mul_cpow
    rw [Complex.arg_ofReal_of_nonneg ha.le, zero_add]
    exact ⟨neg_pi_lt_arg _, arg_le_pi _⟩
  rw [thetaFactor, h, h, mul_div_mul_left _ _ (Complex.cpow_ne_zero_iff.mpr
    (.inl (Complex.ofReal_ne_zero.mpr ha.ne')))]
  rfl

private theorem theta_rational {z t τ : ℂ} (hz : 0 < z.im) (ht : t ≠ 0) (hτ : 0 < τ.im)
    (a b : ℤ) (hab : 4 * (a : ZMod p) * b = -1) (he : z = 2 * b / p + t / (p : ℂ) ^ 2)
    (hw : -1 / t = -1 / τ - 2 * a / p) :
    jacobiTheta z = thetaFactor τ t * squareSum (b : ZMod p) * jacobiTheta τ := by
  have hn : τ ≠ 0 := by rintro rfl; simp at hτ
  have hp : 0 < (-1 / τ).im := by
    rw [neg_div, one_div, neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hτ (normSq_pos.mpr hn)
  have heq : jacobiTheta τ =
      1 / (-I * τ) ^ (1 / 2 : ℂ) * jacobiTheta (-1 / τ) := by
    rw [jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂_functional_equation,
      jacobiTheta_eq_jacobiTheta₂]
    simp
  have hn' : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hn))
  rw [theta_split (p := p) hz ht b he, hw, phase_cancellation hp a b hab, heq, thetaFactor]
  field_simp

/-- Let `z,z'` be in the upper half-plane with `z' = b/p + z/(p(p+cz))`, where
`p` is positive, `p+cz ≠ 0` and the integers `b,c` satisfy `bc ≡ -1` modulo `p`.
For a positive `h` with `4h ∣ c`, the theta value at `2hz'` is the one at `2hz`
times the common square-root factor and the square sum with multiplier `hb`. -/
public theorem theta_at_cusp {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im) (b c : ℤ)
    (hbc : (b : ZMod p) * c = -1) (hn : (p : ℂ) + c * z ≠ 0)
    (he : z' = b / (p : ℂ) + z / (p * (p + c * z))) (h : ℕ) (hh : 0 < h)
    (hc : 4 * (h : ℤ) ∣ c) :
    jacobiTheta (2 * h * z') = thetaFactor z (z * p / (p + c * z)) *
      squareSum ((h : ZMod p) * (b : ZMod p)) * jacobiTheta (2 * h * z) := by
  obtain ⟨a, rfl⟩ := hc
  have hab : 4 * (a : ZMod p) * (↑((h : ℤ) * b) : ZMod p) = -1 := by
    push_cast at hbc ⊢
    rw [← hbc]
    ring
  have hpos (u : ℂ) (hu : 0 < u.im) : 0 < (2 * h * u).im := by
    simp only [mul_im, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero,
      zero_mul, add_zero]
    positivity
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  let w := z * p / (p + ((4 * (h : ℤ) * a : ℤ) : ℂ) * z)
  have hw : w ≠ 0 := div_ne_zero (mul_ne_zero hz0 hp) hn
  have hs := factor_scale (show (0 : ℝ) < 2 * h by positivity) z w
  push_cast at hs
  have hT := theta_rational (hz := hpos _ hz')
    (t := 2 * h * w) (by exact mul_ne_zero (mul_ne_zero two_ne_zero hh') hw)
    (hpos _ hz) a (h * b) hab
  rw [hT, hs]
  · dsimp only [w]
    push_cast
    rfl
  · rw [he]
    dsimp only [w]
    push_cast at hn ⊢
    field_simp
  · dsimp only [w]
    push_cast at hn ⊢
    field_simp
    ring

end MetaMathlibExt.RegularOverpartitionDyadicDensity
