/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleResidueBoundSeven
public import MathlibExt.Analysis.MellinInverseKernelTimesTransforms
public import MathlibExt.NumberTheory.LSeries.OesterleDominatingSeriesBound
public import MathlibExt.Analysis.SpecialFunctions.Gamma.IteratedDerivOne
public import MathlibExt.NumberTheory.Harmonic.EulerMascheroniDecimal
public import MathlibExt.NumberTheory.ImaginaryQuadraticDiscriminant
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumberTotient
import all MathlibExt.NumberTheory.LSeries.OesterlePropositionOneJOneMoments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Oesterlé's Proposition 1 a): the bound for `J₁`

For `d, M, U > 0`, `σ > 1/2` and `h ≥ 0`,
`J₁ = h² ∫_σ d^{s-1/2} γ(s + 1/2) U^{-s} s² (s - 1/2)^{-5} ds/(2πi)`, with `γ(s) = M^s Γ(s)²`, is at
most `c₄ (h²/√U) (|log(dM/U)| + 3)⁴` with `c₄ = M/72` (Oesterlé prints `M/96`).

## Proof

`d^{s-1/2} M^{s+1/2} U^{-s} = d^{-1/2} M^{1/2} y^{-s}` with `y = U/(dM)`, and `Γ(s + 1/2)²` is the
product of the transforms of the Γ measure (twice). By `MetaMathlibExt.mellinInv_prod_transform_mul`
with the kernel `s² (s - 1/2)^{-5}`, the integral is `d^{-1/2} M^{1/2} ∫ H(y t₁ t₂)`, where
`H(z) ≤ z^{-1/2} B(log(1/z))`, `B(L) = L²(L + 8)²/96`, by (3.4.7)
(`MetaMathlibExt.mellinInv_sq_mul_inv_sub_half_pow_five`). With `Y = log(dM/U)` and
`u_j = -log t_j`, `B(Y + u₁ + u₂)` is a polynomial in `u₁, u₂`, and `∫ t^{-1/2} (-log t)^a dμ_Γ` is
the moment `m_a = ∫_0^∞ (log u)^a e^{-u} du` (substitute `t = 1/u`), known for `a ≤ 4`
(`Complex.integral_log_pow_mul_exp_neg_two_three_four`). So the integral is at most
`(M/√U) P(Y)/96` with `P` monic of degree 4; the bounds `0.5772 < γ < 0.5773`,
`1.2020 < ζ(3) < 1.2021` and Mathlib's bounds on `π` show that its odd coefficients are
nonnegative and that `P(|Y|) ≤ (4/3)(|Y| + 3)⁴` coefficientwise.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex MeasureTheory Set OesterleDominatingSeriesBound
open scoped ComplexOrder

namespace OesterlePropositionOneJOne

-- The Γ measure twice.
private noncomputable def ν : Fin 2 → Measure ℝ := fun _ => gammaMeasure

-- `d^{-1/2} M^{1/2} (U/(dM))^{-1/2} = M/√U`.
private theorem const_eq {d M U : ℝ} (hd : 0 < d) (hM : 0 < M) (hU : 0 < U) :
    d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) * (U / (d * M)) ^ (-(1 / 2 : ℝ)) = M / √U := by
  rw [Real.rpow_neg hd.le, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_div' _ (by positivity),
    Real.sqrt_mul hd.le]
  have hsd : 0 < √d := Real.sqrt_pos.2 hd
  have hsM : 0 < √M := Real.sqrt_pos.2 hM
  have hsU : 0 < √U := Real.sqrt_pos.2 hU
  field_simp
  exact Real.sq_sqrt hM.le

end OesterlePropositionOneJOne

open OesterlePropositionOneJOne

/-- **Oesterlé's Proposition 1 a): the bound for `J₁`.** Let `d, M, U > 0`, put
`γ(s) = M^s Γ(s)²`, let `σ > 1/2` and let `h` be a natural number (for instance the class
number). Then
$$J_1 = h^2 \int_{\sigma-i\infty}^{\sigma+i\infty} d^{s - 1/2} \gamma(s + \tfrac12) U^{-s} s^2
  (s - \tfrac12)^{-5}\,\frac{ds}{2\pi i} \le c_4 \frac{h^2}{\sqrt U}
  \Bigl(\Bigl|\log\frac{dM}{U}\Bigr| + 3\Bigr)^4, \qquad c_4 = \frac{M}{72}.$$
Oesterlé prints `c₄ = M/96`. The quartic majorant used in this proof has constant coefficient
about `107.74 > 81 = 3⁴`, so it does not give `M/96` at `dM = U`; it gives `M/72`.

Here the line integral is `(2π)⁻¹ ∫_ℝ … dt` on `s = σ + it`, and `≤` is the order of
`ComplexOrder` (so `J₁` is real). `J₁` is Oesterlé's integral (3.4.4).

Source: recomputed; it is Oesterlé's Proposition 1 a) with the constant `c₄ = M/72` that this
proof gives (Oesterlé prints `M/96`; the coefficient bound in his proof fails for the constant term
of the quartic majorant),
J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé
631, Astérisque 121–122 (1985), 309–323, §3.4, Proposition 1 and its proof (pp. 317–318). -/
theorem oesterle_jOne_le (h : ℕ) {d M U : ℝ} (hd : 0 < d) (hM : 0 < M) (hU : 0 < U) {σ : ℝ}
    (hσ : 1 / 2 < σ) :
    (h : ℂ) ^ 2 * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
        (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (U : ℂ) ^ (-((σ : ℂ) + t * I)) * ((σ : ℂ) + t * I) ^ 2 *
          (((σ : ℂ) + t * I - 1 / 2) ^ 5)⁻¹) ≤
      ((M / 72 * h ^ 2 / √U * (|Real.log (d * M / U)| + 3) ^ 4 : ℝ) : ℂ) := by
  set y : ℝ := U / (d * M) with hydef
  have hy : 0 < y := by positivity
  set c : ℝ := d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) with hcdef
  have hc : 0 < c := by positivity
  set Y : ℝ := Real.log (d * M / U) with hYdef
  have hYy : Real.log y⁻¹ = Y := by rw [hydef, inv_div]
  set G : ℂ → ℂ := fun s => s ^ 2 * ((s - 1 / 2) ^ 5)⁻¹ with hGdef
  -- The kernel is integrable on the line.
  have hG : Integrable fun t : ℝ => G ((σ : ℂ) + t * I) := by
    have i3 := MellinInversePowerOfLinear.integrable_inv_sub_pow_vertical (m := 3) (by norm_num) hσ
    have i4 := MellinInversePowerOfLinear.integrable_inv_sub_pow_vertical (m := 4) (by norm_num) hσ
    have i5 := MellinInversePowerOfLinear.integrable_inv_sub_pow_vertical (m := 5) (by norm_num) hσ
    refine ((i3.add i4).add (i5.const_mul (1 / 4))).congr
      (Filter.Eventually.of_forall fun t => ?_)
    have hne : (σ : ℂ) + t * I - ((1 / 2 : ℝ) : ℂ) ≠ 0 := fun h => by
      have := congrArg re h; simp at this; linarith
    simp only [hGdef, Pi.add_apply]
    push_cast at hne ⊢
    field_simp
    ring
  obtain ⟨-, hint2, hform⟩ := mellinInv_prod_transform_mul G hG ν
    (fun _ => integrableOn_gammaMeasure (by linarith)) hy
  -- The integrand is `c y^{-s} Γ̂(s)² G(s)`.
  have hpt : ∀ t : ℝ, (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
      ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
      (U : ℂ) ^ (-((σ : ℂ) + t * I)) * ((σ : ℂ) + t * I) ^ 2 *
      (((σ : ℂ) + t * I - 1 / 2) ^ 5)⁻¹ = (c : ℂ) * ((y : ℂ) ^ (-((σ : ℂ) + t * I)) •
        ((∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I)) ∂ν j) * G ((σ : ℂ) + t * I))) := by
    intro t
    have hk : (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) * (M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) *
        (U : ℂ) ^ (-((σ : ℂ) + t * I)) = ((d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ((U / (d * M) : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) := by
      simpa only [div_eq_mul_inv] using cpow_split hd hM hU.le ((σ : ℂ) + t * I)
    rw [Fin.prod_univ_two]
    simp only [ν]
    rw [transform_gammaMeasure (by simp; linarith), smul_eq_mul, hGdef]
    simp only
    rw [hcdef, hydef]
    linear_combination (Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2 * ((σ : ℂ) + t * I) ^ 2 *
      (((σ : ℂ) + t * I - 1 / 2) ^ 5)⁻¹) * hk
  have hkey : (1 / (2 * Real.pi)) • ∫ t : ℝ, (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
      ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
      (U : ℂ) ^ (-((σ : ℂ) + t * I)) * ((σ : ℂ) + t * I) ^ 2 *
      (((σ : ℂ) + t * I - 1 / 2) ^ 5)⁻¹ =
      (c : ℂ) * mellinInv σ (fun s => (∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-s) ∂ν j) * G s) y := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul, mellinInv,
      mul_smul_comm]
  rw [hkey, hform]
  -- The measure `P` and positivity.
  set P : Measure (Fin 2 → ℝ) := Measure.pi fun j => (ν j).restrict (Ioi 0) with hP
  have : ∀ j, SigmaFinite ((ν j).restrict (Ioi 0)) := fun j =>
    sigmaFinite_restrict_Ioi_of_integrableOn_rpow
      (integrableOn_gammaMeasure (σ := 1) (by norm_num))
  have : SigmaFinite (gammaMeasure.restrict (Ioi 0)) :=
    sigmaFinite_restrict_Ioi_of_integrableOn_rpow (integrableOn_gammaMeasure (σ := 1) (by norm_num))
  have hposP : ∀ᵐ t ∂P, ∀ j, 0 < t j := by
    rw [ae_all_iff]
    exact fun j => Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Ioi)
  -- (3.4.7): `H(z)` is real and at most `z^{-1/2} B(log(1/z))`.
  have hH : ∀ z : ℝ, 0 < z → mellinInv σ G z = ((mellinInv σ G z).re : ℂ) ∧
      (mellinInv σ G z).re ≤ √z⁻¹ * Real.log z⁻¹ ^ 2 * (Real.log z⁻¹ + 8) ^ 2 / 96 := by
    intro z hz
    obtain ⟨h1, h2⟩ := mellinInv_sq_mul_inv_sub_half_pow_five hσ (inv_pos.2 hz)
    rw [inv_inv] at h1 h2
    refine ⟨by rw [h1, ofReal_re], ?_⟩
    rw [h1, ofReal_re]
    exact Complex.real_le_real.1 (h1 ▸ h2)
  -- The bounding function, a finite sum of products.
  set F : (Fin 2 → ℝ) → ℝ := fun t => ∑ k ∈ Finset.range 5, ∑ i ∈ Finset.range (k + 1),
    y ^ (-(1 / 2 : ℝ)) * β Y k * (k.choose i : ℝ) * ∏ j : Fin 2, φ (![i, k - i] j) (t j) with hF
  have hmom := fun a => moment a
  have hFint : Integrable F P := by
    refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ => ?_
    exact (Integrable.fintype_prod (f := fun j => φ (![i, k - i] j)) fun j =>
      (hmom _).1).const_mul _
  have hle : ∀ t : Fin 2 → ℝ, (∀ j, 0 < t j) → (mellinInv σ G (y * ∏ j, t j)).re ≤ F t := by
    intro t ht
    have hz : 0 < y * ∏ j, t j := mul_pos hy (Finset.prod_pos fun j _ => ht j)
    refine (hH _ hz).2.trans (le_of_eq ?_)
    rw [Fin.prod_univ_two]
    have h0 := ht 0
    have h1 := ht 1
    have hlog : Real.log (y * (t 0 * t 1))⁻¹ = Y + (-Real.log (t 0) + -Real.log (t 1)) := by
      rw [mul_inv, Real.log_mul (by positivity) (by positivity), hYy, mul_inv,
        Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_inv]
    have hsq : √(y * (t 0 * t 1))⁻¹ =
        y ^ (-(1 / 2 : ℝ)) * (t 0 ^ (-(1 / 2 : ℝ)) * t 1 ^ (-(1 / 2 : ℝ))) := by
      rw [Real.sqrt_eq_rpow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        Real.mul_rpow hy.le (by positivity), Real.mul_rpow h0.le h1.le]
    rw [hlog, hsq, mul_assoc, mul_div_assoc, B_eq, hF]
    simp only [Finset.mul_sum, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, φ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  -- The integral of `F`.
  have hFval : ∫ t, F t ∂P = y ^ (-(1 / 2 : ℝ)) * ∑ k ∈ Finset.range 5, β Y k *
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (m i * m (k - i)) := by
    rw [hP]
    simp only [hF, ν]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ =>
      (Integrable.fintype_prod (f := fun j => φ (![i, k - i] j)) fun j => (hmom _).1).const_mul _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun i _ =>
      (Integrable.fintype_prod (f := fun j => φ (![i, k - i] j)) fun j => (hmom _).1).const_mul _]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_fintype_prod_eq_prod (E := fun _ => ℝ)
      (f := fun j => φ (![i, k - i] j)), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (fun t => φ i t) = fun t => t ^ (-(1 / 2 : ℝ)) * (-Real.log t) ^ i from rfl,
      show (fun t => φ (k - i) t) = fun t => t ^ (-(1 / 2 : ℝ)) * (-Real.log t) ^ (k - i) from rfl,
      (hmom i).2, (hmom (k - i)).2]
    simp only [m]
    ring
  -- The sum is `P(Y)/96`.
  obtain ⟨m0, m1, m2, m3, m4⟩ := m_values
  set g := Real.eulerMascheroniConstant with hg
  set z := (riemannZeta 3).re with hz
  have hsum : ∑ k ∈ Finset.range 5, β Y k *
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (m i * m (k - i)) =
      (Y ^ 4 + (16 - 8 * g) * Y ^ 3 + (24 * g ^ 2 + 12 * (Real.pi ^ 2 / 6) - 96 * g + 64) * Y ^ 2 +
        (-32 * g ^ 3 - 48 * g * (Real.pi ^ 2 / 6) - 16 * z + 192 * g ^ 2 +
          96 * (Real.pi ^ 2 / 6) - 256 * g) * Y +
        (16 * g ^ 4 + 48 * g ^ 2 * (Real.pi ^ 2 / 6) + 32 * g * z +
          84 / 5 * (Real.pi ^ 2 / 6) ^ 2 - 128 * g ^ 3 - 192 * g * (Real.pi ^ 2 / 6) - 64 * z +
          256 * g ^ 2 + 128 * (Real.pi ^ 2 / 6))) / 96 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, β, Nat.choose, m0, m1, m2, m3, m4,
      Nat.sub_self, Nat.succ_sub_succ_eq_sub, tsub_zero]
    norm_num [m0, m1, m2, m3, m4]
    ring
  -- The numerical bound.
  have hpoly := poly_le (g := g) (s := Real.pi ^ 2 / 6) (z := z)
    Real.eulerMascheroniConstant_mem_Ioo_decimal.1 Real.eulerMascheroniConstant_mem_Ioo_decimal.2
    (by nlinarith [Real.pi_gt_d6]) (by nlinarith [Real.pi_lt_d6, Real.pi_gt_d6])
    riemannZeta_three_re_mem_Ioo_decimal.1 riemannZeta_three_re_mem_Ioo_decimal.2 Y
  -- Assembling.
  have hreal : ∫ t, mellinInv σ G (y * ∏ j, t j) ∂P =
      ((∫ t, (mellinInv σ G (y * ∏ j, t j)).re ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (hposP.mono fun t ht =>
      (hH _ (mul_pos hy (Finset.prod_pos fun j _ => ht j))).1)
  have hmono : ∫ t, (mellinInv σ G (y * ∏ j, t j)).re ∂P ≤ ∫ t, F t ∂P :=
    integral_mono_ae hint2.re hFint (hposP.mono fun t ht => hle t ht)
  rw [hreal, show (h : ℂ) ^ 2 * ((c : ℂ) * ((∫ t, (mellinInv σ G (y * ∏ j, t j)).re ∂P : ℝ) : ℂ)) =
    (((h : ℝ) ^ 2 * (c * ∫ t, (mellinInv σ G (y * ∏ j, t j)).re ∂P) : ℝ) : ℂ) by push_cast; ring,
    Complex.real_le_real]
  have hcy := const_eq hd hM hU
  rw [← hcdef, ← hydef] at hcy
  calc (h : ℝ) ^ 2 * (c * ∫ t, (mellinInv σ G (y * ∏ j, t j)).re ∂P)
      ≤ (h : ℝ) ^ 2 * (c * ∫ t, F t ∂P) := by gcongr
    _ = (h : ℝ) ^ 2 * (M / √U) * (∑ k ∈ Finset.range 5, β Y k *
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (m i * m (k - i))) := by
        rw [hFval, ← hcy]; ring
    _ ≤ (h : ℝ) ^ 2 * (M / √U) * (4 / 3 * (|Y| + 3) ^ 4 / 96) := by
        rw [hsum]; gcongr
    _ = M / 72 * h ^ 2 / √U * (|Real.log (d * M / U)| + 3) ^ 4 := by
        rw [hYdef]; ring

/-- **Oesterlé's Proposition 1 a): the bound for `J₁`.** There is a constant `c₄` depending only on
`M` with the following property. let `-d` be a fundamental discriminant with `d > 4`, `Q_d^{réd}`
the finite set of Gauss-reduced
forms `q = (a, b, c)` with `b² - 4ac = -d`, `h = |Q_d^{réd}|` and `a(q) = a`, let `M > 0`,
`γ(s) = M^s Γ(s)²`, `U ≥ 1` and `σ > 1`. Then
$$J_1 = h^2 \int_{\sigma-i\infty}^{\sigma+i\infty} d^{s - 1/2} \gamma(s + \tfrac12) U^{-s} s^2
  (s - \tfrac12)^{-5}\,\frac{ds}{2\pi i} \le c_4 \frac{h^2}{\sqrt U}
  \Bigl(\Bigl|\log\frac{dM}{U}\Bigr| + 3\Bigr)^4.$$

Here the line integral is `(2π)⁻¹ ∫_ℝ … dt` on `s = σ + it`, and `≤` is the order of
`ComplexOrder` (so `J₁` is real). Oesterlé gives the value `c₄ = M/96`; `oesterle_jOne_le` proves
`c₄ = M/72`, which is the constant taken here.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, Proposition 1 a) and its proof (pp. 317–318).
-/
theorem exists_oesterle_jOne_le_of_reducedForms :
    ∃ c₄ : ℝ → ℝ, ∀ {d : ℤ},
        ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-d) → 4 < d →
      ∀ {M : ℝ}, 0 < M → ∀ {U : ℝ}, 1 ≤ U → ∀ {σ : ℝ}, 1 < σ →
      ((reducedFormsOfDiscriminant (-d)).card : ℂ) ^ 2 * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
        ((d : ℝ) : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (U : ℂ) ^ (-((σ : ℂ) + t * I)) * ((σ : ℂ) + t * I) ^ 2 *
          (((σ : ℂ) + t * I - 1 / 2) ^ 5)⁻¹) ≤
      ((c₄ M * ((reducedFormsOfDiscriminant (-d)).card : ℝ) ^ 2 / √U * (|Real.log (d * M / U)| +
          3) ^ 4 : ℝ) : ℂ) := by
  refine ⟨fun M => M / 72, fun {d} _ hd {M} hM {U} hU {σ} hσ => ?_⟩
  have h4 : (4 : ℝ) < d := by exact_mod_cast hd
  exact oesterle_jOne_le _ (by linarith) hM (by linarith) (by linarith)

end MetaMathlibExt
