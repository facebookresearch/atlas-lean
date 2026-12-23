/-
Copyright (c) 2026 Sky (GitHub: ChironTheCentaur). All rights reserved.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
Authors: Sky (GitHub: ChironTheCentaur)

Ported from `PartitionsJensen/PartsModMinor.lean`
(ChironTheCentaur/rh-lab-partitions-jensen, commit 57beb8dbff7b84e125931fe2e53080f325f4f108).
-/

module

public import MathlibExt.Combinatorics.Enumerative.PartitionsModPrimeJensen.PartsModCone
public import MathlibExt.Combinatorics.Enumerative.ColoredPartitionsJensen.CircleMethod
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# the minor arc for `F_{a,p}(q) = ∏_{k ≥ 0} (1 − q^{pk+a})⁻¹`

For `p > 0`, `a > 0`, and `Re τ > 0`, with `L(τ) := ∑_k lf((pk+a)τ)` (whose exponential is
`∏_{k ≥ 0} (1 − e^{−(pk+a)τ})⁻¹`, equal to the remainder-count generating function `F_{a,p}(e^{−τ})`
when `0 < a < p` by `PartsModCone.hasSum_partsMod`), this file proves:

* `re_lf_le`: for `Re z > 0`, `Re lf(z) ≤ (lf (Re z)).re − (e^{−Re z} − Re e^{−z})` (first
  Lambert term).
* `re_L_le_sub_saving`: for `p > 0` and `Re τ > 0` (`y = Re τ`, `q = e^{−τ}`),
  `Re L(τ) ≤ Re L(y) − S`, where `S = e^{−ay}/(1−e^{−py}) − Re[q^a/(1−q^p)]`.
* `saving_ge`: for `0 < a < p`, `gcd(a,p) = 1`, there is `c > 0` with `S ≥ c/y` whenever
  `0 < y ≤ 1/(2p)` and `y ≤ |θ| ≤ π`. Far from the arcs `θ ≈ 2πj/p` the denominator wins
  (`‖1−q^p‖ ≥ (1+δ)(1−e^{−py})`); near one, `j ≠ 0` is forced by `|θ| ≥ y`, and `p ∤ ja` makes the
  phase `e^{−2πija/p}` lose a fixed fraction `γ` of the real part.
* `minorArc_partsMod`: `Re L(y+iθ) ≤ Re L(y) − c/y` on that range, and the norm form
  `‖exp L(y+iθ)‖ ≤ ‖exp L(y)‖ · e^{−c/y}`; `minorArc_partsMod_prime` for `p` prime, `1 ≤ a < p`.

Constants `c` (and the internal `γ`, `δ`) are existential and depend only on `(a, p)`.
-/

noncomputable section

@[expose] public section

open Complex Filter Topology
open scoped Real

namespace MetaMathlibExt.PartitionsModPrimeJensen.PartsModMinor

open MetaMathlibExt.PartitionsModPrimeJensen.PartsModCone

/-! ### The Lambert saving -/

theorem re_lf_le {z : ℂ} (hz : 0 < z.re) :
    (lf z).re ≤ (lf (z.re : ℂ)).re - (Real.exp (-z.re) - (Complex.exp (-z)).re) := by
  set x := Complex.exp (-z) with hx
  have hxn : ‖x‖ = Real.exp (-z.re) := by rw [hx, Complex.norm_exp]; simp
  have hx1 : ‖x‖ < 1 := by rw [hxn]; exact Real.exp_lt_one_iff.2 (by linarith)
  have h := MetaMathlibExt.ColoredPartitionsJensen.one_sub_norm_le hx1
  rw [hxn] at h
  have hpos : 0 < 1 - Real.exp (-z.re) := by
    linarith [Real.exp_lt_one_iff.2 (show -z.re < 0 by linarith)]
  have h1x : 0 < ‖1 - x‖ := lt_of_lt_of_le hpos (by
    have := Real.exp_pos (-(Real.exp (-z.re) - x.re))
    have hle : Real.exp (-(Real.exp (-z.re) - x.re)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith [Complex.re_le_norm x, hxn]
    nlinarith [norm_nonneg (1 - x)])
  have hlog := Real.log_le_log hpos h
  rw [Real.log_mul h1x.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hre1 : (lf z).re = -Real.log ‖1 - x‖ := by
    simp [lf, hx, Complex.log_re]
  have hre2 : (lf (z.re : ℂ)).re = -Real.log (1 - Real.exp (-z.re)) := by
    have : (1 : ℂ) - Complex.exp (-(z.re : ℂ)) = ((1 - Real.exp (-z.re) : ℝ) : ℂ) := by
      push_cast; rfl
    simp only [lf, neg_re, Complex.log_re, this, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos]
  rw [hre1, hre2]
  linarith

/- Arithmetic-progression geometric sum `∑_k q^{pk+a} = q^a/(1−q^p)` for `p > 0` and `‖q‖ < 1`,
specializing `hasSum_geometric_of_norm_lt_one` at `q^p` scaled by `q^a`. -/
private theorem hasSum_arith_pow {p a : ℕ} (hp : 0 < p) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ => q ^ (p * k + a)) (q ^ a / (1 - q ^ p)) := by
  have hqp : ‖q ^ p‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hp.ne'
  have h := (hasSum_geometric_of_norm_lt_one hqp).mul_left (q ^ a)
  convert h using 1
  · funext k; rw [← pow_mul, ← pow_add]; ring_nf
  · rw [div_eq_mul_inv]

/-- **Saving.** For `p > 0` and `Re τ > 0` (`y = Re τ`, `q = e^{−τ}`),
`Re L(τ) ≤ Re L(y) − (e^{−a y}/(1−e^{−p y}) − Re[q^a/(1−q^p)])`. -/
theorem re_L_le_sub_saving {p a : ℕ} (hp : 0 < p) {τ : ℂ} (hτ : 0 < τ.re) :
    (∑' k : ℕ, lf (((p * k + a : ℕ) : ℂ) * τ)).re ≤
      (∑' k : ℕ, lf (((p * k + a : ℕ) : ℂ) * (τ.re : ℂ))).re -
        (Real.exp (-τ.re) ^ a / (1 - Real.exp (-τ.re) ^ p) -
          (Complex.exp (-τ) ^ a / (1 - Complex.exp (-τ) ^ p)).re) := by
  have hτ' : 0 < ((τ.re : ℂ)).re := by simpa using hτ
  have h1 := Complex.hasSum_re (summable_lf_arith (a := a) hp hτ).hasSum
  have h2 := Complex.hasSum_re (summable_lf_arith (a := a) hp hτ').hasSum
  have hq : ‖Complex.exp (-τ)‖ < 1 := by
    rw [Complex.norm_exp]; simpa using hτ
  have hr0 : 0 ≤ Real.exp (-τ.re) := (Real.exp_pos _).le
  have hr1 : Real.exp (-τ.re) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h3 : HasSum (fun k : ℕ => Real.exp (-τ.re) ^ (p * k + a))
      (Real.exp (-τ.re) ^ a / (1 - Real.exp (-τ.re) ^ p)) := by
    have hrp : Real.exp (-τ.re) ^ p < 1 := pow_lt_one₀ hr0 hr1 hp.ne'
    have h := (hasSum_geometric_of_lt_one (pow_nonneg hr0 p) hrp).mul_left (Real.exp (-τ.re) ^ a)
    convert h using 1
    · funext k; rw [← pow_mul, ← pow_add]; ring_nf
    · rw [div_eq_mul_inv]
  have h4 := Complex.hasSum_re (hasSum_arith_pow (a := a) hp hq)
  refine hasSum_le (fun k => ?_) h1 (h2.sub (h3.sub h4))
  have hnpos : (0 : ℝ) < ((p * k + a : ℕ) : ℝ) ∨ ((p * k + a : ℕ) : ℝ) = 0 := by
    rcases Nat.eq_zero_or_pos (p * k + a) with h | h
    · right; simp [h]
    · left; exact_mod_cast h
  have hz : (((p * k + a : ℕ) : ℂ) * τ).re = ((p * k + a : ℕ) : ℝ) * τ.re := by
    rw [show (((p * k + a : ℕ) : ℂ))
      = (((p * k + a : ℕ) : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul]
  have hzr : ((p * k + a : ℕ) : ℂ) * (τ.re : ℂ) = (((((p * k + a : ℕ) : ℂ) * τ).re : ℝ) : ℂ) := by
    rw [hz]; push_cast; ring
  have hexp1 : Real.exp (-(((p * k + a : ℕ) : ℝ) * τ.re)) = Real.exp (-τ.re) ^ (p * k + a) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp2 : Complex.exp (-(((p * k + a : ℕ) : ℂ) * τ)) = Complex.exp (-τ) ^ (p * k + a) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rcases hnpos with hn | hn
  · have hzpos : 0 < (((p * k + a : ℕ) : ℂ) * τ).re := by rw [hz]; exact mul_pos hn hτ
    have h := re_lf_le hzpos
    rw [← hzr, hz, hexp1, hexp2] at h
    simpa using h
  · have h0 : ((p * k + a : ℕ) : ℂ) = 0 := by
      exact_mod_cast (show ((p * k + a : ℕ) : ℝ) = 0 from hn)
    have h0' : p * k + a = 0 := by exact_mod_cast h0
    simp [h0', lf]

/-! ### The phase constant `γ` -/

/-- For `p ≥ 2` there is `γ ∈ (0, 1]` with `cos(2πm/p) ≤ 1 − γ` for every integer `m` with `p ∤ m`.
-/
theorem exists_gamma {p : ℕ} (hp : 2 ≤ p) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ m : ℤ, ¬ (p : ℤ) ∣ m → Real.cos (2 * π * m / p) ≤ 1 - γ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  set S : Finset ℤ := Finset.Ioo 0 (p : ℤ) with hS
  have hne : S.Nonempty := ⟨1, by simp [hS]; omega⟩
  set f : ℤ → ℝ := fun r => 1 - Real.cos (2 * π * r / p) with hf
  obtain ⟨r0, hr0, hmin⟩ := S.exists_min_image f hne
  have hr0' : 0 < r0 ∧ r0 < p := by simpa [hS] using hr0
  have hfpos : ∀ r ∈ S, 0 < f r := by
    intro r hr
    have hr' : 0 < r ∧ r < p := by simpa [hS] using hr
    have hle : Real.cos (2 * π * r / p) ≤ 1 := Real.cos_le_one _
    have hneq : Real.cos (2 * π * r / p) ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h
      have hnr : (n : ℝ) * p = r := by
        have hπ : (0 : ℝ) < π := Real.pi_pos
        field_simp at hn
        nlinarith [hn]
      have hnr' : n * (p : ℤ) = r := by exact_mod_cast hnr
      have : 0 < n := by
        by_contra hc; push Not at hc
        nlinarith [hr'.1]
      nlinarith [hr'.2]
    simp only [hf]
    exact sub_pos.2 (lt_of_le_of_ne hle hneq)
  refine ⟨min (f r0) 1, lt_min (hfpos r0 hr0) one_pos, min_le_right _ _, fun m hm => ?_⟩
  set r := m % (p : ℤ) with hr
  have hpz : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hpz.ne'
  have hrp : r < p := Int.emod_lt_of_pos _ hpz
  have hrne : r ≠ 0 := fun h => hm (Int.dvd_of_emod_eq_zero h)
  have hrS : r ∈ S := by simp [hS]; omega
  have hdecomp : m = r + (p : ℤ) * (m / p) := (Int.emod_add_mul_ediv m p).symm
  have hcos : Real.cos (2 * π * m / p) = Real.cos (2 * π * r / p) := by
    have : 2 * π * (m : ℝ) / p = 2 * π * r / p + ((m / (p : ℤ) : ℤ) : ℝ) * (2 * π) := by
      have hm' : (m : ℝ) = r + p * ((m / (p : ℤ) : ℤ) : ℝ) := by exact_mod_cast hdecomp
      rw [hm']; field_simp
    rw [this, Real.cos_add_int_mul_two_pi]
  rw [hcos]
  have := hmin r hrS
  have h2 : Real.cos (2 * π * r / p) = 1 - f r := by simp [hf]
  rw [h2]
  linarith [min_le_left (f r0) 1]

/-! ### The near-arc and far-arc bounds -/

private theorem w_re (R φ : ℝ) :
    (1 - (R : ℂ) * Complex.exp (-(φ : ℂ) * I)).re = 1 - R * Real.cos φ := by
  rw [show -(φ : ℂ) * I = ((-φ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem w_im (R φ : ℝ) :
    (1 - (R : ℂ) * Complex.exp (-(φ : ℂ) * I)).im = R * Real.sin φ := by
  rw [show -(φ : ℂ) * I = ((-φ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- **Near an arc `θ ≈ 2πj/p`, `j ≠ 0`.** -/
theorem near_bound {R φ γ : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hφ : |φ| ≤ γ / 4 * (1 - R)) {ω η : ℂ} (hω : ‖ω‖ = 1) (hωre : ω.re ≤ 1 - γ)
    (hη : ‖η - 1‖ ≤ |φ|) :
    (ω * η / (1 - (R : ℂ) * Complex.exp (-(φ : ℂ) * I))).re ≤ (1 - γ / 2) / (1 - R) := by
  set w := 1 - (R : ℂ) * Complex.exp (-(φ : ℂ) * I) with hw
  have hwr := w_re R φ
  have hwi := w_im R φ
  rw [← hw] at hwr hwi
  have h1R : 0 < 1 - R := by linarith
  have hwre : 1 - R ≤ w.re := by rw [hwr]; nlinarith [Real.cos_le_one φ]
  have hwre0 : 0 < w.re := lt_of_lt_of_le h1R hwre
  have hD : w.re ^ 2 ≤ Complex.normSq w := by rw [Complex.normSq_apply]; nlinarith [sq_nonneg w.im]
  have hD0 : 0 < Complex.normSq w := lt_of_lt_of_le (by positivity) hD
  have hwn : 1 - R ≤ ‖w‖ := hwre.trans (Complex.re_le_norm w)
  have hwne : w ≠ 0 := by intro h; rw [h] at hwre0; simp at hwre0
  -- split `ω η / w = ω / w + ω (η − 1) / w`
  have hsplit : ω * η / w = ω / w + ω * (η - 1) / w := by field_simp; ring
  have hB : (ω * (η - 1) / w).re ≤ |φ| / (1 - R) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, norm_mul, hω, one_mul]
    exact div_le_div₀ (abs_nonneg _) hη h1R hwn
  have hA : (ω / w).re ≤ (1 - γ) / (1 - R) + |φ| / (1 - R) ^ 2 := by
    rw [Complex.div_re]
    have hA1 : ω.re * w.re / Complex.normSq w ≤ (1 - γ) / (1 - R) := by
      have hq : w.re / Complex.normSq w ≤ 1 / (1 - R) := by
        rw [div_le_div_iff₀ hD0 h1R]
        nlinarith
      rcases le_or_gt 0 ω.re with hpos | hneg
      · calc ω.re * w.re / Complex.normSq w = ω.re * (w.re / Complex.normSq w) := by ring
          _ ≤ (1 - γ) * (1 / (1 - R)) := by
              apply mul_le_mul hωre hq (by positivity) (by linarith)
          _ = (1 - γ) / (1 - R) := by ring
      · have : ω.re * w.re / Complex.normSq w ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by nlinarith) hD0.le
        exact this.trans (div_nonneg (by linarith) h1R.le)
    have hA2 : ω.im * w.im / Complex.normSq w ≤ |φ| / (1 - R) ^ 2 := by
      have hωi : |ω.im| ≤ 1 := hω ▸ Complex.abs_im_le_norm ω
      have hwi' : |w.im| ≤ |φ| := by
        rw [hwi, abs_mul, abs_of_pos hR0]
        calc R * |Real.sin φ| ≤ 1 * |φ| := by
              apply mul_le_mul hR1.le (Real.abs_sin_le_abs) (abs_nonneg _) zero_le_one
          _ = |φ| := one_mul _
      have hnum : ω.im * w.im ≤ |φ| := by
        calc ω.im * w.im ≤ |ω.im * w.im| := le_abs_self _
          _ = |ω.im| * |w.im| := abs_mul _ _
          _ ≤ 1 * |φ| := mul_le_mul hωi hwi' (abs_nonneg _) zero_le_one
          _ = |φ| := one_mul _
      have hD2 : (1 - R) ^ 2 ≤ Complex.normSq w := le_trans (by nlinarith) hD
      calc ω.im * w.im / Complex.normSq w ≤ |φ| / Complex.normSq w :=
            div_le_div_of_nonneg_right hnum hD0.le
        _ ≤ |φ| / (1 - R) ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hD2
    linarith
  rw [hsplit, Complex.add_re]
  have hφ1 : |φ| / (1 - R) ^ 2 ≤ γ / 4 / (1 - R) := by
    rw [div_le_div_iff₀ (by positivity) h1R]; nlinarith
  have hφ2 : |φ| / (1 - R) ≤ γ / 4 / (1 - R) := by
    apply div_le_div_of_nonneg_right _ h1R.le
    nlinarith [abs_nonneg φ]
  have : (1 - γ) / (1 - R) + γ / 4 / (1 - R) + γ / 4 / (1 - R) = (1 - γ / 2) / (1 - R) := by
    field_simp; ring
  linarith

/-- `‖1 − R e^{−iφ}‖² = (1−R)² + 2R(1 − cos φ)`. -/
theorem normSq_w (R φ : ℝ) :
    Complex.normSq (1 - (R : ℂ) * Complex.exp (-(φ : ℂ) * I))
      = (1 - R) ^ 2 + 2 * R * (1 - Real.cos φ) := by
  rw [Complex.normSq_apply, w_re, w_im]
  linear_combination R ^ 2 * Real.sin_sq_add_cos_sq φ

/-! ### The saving bound -/

/-- In the near case (`1/2 ≤ R < 1`, `0 < γ ≤ 1`, reduced `|φ| ≤ π`, and
`(1 − R)² + 2 R (1 − cos φ) < ((1 + δ)(1 − R))²` with `δ = γ²/240`), the angle defect satisfies
`|φ| ≤ (γ/4)(1 − R)`. -/
theorem phi_small {R φ γ : ℝ} (hRh : 1 / 2 ≤ R) (hR1 : R < 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hφπ : |φ| ≤ π)
    (hnorm2 : (1 - R) ^ 2 + 2 * R * (1 - Real.cos φ) < ((1 + γ ^ 2 / 240) * (1 - R)) ^ 2) :
    |φ| ≤ γ / 4 * (1 - R) := by
  set δ := γ ^ 2 / 240 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; nlinarith
  have h1R : 0 < 1 - R := by linarith
  have hcosφ := Real.cos_le_one_sub_mul_cos_sq hφπ
  have hπ2 : π ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hπ0 : 0 < π ^ 2 := by positivity
  have h1 : 2 * R * (1 - Real.cos φ) < 3 * δ * (1 - R) ^ 2 := by
    have : ((1 + δ) * (1 - R)) ^ 2 = (1 - R) ^ 2 + (2 * δ + δ ^ 2) * (1 - R) ^ 2 := by ring
    have h2 : (2 * δ + δ ^ 2) * (1 - R) ^ 2 ≤ 3 * δ * (1 - R) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
    linarith
  have h2 : 2 / π ^ 2 * φ ^ 2 ≤ 1 - Real.cos φ := by linarith
  have h2' : 0 ≤ 2 / π ^ 2 * φ ^ 2 := by positivity
  have h3 : 2 / π ^ 2 * φ ^ 2 < 3 * δ * (1 - R) ^ 2 := by nlinarith
  have h4 : φ ^ 2 < 3 / 2 * δ * (1 - R) ^ 2 * π ^ 2 := by
    have h5 : 2 / π ^ 2 * φ ^ 2 * π ^ 2 = 2 * φ ^ 2 := by field_simp
    nlinarith
  have h5 : 3 / 2 * δ * (1 - R) ^ 2 * π ^ 2 ≤ 15 * δ * (1 - R) ^ 2 := by
    have : 0 ≤ δ * (1 - R) ^ 2 := by positivity
    nlinarith
  have h6 : 15 * δ * (1 - R) ^ 2 = (γ / 4 * (1 - R)) ^ 2 := by rw [hδ]; ring
  have hφsq : φ ^ 2 ≤ (γ / 4 * (1 - R)) ^ 2 := by linarith
  have := sq_le_sq.1 hφsq
  rwa [abs_of_nonneg (by positivity : 0 ≤ γ / 4 * (1 - R))] at this

/-- Rounding `pθ/(2π)`: `φ = pθ − 2πj` has `|φ| ≤ π`, and `|j| < p` when `|θ| ≤ π`, `p ≥ 2`. -/
theorem round_facts {p : ℕ} (hp : 2 ≤ p) {θ : ℝ} (hθ2 : |θ| ≤ π) :
    |p * θ - 2 * π * round (p * θ / (2 * π))| ≤ π ∧ |round (p * θ / (2 * π))| < (p : ℤ) := by
  have hπ : 0 < π := Real.pi_pos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set x := p * θ / (2 * π) with hx
  set j := round x with hj
  have h := abs_sub_round x
  rw [← hj] at h
  constructor
  · have : p * θ - 2 * π * j = 2 * π * (x - j) := by rw [hx]; field_simp
    rw [this, abs_mul, abs_of_pos (by positivity)]
    nlinarith
  · have hb : |x| ≤ p / 2 := by
      rw [hx, abs_div, abs_mul, abs_of_pos hp0, abs_of_pos (by positivity : (0:ℝ) < 2 * π),
        div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hjr : |(j : ℝ)| < p := by
      have h1 := abs_sub_abs_le_abs_sub (j : ℝ) x
      rw [abs_sub_comm] at h1
      linarith
    exact_mod_cast hjr

/-- For `p > 0`, the phase split `e^{−iaθ} = e^{−2πi ja/p} · e^{−i aφ/p}` where `φ = pθ − 2πj`. -/
theorem phase_split {p a : ℕ} (hp0 : (0 : ℝ) < p) (θ : ℝ) (j : ℤ) :
    Complex.exp (-((a * θ : ℝ) : ℂ) * I) =
      Complex.exp (((-(2 * π * (j * a : ℤ) / p)) : ℝ) * I) *
        Complex.exp (I * ((-(a * (p * θ - 2 * π * j) / p)) : ℝ)) := by
  rw [← Complex.exp_add]
  congr 1
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  push_cast
  field_simp
  ring

/-- **Near an arc.** For `2 ≤ p`, `0 < a < p` coprime to `p`, `0 < γ ≤ 1` with cosine gap
`∀ m, ¬ (p : ℤ) ∣ m → cos(2πm/p) ≤ 1 − γ`, `0 < y ≤ |θ| ≤ π`, `R = exp(−py)` in `[1/2, 1)`, and
`‖1 − R e^{−ipθ}‖ < (1 + γ²/240)(1 − R)`, we have
`Re(e^{−iaθ} / (1 − R e^{−ipθ})) ≤ (1 − γ/2) / (1 − R)`. -/
theorem near_case {p a : ℕ} (hp : 2 ≤ p) (ha : 0 < a) (hap : a < p) (hcop : Nat.Coprime a p)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hγm : ∀ m : ℤ, ¬ (p : ℤ) ∣ m → Real.cos (2 * π * m / p) ≤ 1 - γ)
    {y θ : ℝ} (_hy : 0 < y) (hθ1 : y ≤ |θ|) (hθ2 : |θ| ≤ π)
    {R : ℝ} (hR : R = Real.exp (-(p * y))) (hRh : 1 / 2 ≤ R) (hR1 : R < 1)
    (hfar : ‖1 - (R : ℂ) * Complex.exp (-((p * θ : ℝ) : ℂ) * I)‖ < (1 + γ ^ 2 / 240) * (1 - R)) :
    (Complex.exp (-((a * θ : ℝ) : ℂ) * I) /
        (1 - (R : ℂ) * Complex.exp (-((p * θ : ℝ) : ℂ) * I))).re ≤ (1 - γ / 2) / (1 - R) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hR0 : 0 < R := by rw [hR]; exact Real.exp_pos _
  have h1R : 0 < 1 - R := by linarith
  obtain ⟨hφπ, hjp⟩ := round_facts hp hθ2
  set j : ℤ := round (p * θ / (2 * π)) with hj
  set φ : ℝ := p * θ - 2 * π * j with hφ
  have hwφ : 1 - (R : ℂ) * Complex.exp (-((p * θ : ℝ) : ℂ) * I) =
      1 - (R : ℂ) * Complex.exp (-(φ : ℂ) * I) := by
    congr 2
    rw [show -((p * θ : ℝ) : ℂ) * I = -(φ : ℂ) * I + ((-j : ℤ) : ℂ) * (2 * π * I) by
      rw [hφ]; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hwφ] at hfar ⊢
  have hnorm2 : Complex.normSq (1 - (R : ℂ) * Complex.exp (-(φ : ℂ) * I)) <
      ((1 + γ ^ 2 / 240) * (1 - R)) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_lt_pow_left₀ hfar (norm_nonneg _) two_ne_zero
  rw [normSq_w] at hnorm2
  have hφle := phi_small hRh hR1 hγ hγ1 hφπ hnorm2
  -- `j ≠ 0`, because `|θ| ≥ y`
  have hj0 : j ≠ 0 := by
    intro h0
    have hφ0 : φ = p * θ := by rw [hφ, h0]; simp
    have hRlow : 1 - p * y ≤ R := by rw [hR]; linarith [Real.add_one_le_exp (-(p * y))]
    have hpθ : 1 - R ≤ |φ| := by
      rw [hφ0, abs_mul, abs_of_pos hp0]
      nlinarith
    have : γ / 4 * (1 - R) < 1 - R := by nlinarith
    linarith
  have hndvd : ¬ (p : ℤ) ∣ j * a := by
    intro hd
    have hcop' : IsCoprime (p : ℤ) (a : ℤ) := Nat.isCoprime_iff_coprime.2 hcop.symm
    exact hj0 (Int.eq_zero_of_abs_lt_dvd (hcop'.dvd_of_dvd_mul_right hd) hjp)
  set ω : ℂ := Complex.exp (((-(2 * π * (j * a : ℤ) / p)) : ℝ) * I) with hω
  set η : ℂ := Complex.exp (I * ((-(a * φ / p)) : ℝ)) with hη
  have hωn : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hωre : ω.re ≤ 1 - γ := by
    rw [hω, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; exact hγm _ hndvd
  have hηn : ‖η - 1‖ ≤ |φ| := by
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_of_pos hp0,
      abs_of_pos (show (0 : ℝ) < a by exact_mod_cast ha), div_le_iff₀ hp0]
    have : (a : ℝ) ≤ p := by exact_mod_cast hap.le
    nlinarith [abs_nonneg φ]
  rw [phase_split hp0 θ j]
  exact near_bound hR0 hR1 hγ hγ1 hφle hωn hωre hηn

/-- **Minor-arc phase bound.** For `p ≥ 2`, `0 < a < p`, `gcd(a,p) = 1` there is `κ > 0` such that
for
`0 < y ≤ 1/(2p)` and `y ≤ |θ| ≤ π`, `Re[e^{−iaθ}/(1 − e^{−py}e^{−ipθ})] ≤ (1−κ)/(1−e^{−py})`. -/
theorem exists_kappa {p a : ℕ} (hp : 2 ≤ p) (ha : 0 < a) (hap : a < p) (hcop : Nat.Coprime a p) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ y θ : ℝ, 0 < y → y ≤ 1 / (2 * p) → y ≤ |θ| → |θ| ≤ π →
      (Complex.exp (-((a * θ : ℝ) : ℂ) * I) /
        (1 - (Real.exp (-(p * y)) : ℂ) * Complex.exp (-((p * θ : ℝ) : ℂ) * I))).re ≤
        (1 - κ) / (1 - Real.exp (-(p * y))) := by
  obtain ⟨γ, hγ, hγ1, hγm⟩ := exists_gamma hp
  set δ : ℝ := γ ^ 2 / 240 with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨min (δ / (1 + δ)) (γ / 2), lt_min (by positivity) (by positivity), ?_⟩
  intro y θ hy hy2 hθ1 hθ2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  set R := Real.exp (-(p * y)) with hR
  have hpy : p * y ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hy2; nlinarith
  have hR1 : R < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hRlow : 1 - p * y ≤ R := by linarith [Real.add_one_le_exp (-(p * y))]
  have hRh : 1 / 2 ≤ R := by linarith
  have h1R : 0 < 1 - R := by linarith
  by_cases hfar : (1 + δ) * (1 - R) ≤ ‖1 - (R : ℂ) * Complex.exp (-((p * θ : ℝ) : ℂ) * I)‖
  · -- far from every arc
    calc (Complex.exp (-((a * θ : ℝ) : ℂ) * I) /
          (1 - (R : ℂ) * Complex.exp (-((p * θ : ℝ) : ℂ) * I))).re
        ≤ ‖Complex.exp (-((a * θ : ℝ) : ℂ) * I) /
          (1 - (R : ℂ) * Complex.exp (-((p * θ : ℝ) : ℂ) * I))‖ := Complex.re_le_norm _
      _ = 1 / ‖1 - (R : ℂ) * Complex.exp (-((p * θ : ℝ) : ℂ) * I)‖ := by
          rw [norm_div, show -((a * θ : ℝ) : ℂ) * I = ((-(a * θ) : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
      _ ≤ 1 / ((1 + δ) * (1 - R)) := one_div_le_one_div_of_le (by positivity) hfar
      _ = (1 - δ / (1 + δ)) / (1 - R) := by field_simp; ring
      _ ≤ (1 - min (δ / (1 + δ)) (γ / 2)) / (1 - R) := by
          apply div_le_div_of_nonneg_right _ h1R.le
          linarith [min_le_left (δ / (1 + δ)) (γ / 2)]
  · push Not at hfar
    refine (near_case hp ha hap hcop hγ hγ1 hγm hy hθ1 hθ2 hR hRh hR1 hfar).trans ?_
    apply div_le_div_of_nonneg_right _ h1R.le
    linarith [min_le_right (δ / (1 + δ)) (γ / 2)]

/-- **Saving bound.** For `p ≥ 2`, `0 < a < p`, `gcd(a,p) = 1` there is `c > 0` with
`e^{−ay}/(1−e^{−py}) − Re[q^a/(1−q^p)] ≥ c/y`, `q = e^{−(y+iθ)}`, whenever `0 < y ≤ 1/(2p)` and
`y ≤ |θ| ≤ π`. -/
theorem saving_ge {p a : ℕ} (hp : 2 ≤ p) (ha : 0 < a) (hap : a < p) (hcop : Nat.Coprime a p) :
    ∃ c : ℝ, 0 < c ∧ ∀ y θ : ℝ, 0 < y → y ≤ 1 / (2 * p) → y ≤ |θ| → |θ| ≤ π →
      c / y ≤ Real.exp (-y) ^ a / (1 - Real.exp (-y) ^ p) -
        (Complex.exp (-((y : ℂ) + θ * I)) ^ a / (1 - Complex.exp (-((y : ℂ) + θ * I)) ^ p)).re := by
  obtain ⟨κ, hκ, hκb⟩ := exists_kappa hp ha hap hcop
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ⟨κ / (2 * p), by positivity, fun y θ hy hy2 hθ1 hθ2 => ?_⟩
  have hb := hκb y θ hy hy2 hθ1 hθ2
  set R := Real.exp (-(p * y)) with hR
  have hpy : p * y ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hy2; nlinarith
  have hR1 : R < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hRlow : 1 - p * y ≤ R := by linarith [Real.add_one_le_exp (-(p * y))]
  have h1R : 0 < 1 - R := by linarith
  have hpow : ∀ n : ℕ, Real.exp (-y) ^ n = Real.exp (-(n * y)) := fun n => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hEa : 1 / 2 ≤ Real.exp (-(a * y)) := by
    have : (a : ℝ) * y ≤ p * y := by
      apply mul_le_mul_of_nonneg_right _ hy.le; exact_mod_cast hap.le
    linarith [Real.add_one_le_exp (-(a * y))]
  -- complex side
  have hqa : Complex.exp (-((y : ℂ) + θ * I)) ^ a =
      (Real.exp (-(a * y)) : ℂ) * Complex.exp (-((a * θ : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hqp : Complex.exp (-((y : ℂ) + θ * I)) ^ p =
      (R : ℂ) * Complex.exp (-((p * θ : ℝ) : ℂ) * I) := by
    rw [hR, ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hqa, hqp, mul_div_assoc, Complex.re_ofReal_mul, hpow, hpow, ← hR]
  set X := (Complex.exp (-((a * θ : ℝ) : ℂ) * I) /
    (1 - (R : ℂ) * Complex.exp (-((p * θ : ℝ) : ℂ) * I))).re with hX
  -- `e^{−ay}(1/(1−R) − X) ≥ e^{−ay} κ/(1−R) ≥ κ/(2py)`
  have h1 : κ / (1 - R) ≤ 1 / (1 - R) - X := by
    have : (1 - κ) / (1 - R) = 1 / (1 - R) - κ / (1 - R) := by ring
    linarith
  have h2 : κ / (p * y) ≤ κ / (1 - R) := div_le_div_of_nonneg_left hκ.le h1R (by linarith)
  have h3 : κ / (2 * p) / y = 1 / 2 * (κ / (p * y)) := by field_simp
  have h4 : 0 ≤ κ / (1 - R) := by positivity
  calc κ / (2 * p) / y = 1 / 2 * (κ / (p * y)) := h3
    _ ≤ Real.exp (-(a * y)) * (κ / (1 - R)) := by
        apply mul_le_mul hEa h2 (by positivity) (Real.exp_pos _).le
    _ ≤ Real.exp (-(a * y)) * (1 / (1 - R) - X) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (-(a * y)) / (1 - R) - Real.exp (-(a * y)) * X := by ring

/-! ### The minor arc -/

/-- **Minor arc for `F_{a,p}`.** For `p ≥ 2`, `0 < a < p`, `gcd(a,p) = 1` there is `c > 0` such that
for
`0 < y ≤ 1/(2p)` and `y ≤ |θ| ≤ π`:
`Re ∑_k lf((pk+a)(y+iθ)) ≤ Re ∑_k lf((pk+a)y) − c/y`. -/
theorem minorArc_partsMod {p a : ℕ} (hp : 2
  ≤ p) (ha : 0 < a) (hap : a < p) (hcop : Nat.Coprime a p) :
    ∃ c : ℝ, 0 < c ∧ ∀ y θ : ℝ, 0 < y → y ≤ 1 / (2 * p) → y ≤ |θ| → |θ| ≤ π →
      (∑' k : ℕ, lf (((p * k + a : ℕ) : ℂ) * ((y : ℂ) + θ * I))).re ≤
        (∑' k : ℕ, lf (((p * k + a : ℕ) : ℂ) * (y : ℂ))).re - c / y := by
  obtain ⟨c, hc, hcb⟩ := saving_ge hp ha hap hcop
  refine ⟨c, hc, fun y θ hy hy2 hθ1 hθ2 => ?_⟩
  have hτ : 0 < ((y : ℂ) + θ * I).re := by simpa using hy
  have h := re_L_le_sub_saving (a := a) (show 0 < p by omega) hτ
  have hre : ((y : ℂ) + θ * I).re = y := by simp
  rw [hre] at h
  have := hcb y θ hy hy2 hθ1 hθ2
  linarith

/-- **Minor arc, norm form.** `‖F_{a,p}(e^{−(y+iθ)})‖ ≤ ‖F_{a,p}(e^{−y})‖ e^{−c/y}` on the same
range, with
`F_{a,p}(e^{−τ}) = exp ∑_k lf((pk+a)τ)` (`PartsModCone.hasSum_partsMod`). -/
theorem minorArc_partsMod_norm {p a : ℕ} (hp : 2 ≤ p) (ha : 0 < a) (hap : a < p)
    (hcop : Nat.Coprime a p) :
    ∃ c : ℝ, 0 < c ∧ ∀ y θ : ℝ, 0 < y → y ≤ 1 / (2 * p) → y ≤ |θ| → |θ| ≤ π →
      ‖Complex.exp (∑' k : ℕ, lf (((p * k + a : ℕ) : ℂ) * ((y : ℂ) + θ * I)))‖ ≤
        ‖Complex.exp (∑' k : ℕ, lf (((p * k + a : ℕ) : ℂ) * (y : ℂ)))‖ * Real.exp (-(c / y)) := by
  obtain ⟨c, hc, hcb⟩ := minorArc_partsMod hp ha hap hcop
  refine ⟨c, hc, fun y θ hy hy2 hθ1 hθ2 => ?_⟩
  rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [hcb y θ hy hy2 hθ1 hθ2])

/-- The atlas hypotheses (`p` prime, `1 ≤ a < p`) give the minor-arc bound. -/
theorem minorArc_partsMod_prime {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hap : a < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ y θ : ℝ, 0 < y → y ≤ 1 / (2 * p) → y ≤ |θ| → |θ| ≤ π →
      ‖Complex.exp (∑' k : ℕ, lf (((p * k + a : ℕ) : ℂ) * ((y : ℂ) + θ * I)))‖ ≤
        ‖Complex.exp (∑' k : ℕ, lf (((p * k + a : ℕ) : ℂ) * (y : ℂ)))‖ * Real.exp (-(c / y)) := by
  have hcop : Nat.Coprime a p :=
    (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by
      have := Nat.le_of_dvd (by omega) h; omega)))
  exact minorArc_partsMod_norm hp.two_le (by omega) hap hcop

end MetaMathlibExt.PartitionsModPrimeJensen.PartsModMinor
