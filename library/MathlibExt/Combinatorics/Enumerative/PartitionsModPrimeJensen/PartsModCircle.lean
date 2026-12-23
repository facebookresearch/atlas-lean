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

Ported from `PartitionsJensen/PartsModCircle.lean`
(ChironTheCentaur/rh-lab-partitions-jensen, commit 57beb8dbff7b84e125931fe2e53080f325f4f108).
-/

module

public import MathlibExt.Combinatorics.Enumerative.PartitionsModPrimeJensen.PartsModCone
public import MathlibExt.Combinatorics.Enumerative.PartitionsModPrimeJensen.PartsModMinor
public import MathlibExt.Combinatorics.Enumerative.PartitionsModPrimeJensen.PartsModModel
public import MathlibExt.Combinatorics.Enumerative.ColoredPartitionsJensen.Assembly

/-!
# the circle method for partitions into parts `≡ a (mod p)`

For `p > 0`, `a > 0`, and `Re τ > 0` (`q = e^{−τ}`), `exp L(τ) = ∏_{k ≥ 0} (1 − q^{pk+a})⁻¹`; when
`0 < a < p`, this equals `∑ b(n) qⁿ` (`hasSum_partsMod`) where `b(n) = bPM p a n` counts partitions
of `n` whose parts `i` satisfy `i % p = a`. With `A = π²/(6p)`, `s₀ = 1/2 − a/p`, and the model
`partsMain A s₀ q J x = ∑_{j ≤ J} q_j x^{s₀−j−1} bT(s₀−j, A x)`:

* `coeff_eq_integral_tsum`: the Cauchy formula on `|q| = e^{−y}` (`y > 0`) for any power series
  whose coefficients are absolutely summable there (term-by-term integration; no analyticity).
* `major_expansion` (for `p > 0, a > 0`): from `cone_expansion` (order `J + 1`) and the Taylor
  expansion of `exp(∑_j c_j w^j)`, on the punctured cone `|Im τ| ≤ Re τ`, `0 < ‖τ‖ ≤ δ`:
  `‖exp L(τ) − e^{A/τ} τ^{−s₀} ∑_{j ≤ J} e_j τ^j‖ ≤ K ‖e^{A/τ}‖ ‖τ^{−s₀}‖ ‖τ‖^{J+1}` with
  `e₀ ≠ 0`. Under `0 < a < p`, `major_expansion_pos` uses `exp L(y) > 0` on the real axis via
  `e0_re_im` to establish `Im e₀ = 0` and `Re e₀ ≥ 0`, hence `Re e₀ > 0`.
* major arc `|θ| ≤ y`: the main part is `∑_j e_j I_y(s₀ − j)`, which is `∑_j e_j S(s₀ − j)`
  (`sSer`) up to `e^{A/(2y)+ny}·poly` (`norm_iArc_sub_sSer_le`, descending from `s₀ + 2`);
* minor arcs `y ≤ |θ| ≤ π` with `0 < y ≤ 1/(2p)`: for `p` prime and `1 ≤ a < p`,
  `minorArc_partsMod_prime` gives `‖exp L(y + iθ)‖ ≤ ‖exp L(y)‖ e^{−c/y}`.

At `y = √A/t`, `n = t²`, for `p` prime and `1 ≤ a < p`, `partsMod_asymp` gives `c₀` such that for
every `J` there exist real `q_j` with `q₀ > 0` and `C` with, for all sufficiently large `n`,
`b(n) = partsMain A s₀ q J n · (1 + ρ(n))`, `|ρ(n)| ≤ C n^{c₀ − J/2}`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory Asymptotics
open scoped Real

namespace MetaMathlibExt.PartitionsModPrimeJensen

open MetaMathlibExt.ColoredPartitionsJensen

open PartsModCone PartsModMinor

noncomputable section

/-! ### The Cauchy formula, term by term -/

/- Orthogonality `∫_{−π}^{π} e^{ikθ} dθ = 2π [k = 0]` (`k ∈ ℤ`) via `integral_exp_mul_complex`. -/
private theorem integral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (-π)..π, cexp ((k : ℂ) * I * θ) = if k = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp; ring
  · have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
    rw [integral_exp_mul_complex hc]
    have : cexp ((k : ℂ) * I * ((π : ℝ) : ℂ)) = cexp ((k : ℂ) * I * ((-π : ℝ) : ℂ)) := by
      rw [show (k : ℂ) * I * ((π : ℝ) : ℂ) = (k : ℂ) * I * ((-π : ℝ) : ℂ) + (k : ℂ) * (2 * π * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [this, sub_self, zero_div]

theorem circ_term_eq (c : ℂ) (m n : ℕ) (y θ : ℝ) :
    c * cexp (-tauL y θ) ^ m * cexp (n * tauL y θ) =
      c * cexp (((n : ℂ) - m) * y) * cexp ((((n : ℤ) - m : ℤ) : ℂ) * I * θ) := by
  rw [← Complex.exp_nat_mul, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [tauL]; push_cast; ring

theorem norm_circ_term (c : ℂ) (m n : ℕ) (y θ : ℝ) :
    ‖c * cexp (-tauL y θ) ^ m * cexp (n * tauL y θ)‖
      = ‖c‖ * Real.exp (-y) ^ m * Real.exp (n * y) := by
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_exp]
  simp [tauL]

theorem continuous_circ_term (c : ℂ) (m n : ℕ) (y : ℝ) :
    Continuous fun θ : ℝ => c * cexp (-tauL y θ) ^ m * cexp (n * tauL y θ) := by
  have := continuous_tauL y
  fun_prop

/-- **Cauchy formula** for a power series absolutely summable on `|q| = e^{−y}`:
`a(n) = (2π)⁻¹ ∫_{−π}^{π} (∑ₘ a(m) e^{−mτ}) e^{nτ} dθ`, `τ = y + iθ`. -/
theorem coeff_eq_integral_tsum {a : ℕ
  → ℂ} {y : ℝ} (hs : Summable fun m => ‖a m‖ * Real.exp (-y) ^ m)
    (n : ℕ) :
    a n = (2 * π : ℂ)⁻¹ * ∫ θ in (-π)..π,
      ∑' m, a m * cexp (-tauL y θ) ^ m * cexp (n * tauL y θ) := by
  set F : ℕ → ℝ → ℂ := fun m θ => a m * cexp (-tauL y θ) ^ m * cexp (n * tauL y θ) with hF
  have hsum : HasSum (fun m => ∫ θ in (-π)..π, F m θ) (∫ θ in (-π)..π, ∑' m, F m θ) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ => ‖a m‖ * Real.exp (-y) ^ m * Real.exp (n * y)) (fun m => ?_) (fun m => ?_) ?_ ?_ ?_
    · exact (continuous_circ_term _ m n y).aestronglyMeasurable
    · exact Eventually.of_forall fun θ _ => (norm_circ_term _ m n y θ).le
    · exact Eventually.of_forall fun θ _ => hs.mul_right _
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ => (Summable.of_norm ?_).hasSum
      exact (hs.mul_right (Real.exp (n * y))).congr fun m => (norm_circ_term _ m n y θ).symm
  have hval : ∀ m, ∫ θ in (-π)..π, F m θ =
      if m = n then 2 * π * a n else 0 := by
    intro m
    simp only [hF, circ_term_eq, intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    by_cases hm : m = n
    · subst hm; simp; ring
    · have : ((n : ℤ) - m) ≠ 0 := by omega
      simp [this, hm]
  have hsingle : HasSum (fun m => ∫ θ in (-π)..π, F m θ) (2 * π * a n) := by
    rw [funext hval]
    exact hasSum_ite_eq n _
  have huniq := hsum.unique hsingle
  rw [huniq]
  have : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  field_simp

/-! ### Taylor expansion of an analytic germ, and the major-arc expansion of `exp L` -/

/-- `Lp p a τ = ∑' k, lf ((p * k + a) * τ)`; for `0 < a < p` and `0 < τ.re`, `cexp (Lp p a τ)`
equals the generating function `∑' n, (bPM p a n : ℂ) * cexp (-τ) ^ n` (see `hasSum_bPM`). -/
def Lp (p a : ℕ) (τ : ℂ) : ℂ := ∑' k : ℕ, lf (((p * k + a : ℕ) : ℂ) * τ)

/-- `A = π²/(6p)`. -/
def pA (p : ℕ) : ℝ := π ^ 2 / (6 * p)

/-- `s₀ = 1/2 − a/p`. -/
def pS (p a : ℕ) : ℝ := 1 / 2 - a / p

theorem pA_pos {p : ℕ} (hp : 0 < p) : 0 < pA p := by
  have : (0 : ℝ) < p := by exact_mod_cast hp
  unfold pA; positivity

theorem pS_lt {p a : ℕ} (hp : 0 < p) (ha : 0 < a) : pS p a < 1 / 2 := by
  have : (0 : ℝ) < a / p := div_pos (by exact_mod_cast ha) (by exact_mod_cast hp)
  unfold pS; linarith

theorem neg_half_lt_pS {p a : ℕ} (hap : a < p) : -(1 / 2) < pS p a := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have : (a : ℝ) / p < 1 := by rw [div_lt_one hp]; exact_mod_cast hap
  unfold pS; linarith

/-- **Major-arc expansion.** For `p > 0`, `a > 0`, and `J : ℕ`, there exist `e : ℕ → ℂ` with
`e 0 ≠ 0`, `K : ℝ`, and `0 < δ ≤ 1` such that on the punctured cone `|τ.im| ≤ τ.re`, `0 < ‖τ‖ ≤ δ`:
`‖exp L(τ) − e^{A/τ} τ^{−s₀} ∑_{j ≤ J} e_j τ^j‖ ≤ K ‖e^{A/τ}‖ ‖τ^{−s₀}‖ ‖τ‖^{J+1}`. -/
theorem major_expansion {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (J : ℕ) :
    ∃ e : ℕ → ℂ, e 0 ≠ 0 ∧ ∃ K δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ τ : ℂ, |τ.im| ≤ τ.re → τ ≠ 0 → ‖τ‖ ≤ δ →
      ‖cexp (Lp p a τ) - cexp ((pA p : ℂ) / τ) * τ ^ (-(pS p a : ℂ)) *
          ∑ j ∈ Finset.range (J + 1), e j * τ ^ j‖ ≤
        K * (‖cexp ((pA p : ℂ) / τ)‖ * ‖τ ^ (-(pS p a : ℂ))‖) * ‖τ‖ ^ (J + 1) := by
  obtain ⟨c, C, hc⟩ := cone_expansion hp ha (J := J + 1) (by omega)
  set P : ℂ → ℂ := fun w => ∑ j ∈ Finset.range (J + 1), c j * w ^ j with hP
  have hdiff : Differentiable ℂ fun w => cexp (P w) := by
    simp only [hP]; fun_prop
  obtain ⟨e, he0, K1, δ1, hδ1, hT⟩ := analytic_taylor (hdiff.analyticAt 0) (J + 1)
  refine ⟨e, by rw [he0]; exact Complex.exp_ne_zero _, ?_⟩
  set B := ∑ j ∈ Finset.range (J + 1), ‖e j‖ + |K1| with hB
  refine ⟨|K1| + 2 * B * |C|, min (min δ1 1) (1 / (|C| + 1)), by positivity,
    (min_le_left _ _).trans (min_le_right _ _), fun τ hτ hτ0 hτδ => ?_⟩
  have hτ1 : ‖τ‖ ≤ 1 := hτδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτd1 : ‖τ‖ ≤ δ1 := hτδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτC : ‖τ‖ ≤ 1 / (|C| + 1) := hτδ.trans (min_le_right _ _)
  have hn0 := norm_nonneg τ
  have hpow : ‖τ‖ ^ (J + 1) ≤ ‖τ‖ := pow_le_of_le_one hn0 hτ1 (by omega)
  set R := Lp p a τ - (π : ℂ) ^ 2 / (6 * p * τ) - ((a : ℂ) / p - 1 / 2) * Complex.log τ - P τ
    with hR
  have hRb : ‖R‖ ≤ C * ‖τ‖ ^ (J + 1) := hc τ hτ hτ0
  have hR1 : ‖R‖ ≤ 1 := by
    refine hRb.trans ?_
    have h1 : C * ‖τ‖ ^ (J + 1) ≤ |C| * ‖τ‖ :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hpow (abs_nonneg C))
    have h2 : |C| * ‖τ‖ ≤ |C| * (1 / (|C| + 1)) := mul_le_mul_of_nonneg_left hτC (abs_nonneg C)
    have h3 : |C| * (1 / (|C| + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  -- the identity `exp L = e^{A/τ} τ^{−s₀} e^{P} e^{R}`
  have hAτ : ((pA p : ℝ) : ℂ) / τ = (π : ℂ) ^ 2 / (6 * p * τ) := by
    simp only [pA]; push_cast
    have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
  have hsc : -((pS p a : ℝ) : ℂ) = (a : ℂ) / p - 1 / 2 := by simp only [pS]; push_cast; ring
  have hid : cexp (Lp p a τ)
    = cexp ((pA p : ℂ) / τ) * τ ^ (-(pS p a : ℂ)) * (cexp (P τ) * cexp R) := by
    rw [cpow_def_of_ne_zero hτ0, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hAτ, hsc,
      hR]
    congr 1; ring
  rw [hid, ← mul_sub, norm_mul]
  set S := ∑ j ∈ Finset.range (J + 1), e j * τ ^ j with hS
  have hTτ := hT τ hτd1
  have hSb : ‖S‖ ≤ ∑ j ∈ Finset.range (J + 1), ‖e j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hn0 hτ1)
  have hgB : ‖cexp (P τ)‖ ≤ B := by
    have h1 : ‖cexp (P τ)‖ ≤ ‖S‖ + ‖cexp (P τ) - S‖ := by
      calc ‖cexp (P τ)‖ = ‖S + (cexp (P τ) - S)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have h2 : K1 * ‖τ‖ ^ (J + 1) ≤ |K1| :=
      (mul_le_mul_of_nonneg_right (le_abs_self K1) (by positivity)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hn0 hτ1))
    rw [hB]; linarith
  have hE : ‖cexp R - 1‖ ≤ 2 * ‖R‖ := Complex.norm_exp_sub_one_le hR1
  have hmain : ‖cexp (P τ) * cexp R - S‖ ≤ (|K1| + 2 * B * |C|) * ‖τ‖ ^ (J + 1) := by
    have hsplit : cexp (P τ) * cexp R - S = (cexp (P τ) - S) + cexp (P τ) * (cexp R - 1) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    have hq : ‖cexp (P τ)‖ * ‖cexp R - 1‖ ≤ B * (2 * (|C| * ‖τ‖ ^ (J + 1))) := by
      refine mul_le_mul hgB (hE.trans ?_) (norm_nonneg _) hB0
      have := (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ ‖τ‖ ^ (J + 1)))
      linarith
    have hK1 : K1 * ‖τ‖ ^ (J + 1) ≤ |K1| * ‖τ‖ ^ (J + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self K1) (by positivity)
    nlinarith
  calc ‖cexp ((pA p : ℂ) / τ) * τ ^ (-(pS p a : ℂ))‖ * ‖cexp (P τ) * cexp R - S‖
      ≤ ‖cexp ((pA p : ℂ) / τ) * τ ^ (-(pS p a : ℂ))‖ * ((|K1| + 2 * B * |C|) * ‖τ‖ ^ (J + 1)) :=
        mul_le_mul_of_nonneg_left hmain (norm_nonneg _)
    _ = _ := by rw [norm_mul]; ring

/-! ### The real axis: `exp L(y) > 0`, hence `e₀ > 0` -/

/-- `bPM p a n` counts the partitions `π` of `n` in which each part `i` satisfies `i % p = a`
(equivalent to `i ≡ a [MOD p]` for `a < p`). -/
def bPM (p a n : ℕ) : ℕ := (Nat.Partition.restricted n (fun i => i % p = a)).card

theorem hasSum_bPM {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (hap : a < p) {τ : ℂ} (hτ : 0 < τ.re) :
    HasSum (fun n => (bPM p a n : ℂ) * cexp (-τ) ^ n) (cexp (Lp p a τ)) :=
  hasSum_partsMod hp ha hap hτ

theorem bPM_real_term (p a n : ℕ) (y : ℝ) :
    (bPM p a n : ℂ) * cexp (-(y : ℂ)) ^ n = ((bPM p a n * Real.exp (-y) ^ n : ℝ) : ℂ) := by
  push_cast; rfl

theorem hasSum_bPM_real {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (hap : a < p) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n => ((bPM p a n * Real.exp (-y) ^ n : ℝ) : ℂ)) (cexp (Lp p a y)) := by
  have h := hasSum_bPM hp ha hap (τ := (y : ℂ)) (by simpa using hy)
  exact h.congr_fun fun n => (bPM_real_term p a n y).symm

theorem summable_bPM {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (hap : a < p) {y : ℝ} (hy : 0 < y) :
    Summable fun m => ‖(bPM p a m : ℂ)‖ * Real.exp (-y) ^ m := by
  have h := (Complex.hasSum_re (hasSum_bPM_real hp ha hap hy)).summable
  simp only [Complex.ofReal_re] at h
  exact h.congr fun m => by rw [Complex.norm_natCast]

theorem exp_Lp_real {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (hap : a < p) {y : ℝ} (hy : 0 < y) :
    (cexp (Lp p a y)).im = 0 ∧ 0 < (cexp (Lp p a y)).re := by
  have h := hasSum_bPM_real hp ha hap hy
  have him := Complex.hasSum_im h
  have hre := Complex.hasSum_re h
  simp only [Complex.ofReal_im, Complex.ofReal_re] at him hre
  have him0 : (cexp (Lp p a y)).im = 0 := (hasSum_zero.unique him).symm
  refine ⟨him0, ?_⟩
  have hnn : 0 ≤ (cexp (Lp p a y)).re := hasSum_le (fun n => by positivity) hasSum_zero hre
  rcases hnn.lt_or_eq with h | h
  · exact h
  · exfalso
    apply Complex.exp_ne_zero (Lp p a y)
    apply Complex.ext <;> simp [him0, ← h]

/-- For `N > 0` and `δ > 0`, if every `y ∈ (0, δ)` admits a real nonnegative `X` within `K y^N` of
`∑_{j<N} e_j y^j`, then `e₀` is real and `≥ 0`. -/
theorem e0_re_im {e : ℕ → ℂ} {N : ℕ} {K δ : ℝ} (hδ : 0 < δ) (hN : 0 < N)
    (h : ∀ y : ℝ, 0 < y → y < δ → ∃ X : ℂ, X.im = 0 ∧ 0 ≤ X.re ∧
      ‖X - ∑ j ∈ Finset.range N, e j * (y : ℂ) ^ j‖ ≤ K * y ^ N) :
    (e 0).im = 0 ∧ 0 ≤ (e 0).re := by
  set S : ℝ → ℂ := fun y => ∑ j ∈ Finset.range N, e j * (y : ℂ) ^ j with hS
  have hS0 : S 0 = e 0 := by
    simp only [hS, Complex.ofReal_zero]
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [zero_pow hj])
      (fun h => absurd (Finset.mem_range.2 hN) h)]
    simp
  have hcont : Continuous S := by simp only [hS]; fun_prop
  have hlim : Tendsto S (𝓝[>] 0) (𝓝 (e 0)) := hS0 ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hK : Tendsto (fun y : ℝ => K * y ^ N) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun y : ℝ => K * y ^ N) (𝓝 0) (𝓝 (K * 0 ^ N)) :=
      ((continuous_pow N).const_mul K).tendsto 0
    rw [zero_pow hN.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  constructor
  · have h1 : Tendsto (fun y => |(S y).im|) (𝓝[>] 0) (𝓝 |(e 0).im|) :=
      (continuous_abs.tendsto _).comp ((Complex.continuous_im.tendsto _).comp hlim)
    have h2 : |(e 0).im| ≤ 0 := le_of_tendsto_of_tendsto h1 hK (hev.mono fun y hy => by
      obtain ⟨X, hX, -, hb⟩ := h y hy.1 hy.2
      calc |(S y).im| = |(X - S y).im| := by simp [hX]
        _ ≤ ‖X - S y‖ := Complex.abs_im_le_norm _
        _ ≤ _ := hb)
    exact abs_nonpos_iff.1 h2
  · have h1 : Tendsto (fun y => (S y).re + K * y ^ N) (𝓝[>] 0) (𝓝 ((e 0).re + 0)) :=
      ((Complex.continuous_re.tendsto _).comp hlim).add hK
    rw [add_zero] at h1
    refine ge_of_tendsto h1 (hev.mono fun y hy => ?_)
    obtain ⟨X, -, hX, hb⟩ := h y hy.1 hy.2
    have := (Complex.re_le_norm (X - S y)).trans hb
    simp only [Complex.sub_re] at this
    change 0 ≤ (S y).re + K * y ^ N
    linarith

/-- **Major-arc expansion with `Re e₀ > 0`.** For `0 < a < p` and `J : ℕ`, refines
`major_expansion` (on the punctured cone `|τ.im| ≤ τ.re`, `0 < ‖τ‖ ≤ δ`, with `0 < δ ≤ 1`) to
obtain `0 < (e 0).re` (using reality and positivity of `exp L(y)` on `(0, δ)`). -/
theorem major_expansion_pos {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (hap : a < p) (J : ℕ) :
    ∃ e : ℕ → ℂ, 0 < (e 0).re ∧ ∃ K δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ τ : ℂ, |τ.im| ≤ τ.re → τ ≠ 0
      → ‖τ‖ ≤ δ →
      ‖cexp (Lp p a τ) - cexp ((pA p : ℂ) / τ) * τ ^ (-(pS p a : ℂ)) *
          ∑ j ∈ Finset.range (J + 1), e j * τ ^ j‖ ≤
        K * (‖cexp ((pA p : ℂ) / τ)‖ * ‖τ ^ (-(pS p a : ℂ))‖) * ‖τ‖ ^ (J + 1) := by
  obtain ⟨e, he0, K, δ, hδ, hδ1, hb⟩ := major_expansion hp ha J
  refine ⟨e, ?_, K, δ, hδ, hδ1, hb⟩
  have key := e0_re_im (N := J + 1) (K := K) hδ (by omega) (fun y hy hyδ => by
    set d := Real.exp (pA p / y) * y ^ (-(pS p a)) with hd
    have hd0 : 0 < d := by positivity
    have hD : cexp ((pA p : ℂ) / (y : ℂ)) * (y : ℂ) ^ (-(pS p a : ℂ)) = (d : ℂ) := by
      rw [hd, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_cpow hy.le]
      push_cast; ring
    have hN : ‖cexp ((pA p : ℂ) / (y : ℂ))‖ * ‖(y : ℂ) ^ (-(pS p a : ℂ))‖ = d := by
      rw [← norm_mul, hD, Complex.norm_real, Real.norm_of_nonneg hd0.le]
    obtain ⟨him, hre⟩ := exp_Lp_real hp ha hap hy
    refine ⟨cexp (Lp p a y) / d, by simp [Complex.div_ofReal_im, him], by
      rw [Complex.div_ofReal_re]; positivity, ?_⟩
    have hb' := hb (y : ℂ) (by simp [hy.le]) (by exact_mod_cast hy.ne')
      (by rw [Complex.norm_real, Real.norm_of_nonneg hy.le]; linarith)
    rw [hD, hN, Complex.norm_real, Real.norm_of_nonneg hy.le] at hb'
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    rw [show cexp (Lp p a y) / d - ∑ j ∈ Finset.range (J + 1), e j * (y : ℂ) ^ j =
        (cexp (Lp p a y) - d * ∑ j ∈ Finset.range (J + 1), e j * (y : ℂ) ^ j) / d by field_simp,
      norm_div, Complex.norm_real, Real.norm_of_nonneg hd0.le, div_le_iff₀ hd0]
    linarith)
  rcases key.2.lt_or_eq with h | h
  · exact h
  · exfalso; apply he0; apply Complex.ext <;> simp [key.1, ← h]

/-! ### The circle integrand, the two arcs -/

/-- The circle integrand `θ ↦ F(e^{−τ}) e^{nτ}`, `τ = y + iθ`, written as the power series. -/
def circP (p a n : ℕ) (y θ : ℝ) : ℂ :=
  ∑' m, (bPM p a m : ℂ) * cexp (-tauL y θ) ^ m * cexp (n * tauL y θ)

theorem bPM_eq_integral {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (hap : a < p) {y : ℝ} (hy : 0
  < y) (n : ℕ) :
    (bPM p a n : ℂ) = (2 * π : ℂ)⁻¹ * ∫ θ in (-π)..π, circP p a n y θ :=
  coeff_eq_integral_tsum (summable_bPM hp ha hap hy) n

theorem circP_eq {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (hap : a < p) {y : ℝ} (hy : 0
  < y) (n : ℕ) (θ : ℝ) :
    circP p a n y θ = cexp (Lp p a (tauL y θ)) * cexp (n * tauL y θ) :=
  ((hasSum_bPM hp ha hap (τ := tauL y θ) (by simpa using hy)).mul_right _).tsum_eq

theorem continuous_circP {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (hap : a < p) {y : ℝ} (hy : 0
  < y) (n : ℕ) :
    Continuous (circP p a n y) :=
  continuous_tsum (fun m => continuous_circ_term _ m n y)
    ((summable_bPM hp ha hap hy).mul_right (Real.exp (n
      * y))) (fun m θ => (norm_circ_term _ m n y θ).le)

/-- For `y > 0` (so `τ = tauL y θ ≠ 0`), `e^{A/τ} τ^{−s} τ^j e^{nτ} = vInt A n y (s − j) θ`. -/
theorem vInt_eq (A s : ℝ) (n j : ℕ) {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    cexp ((A : ℂ) / tauL y θ) * tauL y θ ^ (-(s : ℂ)) * tauL y θ ^ j * cexp (n * tauL y θ) =
      vInt A n y (s - j) θ := by
  have h0 := tauL_ne_zero hy θ
  rw [vInt, Complex.exp_add, ← cpow_natCast, mul_assoc (cexp _), ← cpow_add _ _ h0]
  push_cast
  ring_nf

/-- **Major arc, pointwise.** Given `0 < a < p` and the major-arc expansion `hb` (with constants
`e, K, δ, J`), for `0 < y`, `√2 y ≤ δ`, and `|θ| ≤ y`:
`‖circP − ∑_j e_j vInt(s₀ − j)‖ ≤ |K| e^{A/y + ny} (√2 y)^{J+1−s₀}`. -/
theorem pm_major_pt {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (hap : a < p) {e : ℕ → ℂ} {K δ : ℝ} (J : ℕ)
    (hb : ∀ τ : ℂ, |τ.im| ≤ τ.re → τ ≠ 0 → ‖τ‖ ≤ δ →
      ‖cexp (Lp p a τ) - cexp ((pA p : ℂ) / τ) * τ ^ (-(pS p a : ℂ)) *
          ∑ j ∈ Finset.range (J + 1), e j * τ ^ j‖ ≤
        K * (‖cexp ((pA p : ℂ) / τ)‖ * ‖τ ^ (-(pS p a : ℂ))‖) * ‖τ‖ ^ (J + 1))
    (n : ℕ) {y θ : ℝ} (hy : 0 < y) (hyδ : √2 * y ≤ δ) (hθ : |θ| ≤ y) :
    ‖circP p a n y θ - ∑ j ∈ Finset.range (J + 1), e j * vInt (pA p) n y (pS p a - j) θ‖ ≤
      |K| * Real.exp (pA p / y + n * y) * (√2 * y) ^ ((J + 1 : ℝ) - pS p a) := by
  set τ := tauL y θ with hτ
  have hτ0 : τ ≠ 0 := tauL_ne_zero hy θ
  have hcone : |τ.im| ≤ τ.re := by simpa [hτ] using hθ
  have hτn : ‖τ‖ ≤ √2 * y := norm_tauL_le hy hθ
  have hτpos : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have hb' := hb τ hcone hτ0 (hτn.trans hyδ)
  have hid : circP p a n y θ - ∑ j ∈ Finset.range (J + 1), e j * vInt (pA p) n y (pS p a - j) θ =
      cexp (n * τ) * (cexp (Lp p a τ) - cexp ((pA p : ℂ) / τ) * τ ^ (-(pS p a : ℂ)) *
        ∑ j ∈ Finset.range (J + 1), e j * τ ^ j) := by
    rw [circP_eq hp ha hap hy, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← vInt_eq _ _ n j hy θ]; ring
  rw [hid, norm_mul]
  have hn : ‖cexp (n * τ)‖ = Real.exp (n * y) := by rw [Complex.norm_exp]; simp [hτ, tauL]
  have hA : ‖cexp ((pA p : ℂ) / τ)‖ ≤ Real.exp (pA p / y) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((re_div_tauL_le _ hy θ).trans (le_of_eq ?_))
    rw [abs_of_pos (pA_pos hp)]
  have hs : ‖τ ^ (-(pS p a : ℂ))‖ = ‖τ‖ ^ (-(pS p a)) := norm_tauL_cpow y θ _
  have hpow : ‖τ‖ ^ (-(pS p a)) * ‖τ‖ ^ (J + 1) ≤ (√2 * y) ^ ((J + 1 : ℝ) - pS p a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hτpos]
    have : 0 ≤ -pS p a + ((J + 1 : ℕ) : ℝ) := by
      have := pS_lt hp ha; push_cast; linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
    calc ‖τ‖ ^ (-pS p a + ((J + 1 : ℕ) : ℝ)) ≤ (√2 * y) ^ (-pS p a + ((J + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow hτpos.le hτn this
      _ = _ := by push_cast; ring_nf
  have hK : K * (‖cexp ((pA p : ℂ) / τ)‖ * ‖τ ^ (-(pS p a : ℂ))‖) * ‖τ‖ ^ (J + 1) ≤
      |K| * Real.exp (pA p / y) * (√2 * y) ^ ((J + 1 : ℝ) - pS p a) := by
    rw [hs]
    have h1 : K * (‖cexp ((pA p : ℂ) / τ)‖ * ‖τ‖ ^ (-(pS p a))) * ‖τ‖ ^ (J + 1) ≤
        |K| * (‖cexp ((pA p : ℂ) / τ)‖ * (‖τ‖ ^ (-(pS p a)) * ‖τ‖ ^ (J + 1))) := by
      rw [show K * (‖cexp ((pA p : ℂ) / τ)‖ * ‖τ‖ ^ (-(pS p a))) * ‖τ‖ ^ (J + 1) =
        K * (‖cexp ((pA p : ℂ) / τ)‖ * (‖τ‖ ^ (-(pS p a)) * ‖τ‖ ^ (J + 1))) by ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    refine h1.trans ?_
    rw [mul_assoc]
    gcongr
  calc ‖cexp (n * τ)‖ * ‖cexp (Lp p a τ) - cexp ((pA p : ℂ) / τ) * τ ^ (-(pS p a : ℂ)) *
        ∑ j ∈ Finset.range (J + 1), e j * τ ^ j‖
      ≤ Real.exp (n * y) * (|K| * Real.exp (pA p / y) * (√2 * y) ^ ((J + 1 : ℝ) - pS p a)) := by
        rw [hn]; gcongr; exact hb'.trans hK
    _ = |K| * Real.exp (pA p / y + n * y) * (√2 * y) ^ ((J + 1 : ℝ) - pS p a) := by
        rw [Real.exp_add]; ring

/-- Given `δ ≤ 1` and the major-arc expansion `hb` (with constants `e, K, δ, J`), for `0 < y ≤ δ`:
`‖exp L(y)‖ ≤ (∑_{j ≤ J} ‖e_j‖ + |K|) e^{A/y} y^{−s₀}`. -/
theorem pm_real_pt {p a : ℕ} {e : ℕ → ℂ} {K δ : ℝ} (J : ℕ) (hδ1 : δ ≤ 1)
    (hb : ∀ τ : ℂ, |τ.im| ≤ τ.re → τ ≠ 0 → ‖τ‖ ≤ δ →
      ‖cexp (Lp p a τ) - cexp ((pA p : ℂ) / τ) * τ ^ (-(pS p a : ℂ)) *
          ∑ j ∈ Finset.range (J + 1), e j * τ ^ j‖ ≤
        K * (‖cexp ((pA p : ℂ) / τ)‖ * ‖τ ^ (-(pS p a : ℂ))‖) * ‖τ‖ ^ (J + 1))
    {y : ℝ} (hy : 0 < y) (hyδ : y ≤ δ) :
    ‖cexp (Lp p a y)‖
      ≤ (∑ j ∈ Finset.range (J + 1), ‖e j‖ + |K|) * Real.exp (pA p / y) * y ^ (-(pS p a)) := by
  set d := Real.exp (pA p / y) * y ^ (-(pS p a)) with hd
  have hd0 : 0 < d := by positivity
  have hD : cexp ((pA p : ℂ) / (y : ℂ)) * (y : ℂ) ^ (-(pS p a : ℂ)) = (d : ℂ) := by
    rw [hd, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_cpow hy.le]
    push_cast; ring
  have hN : ‖cexp ((pA p : ℂ) / (y : ℂ))‖ * ‖(y : ℂ) ^ (-(pS p a : ℂ))‖ = d := by
    rw [← norm_mul, hD, Complex.norm_real, Real.norm_of_nonneg hd0.le]
  have hy1 : y ≤ 1 := hyδ.trans hδ1
  have hb' := hb (y : ℂ) (by simp [hy.le]) (by exact_mod_cast hy.ne')
    (by rw [Complex.norm_real, Real.norm_of_nonneg hy.le]; exact hyδ)
  rw [hD, hN, Complex.norm_real, Real.norm_of_nonneg hy.le] at hb'
  set S := ∑ j ∈ Finset.range (J + 1), e j * (y : ℂ) ^ j
  have hSb : ‖S‖ ≤ ∑ j ∈ Finset.range (J + 1), ‖e j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy.le]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hy.le hy1)
  have hKy : K * d * y ^ (J + 1) ≤ |K| * d := by
    calc K * d * y ^ (J + 1) ≤ |K| * d * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self K) hd0.le) (pow_le_one₀ hy.le hy1)
            (by positivity) (by positivity)
      _ = |K| * d := mul_one _
  calc ‖cexp (Lp p a y)‖ = ‖(d : ℂ) * S + (cexp (Lp p a y) - d * S)‖ := by ring_nf
    _ ≤ ‖(d : ℂ) * S‖ + ‖cexp (Lp p a y) - d * S‖ := norm_add_le _ _
    _ ≤ d * ∑ j ∈ Finset.range (J + 1), ‖e j‖ + |K| * d := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd0.le]
        have := mul_le_mul_of_nonneg_left hSb hd0.le
        linarith
    _ = _ := by rw [hd]; ring

/-! ### The absolute bound -/

/-- The polynomial factor of `norm_iArc_sub_sSer_le` descending `j + 2` steps from `s₀ + 2`. -/
def pPoly (s y : ℝ) (j : ℕ) : ℝ :=
  y ^ (1 - (s + 2)) / (s + 2 - 1) + y ^ (-(s + 2)) / (s + 2) +
    ((j + 2 : ℕ) : ℝ) * ((√2 * y) ^ (-(s + 2)) + (√2 * y) ^ (-(s - j)))

theorem iArc_sub_sSer_pm {p a : ℕ} (hap : a < p) {n : ℕ} {y : ℝ} (hy : 0 < y) {J : ℕ}
    (hn : (J : ℝ) + 3 + pA p ≤ n) {j : ℕ} (hj : j ≤ J) :
    ‖iArc (pA p) n y (pS p a - j) - sSer (pA p) n (pS p a - j)‖ ≤
      Real.exp (pA p / (2 * y) + n * y) / π * pPoly (pS p a) y j := by
  have hp : 0 < p := by omega
  have hs := neg_half_lt_pS hap
  have hs2 : pS p a ≤ 1 / 2 := by
    have : (0 : ℝ) ≤ a / p := by positivity
    unfold pS; linarith
  have hJ : (j : ℝ) ≤ J := by exact_mod_cast hj
  have hA := (pA_pos hp).le
  have hm1 : (1 : ℝ) ≤ n := by have := Nat.cast_nonneg (α := ℝ) J; linarith
  have h := norm_iArc_sub_sSer_le (A := pA p) (m := n) (y := y) (s₀ := pS p a + 2) (j + 2) hA hy hm1
    (by linarith) (fun t h1 h2 => by
      have h1' : pS p a - j ≤ t := by
        have : pS p a + 2 - ((j + 2 : ℕ) : ℝ) = pS p a - j := by push_cast; ring
        linarith
      have : |t| ≤ J + 3 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith)
  rw [show pS p a + 2 - ((j + 2 : ℕ) : ℝ) = pS p a - j by push_cast; ring] at h
  exact h

/-- Minor arc, pointwise: given `0 < a < p`, `δ ≤ 1`, the major-arc expansion `hb` (with `e, K, δ,
J`), and the minor-arc saving `hc` (with constant `c`), for `0 < y ≤ δ`, `y ≤ 1/(2p)`, and
`y ≤ |θ| ≤ π`: `‖circP‖ ≤ (∑_{j ≤ J} ‖e_j‖ + |K|) e^{A/y + ny − c/y} y^{−s₀}`. -/
theorem pm_minor_pt {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (hap : a < p) {e : ℕ
  → ℂ} {K δ c : ℝ} (J : ℕ)
    (hδ1 : δ ≤ 1)
    (hb : ∀ τ : ℂ, |τ.im| ≤ τ.re → τ ≠ 0 → ‖τ‖ ≤ δ →
      ‖cexp (Lp p a τ) - cexp ((pA p : ℂ) / τ) * τ ^ (-(pS p a : ℂ)) *
          ∑ j ∈ Finset.range (J + 1), e j * τ ^ j‖ ≤
        K * (‖cexp ((pA p : ℂ) / τ)‖ * ‖τ ^ (-(pS p a : ℂ))‖) * ‖τ‖ ^ (J + 1))
    (hc : ∀ y θ : ℝ, 0 < y → y ≤ 1 / (2 * p) → y ≤ |θ| → |θ| ≤ π →
      ‖cexp (Lp p a ((y : ℂ) + θ * I))‖ ≤ ‖cexp (Lp p a y)‖ * Real.exp (-(c / y)))
    (n : ℕ) {y θ : ℝ} (hy : 0 < y) (hyδ : y ≤ δ) (hyp : y ≤ 1 / (2 * p)) (hθ1 : y ≤ |θ|) (hθ2 : |θ|
      ≤ π) :
    ‖circP p a n y θ‖ ≤ (∑ j ∈ Finset.range (J + 1), ‖e j‖ + |K|) *
      Real.exp (pA p / y + n * y - c / y) * y ^ (-(pS p a)) := by
  rw [circP_eq hp ha hap hy, norm_mul]
  have hn : ‖cexp (n * tauL y θ)‖ = Real.exp (n * y) := by rw [Complex.norm_exp]; simp [tauL]
  rw [hn]
  have h1 := hc y θ hy hyp hθ1 hθ2
  have h2 := pm_real_pt J hδ1 hb hy hyδ
  have hB : 0 ≤ ∑ j ∈ Finset.range (J + 1), ‖e j‖ + |K| := by positivity
  calc ‖cexp (Lp p a (tauL y θ))‖ * Real.exp (n * y)
      ≤ (‖cexp (Lp p a y)‖ * Real.exp (-(c / y))) * Real.exp (n * y) := by
        gcongr; exact h1
    _ ≤ ((∑ j ∈ Finset.range (J + 1), ‖e j‖ + |K|) * Real.exp (pA p / y) * y ^ (-(pS p a)) *
          Real.exp (-(c / y))) * Real.exp (n * y) := by gcongr
    _ = _ := by
        rw [show pA p / y + n * y - c / y = pA p / y + (-(c / y)) + n * y by ring, Real.exp_add,
          Real.exp_add]
        ring

/-- **The absolute bound.** Given `0 < a < p`, `δ ≤ 1`, the major-arc expansion `hb` (with
`e, K, δ, J`), and the minor-arc saving `hc` (with constant `c`), for `0 < y`, `√2 y ≤ δ`,
`y ≤ 1/(2p)`, and `n ≥ J + 3 + A`: `‖b(n) − ∑_{j ≤ J} e_j S(s₀ − j)‖ ≤` minor + major-error +
main-term-error. -/
theorem pm_abs_bound {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (hap : a < p) {e : ℕ
  → ℂ} {K δ c : ℝ} (J : ℕ)
    (hδ1 : δ ≤ 1)
    (hb : ∀ τ : ℂ, |τ.im| ≤ τ.re → τ ≠ 0 → ‖τ‖ ≤ δ →
      ‖cexp (Lp p a τ) - cexp ((pA p : ℂ) / τ) * τ ^ (-(pS p a : ℂ)) *
          ∑ j ∈ Finset.range (J + 1), e j * τ ^ j‖ ≤
        K * (‖cexp ((pA p : ℂ) / τ)‖ * ‖τ ^ (-(pS p a : ℂ))‖) * ‖τ‖ ^ (J + 1))
    (hc : ∀ y θ : ℝ, 0 < y → y ≤ 1 / (2 * p) → y ≤ |θ| → |θ| ≤ π →
      ‖cexp (Lp p a ((y : ℂ) + θ * I))‖ ≤ ‖cexp (Lp p a y)‖ * Real.exp (-(c / y)))
    {n : ℕ} {y : ℝ} (hy : 0 < y) (hyδ : √2 * y ≤ δ) (hyp : y ≤ 1 / (2 * p))
    (hn : (J : ℝ) + 3 + pA p ≤ n) :
    ‖(bPM p a n : ℂ) - ∑ j ∈ Finset.range (J + 1), e j * (sSer (pA p) n (pS p a - j) : ℂ)‖ ≤
      (∑ j ∈ Finset.range (J + 1), ‖e j‖ + |K|) * Real.exp (pA p / y
        + n * y - c / y) * y ^ (-(pS p a)) +
      π⁻¹ * y * (|K| * Real.exp (pA p / y + n * y) * (√2 * y) ^ ((J + 1 : ℝ) - pS p a)) +
      ∑ j ∈ Finset.range (J + 1), ‖e j‖ * (Real.exp (pA p / (2 * y)
        + n * y) / π * pPoly (pS p a) y j) := by
  have hπ := Real.pi_pos
  have hy1 : y ≤ √2 * y := le_mul_of_one_le_left hy.le (by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num))
  have hyδ' : y ≤ δ := hy1.trans hyδ
  have hpp : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hyπ : y ≤ π := by
    have : 1 / (2 * (p : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [Real.pi_gt_three]
  have hcont := continuous_circP hp ha hap hy n
  have hii : ∀ u v : ℝ, IntervalIntegrable (circP p a n y) volume u v := fun u v =>
    hcont.intervalIntegrable u v
  set V : ℕ → ℂ := fun j => ∫ θ in (-y)..y, vInt (pA p) n y (pS p a - j) θ with hV
  have hvi : ∀ j : ℕ, IntervalIntegrable (vInt (pA p) n y (pS p a - j)) volume (-y) y := fun j =>
    (continuous_vInt _ _ hy _).intervalIntegrable _ _
  set I1 := ∫ θ in (-π)..(-y), circP p a n y θ with hI1
  set I3 := ∫ θ in y..π, circP p a n y θ with hI3
  set Err := ∫ θ in (-y)..y, (circP p a n y θ -
    ∑ j ∈ Finset.range (J + 1), e j * vInt (pA p) n y (pS p a - j) θ) with hErr
  have hsplit : ∫ θ in (-π)..π, circP p a n y θ =
      I1 + (Err + ∑ j ∈ Finset.range (J + 1), e j * V j) + I3 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii (-π) (-y)) (hii (-y) π),
      ← intervalIntegral.integral_add_adjacent_intervals (hii (-y) y) (hii y π)]
    have hsum : IntervalIntegrable (fun θ => ∑ j ∈ Finset.range (J + 1),
        e j * vInt (pA p) n y (pS p a - j) θ) volume (-y) y :=
      (continuous_finsetSum (Finset.range (J + 1)) fun j _ =>
        (continuous_vInt (pA p) n hy (pS p a - j)).const_smul (e j)).intervalIntegrable _ _ |>.congr
        (fun θ _ => by simp [smul_eq_mul])
    rw [hErr, intervalIntegral.integral_sub (hii _ _) hsum,
      intervalIntegral.integral_finsetSum fun j _ => (hvi j).const_mul _]
    simp only [intervalIntegral.integral_const_mul, hV]
    ring
  have hbn := bPM_eq_integral hp ha hap hy n
  rw [hsplit] at hbn
  have hiArc : ∀ j : ℕ, iArc (pA p) n y (pS p a - j) = (2 * π : ℂ)⁻¹ * V j := fun j => rfl
  have hid : (bPM p a n : ℂ) - ∑ j ∈ Finset.range (J + 1), e j * (sSer (pA p) n (pS p a - j) : ℂ) =
      (2 * π : ℂ)⁻¹ * I1 + (2 * π : ℂ)⁻¹ * I3 + (2 * π : ℂ)⁻¹ * Err +
        ∑ j ∈ Finset.range (J
          + 1), e j * (iArc (pA p) n y (pS p a - j) - sSer (pA p) n (pS p a - j)) := by
    simp only [hiArc, mul_sub, Finset.sum_sub_distrib]
    rw [hbn]
    have : ∑ j ∈ Finset.range (J + 1), e j * ((2 * π : ℂ)⁻¹ * V j) =
        (2 * π : ℂ)⁻¹ * ∑ j ∈ Finset.range (J + 1), e j * V j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  rw [hid]
  set Kmin := (∑ j ∈ Finset.range (J + 1), ‖e j‖ + |K|) * Real.exp (pA p / y + n * y - c / y) *
    y ^ (-(pS p a)) with hKmin
  set Kmaj := |K| * Real.exp (pA p / y + n * y) * (√2 * y) ^ ((J + 1 : ℝ) - pS p a) with hKmaj
  have hKmin0 : 0 ≤ Kmin := by positivity
  have hnorm2 : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv]; congr 1
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hI1b : ‖I1‖ ≤ Kmin * π := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := -y) (C := Kmin)
      (f := circP p a n y) (fun θ hθ => by
        rw [Set.uIoc_of_le (by linarith)] at hθ
        have h1 : y ≤ |θ| := by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2]
        have h2 : |θ| ≤ π := by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.1]
        exact pm_minor_pt hp ha hap J hδ1 hb hc n hy hyδ' hyp h1 h2)
    refine this.trans ?_
    rw [abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hKmin0
  have hI3b : ‖I3‖ ≤ Kmin * π := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := π) (C := Kmin)
      (f := circP p a n y) (fun θ hθ => by
        rw [Set.uIoc_of_le hyπ] at hθ
        have h1 : y ≤ |θ| := by rw [abs_of_pos (by linarith [hθ.1])]; exact hθ.1.le
        have h2 : |θ| ≤ π := by rw [abs_of_pos (by linarith [hθ.1])]; exact hθ.2
        exact pm_minor_pt hp ha hap J hδ1 hb hc n hy hyδ' hyp h1 h2)
    refine this.trans ?_
    rw [abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hKmin0
  have hErrb : ‖Err‖ ≤ Kmaj * (2 * y) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -y) (b := y) (C := Kmaj)
      (fun θ hθ => by
        rw [Set.uIoc_of_le (by linarith)] at hθ
        exact pm_major_pt hp ha hap J hb n hy hyδ (abs_le.2 ⟨hθ.1.le, hθ.2⟩))
    refine this.trans (le_of_eq ?_)
    rw [show y - -y = 2 * y by ring, abs_of_pos (by linarith)]
  have hjs : ‖∑ j ∈ Finset.range (J
    + 1), e j * (iArc (pA p) n y (pS p a - j) - sSer (pA p) n (pS p a - j))‖ ≤
      ∑ j ∈ Finset.range (J + 1), ‖e j‖ * (Real.exp (pA p / (2 * y)
        + n * y) / π * pPoly (pS p a) y j) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (iArc_sub_sSer_pm hap hy hn (Nat.lt_succ_iff.1
      (Finset.mem_range.1 hj)))
      (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ?_ hjs
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [norm_mul, norm_mul, norm_mul, hnorm2]
  have e1 : (2 * π)⁻¹ * ‖I1‖ ≤ (2 * π)⁻¹ * (Kmin * π) :=
    mul_le_mul_of_nonneg_left hI1b (by positivity)
  have e3 : (2 * π)⁻¹ * ‖I3‖ ≤ (2 * π)⁻¹ * (Kmin * π) :=
    mul_le_mul_of_nonneg_left hI3b (by positivity)
  have e2 : (2 * π)⁻¹ * ‖Err‖ ≤ (2 * π)⁻¹ * (Kmaj * (2 * y)) :=
    mul_le_mul_of_nonneg_left hErrb (by positivity)
  have q1 : (2 * π)⁻¹ * (Kmin * π) + (2 * π)⁻¹ * (Kmin * π) = Kmin := by field_simp; ring
  have q2 : (2 * π)⁻¹ * (Kmaj * (2 * y)) = π⁻¹ * y * Kmaj := by field_simp
  linarith

/-! ### Size bookkeeping in `t = √n`, `y = √A / t` -/

theorem pPoly_le {s y : ℝ} (j : ℕ) (hy : 0 < y) (hy1 : √2 * y ≤ 1) (hs1 : -(1 / 2) < s) :
    pPoly s y j ≤ (1 / (s + 1) + 1 / (s + 2) + 2 * ((j + 2 : ℕ) : ℝ)) * y ^ (-(s + 2)) := by
  have h2 : (1 : ℝ) ≤ √2 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hyw : y ≤ √2 * y := le_mul_of_one_le_left hy.le h2
  have hw0 : 0 < √2 * y := by positivity
  have hy1' : y ≤ 1 := hyw.trans hy1
  have hneg : -(s + 2) < 0 := by linarith
  have e1 : y ^ (1 - (s + 2)) ≤ y ^ (-(s + 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hy hy1' (by linarith)
  have e2 : (√2 * y) ^ (-(s + 2)) ≤ y ^ (-(s + 2)) :=
    (Real.rpow_le_rpow_iff_of_neg hw0 hy hneg).2 hyw
  have e3 : (√2 * y) ^ (-(s - j)) ≤ (√2 * y) ^ (-(s + 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hw0 hy1 (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hY : 0 ≤ y ^ (-(s + 2)) := by positivity
  have hs1' : 0 < s + 2 - 1 := by linarith
  have hs2' : 0 < s + 2 := by linarith
  unfold pPoly
  have f1 : y ^ (1 - (s + 2)) / (s + 2 - 1) ≤ 1 / (s + 1) * y ^ (-(s + 2)) := by
    rw [show s + 2 - 1 = s + 1 by ring, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left e1 (by rw [show s + 2 - 1 = s + 1 by ring] at hs1'; positivity)
  have f2 : y ^ (-(s + 2)) / (s + 2) = 1 / (s + 2) * y ^ (-(s + 2)) := by ring
  have f3 : ((j + 2 : ℕ) : ℝ) * ((√2 * y) ^ (-(s + 2)) + (√2 * y) ^ (-(s - j))) ≤
      2 * ((j + 2 : ℕ) : ℝ) * y ^ (-(s + 2)) := by
    have : (√2 * y) ^ (-(s + 2)) + (√2 * y) ^ (-(s - j)) ≤ 2 * y ^ (-(s + 2)) := by linarith
    calc _ ≤ ((j + 2 : ℕ) : ℝ) * (2 * y ^ (-(s + 2))) :=
      mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  rw [f2]
  nlinarith

/- For `γ > 0` and `ε > 0`, `t^k e^{−γt} ≤ ε` eventually (from
`tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero`). -/
private theorem ev_rpow_exp (k : ℝ) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, t ^ k * Real.exp (-(γ * t)) ≤ ε := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k γ hγ
  filter_upwards [h.eventually (ge_mem_nhds hε)] with t ht
  simpa [neg_mul] using ht

/- Specialization of `Real.div_rpow` and `Real.rpow_neg`. -/
private theorem div_rpow_eq {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) (β : ℝ) :
    (u / t) ^ β = u ^ β * t ^ (-β) := by
  rw [Real.div_rpow hu ht.le, Real.rpow_neg ht.le, div_eq_mul_inv]

/-- The three terms of `pm_abs_bound` at `y = κ/t`, `n = t²`, `κ = √A`, each `≤ const ·
t^{−(J+2−s₀)} e^{2κt}`
(given `t^{J+2} e^{−(c/κ)t} ≤ 1` and `t^{J+4} e^{−(κ/2)t} ≤ 1`). -/
theorem pm_t_pt {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (hap : a < p) {e : ℕ → ℂ} {K δ c : ℝ} (J : ℕ)
    (hδ1 : δ ≤ 1)
    (hb : ∀ τ : ℂ, |τ.im| ≤ τ.re → τ ≠ 0 → ‖τ‖ ≤ δ →
      ‖cexp (Lp p a τ) - cexp ((pA p : ℂ) / τ) * τ ^ (-(pS p a : ℂ)) *
          ∑ j ∈ Finset.range (J + 1), e j * τ ^ j‖ ≤
        K * (‖cexp ((pA p : ℂ) / τ)‖ * ‖τ ^ (-(pS p a : ℂ))‖) * ‖τ‖ ^ (J + 1))
    (hc : ∀ y θ : ℝ, 0 < y → y ≤ 1 / (2 * p) → y ≤ |θ| → |θ| ≤ π →
      ‖cexp (Lp p a ((y : ℂ) + θ * I))‖ ≤ ‖cexp (Lp p a y)‖ * Real.exp (-(c / y)))
    {n : ℕ} {t : ℝ} (ht : 0 < t) (hnt : (n : ℝ) = t ^ 2)
    (hyδ : √2 * (√(pA p) / t) ≤ δ) (hyp : √(pA p) / t ≤ 1 / (2 * p)) (hy1 : √2 * (√(pA p) / t) ≤ 1)
    (hn : (J : ℝ) + 3 + pA p ≤ n)
    (h3 : t ^ ((J : ℝ) + 2) * Real.exp (-(c / √(pA p) * t)) ≤ 1)
    (h1 : t ^ ((J : ℝ) + 4) * Real.exp (-(√(pA p) / 2 * t)) ≤ 1) :
    ‖(bPM p a n : ℂ) - ∑ j ∈ Finset.range (J + 1), e j * (sSer (pA p) n (pS p a - j) : ℂ)‖ ≤
      ((∑ j ∈ Finset.range (J + 1), ‖e j‖ + |K|) * √(pA p) ^ (-(pS p a)) +
        π⁻¹ * √(pA p) * |K| * (√2 * √(pA p)) ^ ((J + 1 : ℝ) - pS p a) +
        (∑ j ∈ Finset.range (J + 1), ‖e j‖ * (1 / (pS p a + 1) + 1 / (pS p a + 2) + 2 * ((j
          + 2 : ℕ) : ℝ))) *
          √(pA p) ^ (-(pS p a + 2)) / π) *
      (t ^ (-((J : ℝ) + 2 - pS p a)) * Real.exp (2 * √(pA p) * t)) := by
  set A := pA p with hAdef
  set κ := √A with hκ
  set s := pS p a with hsdef
  have hA : 0 < A := pA_pos hp
  have hκ0 : 0 < κ := Real.sqrt_pos.2 hA
  have hAκ : A = κ ^ 2 := (Real.sq_sqrt hA.le).symm
  have hπ := Real.pi_pos
  set y := κ / t with hydef
  have hy : 0 < y := div_pos hκ0 ht
  have hs1 : -(1 / 2) < s := neg_half_lt_pS hap
  have habs := pm_abs_bound hp ha hap J hδ1 hb hc hy hyδ hyp hn
  set G := t ^ (-((J : ℝ) + 2 - s)) * Real.exp (2 * κ * t) with hG
  have hG0 : 0 ≤ G := by positivity
  have i1 : A / y + n * y = 2 * κ * t := by rw [hAκ, hnt, hydef]; field_simp; ring
  have i2 : A / (2 * y) + n * y = 2 * κ * t + -(κ / 2 * t) := by
    rw [hAκ, hnt, hydef]; field_simp; ring
  have i3 : A / y + n * y - c / y = 2 * κ * t + -(c / κ * t) := by
    rw [i1, hydef]; field_simp; ring
  have hyr : ∀ β : ℝ, y ^ β = κ ^ β * t ^ (-β) := fun β => div_rpow_eq hκ0.le ht β
  -- term 3 (minor arcs)
  set B := ∑ j ∈ Finset.range (J + 1), ‖e j‖ + |K| with hB
  have hB0 : 0 ≤ B := by positivity
  have hT3 : B * Real.exp (A / y + n * y - c / y) * y ^ (-s) ≤ B * κ ^ (-s) * G := by
    rw [i3, Real.exp_add, hyr, neg_neg]
    have ht' : t ^ s = t ^ ((J : ℝ) + 2) * t ^ (-((J : ℝ) + 2 - s)) := by
      rw [← Real.rpow_add ht]; ring_nf
    rw [ht', hG]
    have hk : 0 ≤ B * κ ^ (-s) * (t ^ (-((J : ℝ) + 2 - s)) * Real.exp (2 * κ * t)) := by positivity
    calc B * (Real.exp (2 * κ * t) * Real.exp (-(c / κ * t))) *
          (κ ^ (-s) * (t ^ ((J : ℝ) + 2) * t ^ (-((J : ℝ) + 2 - s))))
        = B * κ ^ (-s) * (t ^ (-((J : ℝ) + 2 - s)) * Real.exp (2 * κ * t)) *
            (t ^ ((J : ℝ) + 2) * Real.exp (-(c / κ * t))) := by ring
      _ ≤ B * κ ^ (-s) * (t ^ (-((J : ℝ) + 2 - s)) * Real.exp (2 * κ * t)) * 1 :=
          mul_le_mul_of_nonneg_left h3 hk
      _ = _ := mul_one _
  -- term 2 (major-arc error)
  have hT2 : π⁻¹ * y * (|K| * Real.exp (A / y + n * y) * (√2 * y) ^ ((J + 1 : ℝ) - s)) =
      π⁻¹ * κ * |K| * (√2 * κ) ^ ((J + 1 : ℝ) - s) * G := by
    rw [i1, show √2 * y
      = (√2 * κ) / t by rw [hydef]; ring, div_rpow_eq (by positivity) ht, hG, hydef]
    have : t ^ (-((J : ℝ) + 2 - s)) = t⁻¹ * t ^ (-((J + 1 : ℝ) - s)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; ring_nf
    rw [this, div_eq_mul_inv]; ring
  -- term 1 (major arc, line vs. arc)
  set P := ∑ j ∈ Finset.range (J + 1), ‖e j‖ * (1 / (s + 1) + 1 / (s + 2) + 2 * ((j + 2 : ℕ) : ℝ))
    with hP
  have hT1 : ∑ j ∈ Finset.range (J + 1), ‖e j‖ * (Real.exp (A / (2 * y)
    + n * y) / π * pPoly s y j) ≤
      P * κ ^ (-(s + 2)) / π * G := by
    have hE0 : 0 ≤ Real.exp (A / (2 * y) + n * y) / π := by positivity
    calc ∑ j ∈ Finset.range (J + 1), ‖e j‖ * (Real.exp (A / (2 * y) + n * y) / π * pPoly s y j)
        ≤ ∑ j ∈ Finset.range (J + 1), ‖e j‖ * (Real.exp (A / (2 * y) + n * y) / π *
            ((1 / (s + 1) + 1 / (s + 2) + 2 * ((j + 2 : ℕ) : ℝ)) * y ^ (-(s + 2)))) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pPoly_le j hy hy1 hs1) hE0) (norm_nonneg _)
      _ = P * (Real.exp (A / (2 * y) + n * y) / π * y ^ (-(s + 2))) := by
          rw [hP, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ P * κ ^ (-(s + 2)) / π * G := by
          rw [i2, Real.exp_add, hyr, neg_neg, hG]
          have ht' : t ^ (s + 2) = t ^ ((J : ℝ) + 4) * t ^ (-((J : ℝ) + 2 - s)) := by
            rw [← Real.rpow_add ht]; ring_nf
          rw [ht']
          have hs1' : 0 < s + 1 := by rw [hsdef]; linarith
          have hP0 : 0 ≤ P := by
            rw [hP]; exact Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _)
              (add_nonneg (add_nonneg (div_nonneg zero_le_one hs1'.le)
                (div_nonneg zero_le_one (by linarith))) (by positivity))
          have hk : 0 ≤ P * κ ^ (-(s + 2)) / π * (t ^ (-((J : ℝ)
            + 2 - s)) * Real.exp (2 * κ * t)) := by
            positivity
          calc P * (Real.exp (2 * κ * t) * Real.exp (-(κ / 2 * t)) / π *
                (κ ^ (-(s + 2)) * (t ^ ((J : ℝ) + 4) * t ^ (-((J : ℝ) + 2 - s)))))
              = P * κ ^ (-(s + 2)) / π * (t ^ (-((J : ℝ) + 2 - s)) * Real.exp (2 * κ * t)) *
                  (t ^ ((J : ℝ) + 4) * Real.exp (-(κ / 2 * t))) := by ring
            _ ≤ P * κ ^ (-(s + 2)) / π * (t ^ (-((J : ℝ) + 2 - s)) * Real.exp (2 * κ * t)) * 1 :=
                mul_le_mul_of_nonneg_left h1 hk
            _ = _ := mul_one _
  refine habs.trans ?_
  rw [hT2]
  have := add_le_add (add_le_add hT3 (le_refl (π⁻¹ * κ * |K| * (√2 * κ) ^ ((J
    + 1 : ℝ) - s) * G))) hT1
  refine this.trans (le_of_eq ?_)
  ring

/-! ### Lower bound for the main term -/

/-- For `A > 0` and any real `s`, there exist real `ν` and `L > 0` such that eventually
`bT s (A * x) ≥ L * √x ^ ν * e^{2√A √x}`. -/
theorem bT_lower {A : ℝ} (hA : 0 < A) (s : ℝ) :
    ∃ ν L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, L * √x ^ ν * Real.exp (2 * √A * √x) ≤ bT s (A * x) := by
  obtain ⟨α, cc, c', R, hα, hR, hev⟩ := logModel hA s
  have hsmall : ∀ᶠ x in atTop, |R x| ≤ 1 := (hR 0).eventually_abs_le (by norm_num) one_pos
  have hκ : 0 < 2 * √A := by positivity
  refine ⟨2 * cc - (α + 1), Real.exp (-1) / (α + 1) * (2 * √A) ^ (-(α
    + 1)) * Real.exp c' * Real.exp (-1),
    by positivity, ?_⟩
  filter_upwards [hev, hsmall, eventually_bT_pos hA s,
    (Real.tendsto_sqrt_atTop.const_mul_atTop hκ).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with x hx hRx hpos hz hx0
  set z := 2 * √A * √x with hzdef
  have hsx : 0 < √x := Real.sqrt_pos.2 hx0
  have hT := hpos.1
  have hbT : bT s (A * x) = besselInt α z * √x ^ (2 * cc) * Real.exp c' * Real.exp (R x) := by
    rw [← Real.exp_log hT, hx, besselModel, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_log (besselInt_pos hα _)]
    have : Real.exp (cc * Real.log x) = √x ^ (2 * cc) := by
      rw [Real.rpow_mul hsx.le, show (√x) ^ (2 : ℝ) = x by rw [Real.rpow_two, Real.sq_sqrt hx0.le],
        Real.rpow_def_of_pos hx0, mul_comm]
    rw [this]
  have hB := le_besselInt hα hz
  have hz0 : 0 < z := by linarith
  have hzr : z⁻¹ ^ (α + 1) = (2 * √A) ^ (-(α + 1)) * √x ^ (-(α + 1)) := by
    rw [Real.inv_rpow hz0.le, ← Real.rpow_neg hz0.le, hzdef, Real.mul_rpow hκ.le hsx.le]
  rw [hzr] at hB
  have hRe : Real.exp (-1) ≤ Real.exp (R x) := Real.exp_le_exp.2 (by linarith [neg_abs_le (R x)])
  have hxs : √x ^ (2 * cc - (α + 1)) = √x ^ (-(α + 1)) * √x ^ (2 * cc) := by
    rw [← Real.rpow_add hsx]; ring_nf
  rw [hbT, hxs, show Real.exp (z - 1) = Real.exp z * Real.exp (-1) by rw [← Real.exp_add]; ring_nf]
    at *
  have h1 : 0 ≤ √x ^ (2 * cc) * Real.exp c' := by positivity
  calc Real.exp (-1) / (α + 1) * (2 * √A) ^ (-(α + 1)) * Real.exp c' * Real.exp (-1) *
        (√x ^ (-(α + 1)) * √x ^ (2 * cc)) * Real.exp z
      = (Real.exp z * Real.exp (-1) * ((2 * √A) ^ (-(α + 1)) * √x ^ (-(α + 1)) / (α + 1))) *
          (√x ^ (2 * cc) * Real.exp c') * Real.exp (-1) := by ring
    _ ≤ besselInt α z * (√x ^ (2 * cc) * Real.exp c') * Real.exp (R x) := by
        have := besselInt_pos hα z
        gcongr
    _ = _ := by ring

/-- Given `A > 0`, `q 0 > 0`, and an eventual lower bound `bT s₀ (A x) ≥ L (√x)^ν e^{2√A √x}`,
eventually `partsMain A s₀ q J x ≥ (q 0 * L / 2) * (√x)^{ν + 2(s₀−1)} * e^{2√A √x}`. -/
theorem partsMain_lower {A : ℝ} (hA : 0 < A) {s₀ ν L : ℝ}
    (hlow : ∀ᶠ x : ℝ in atTop, L * √x ^ ν * Real.exp (2 * √A * √x) ≤ bT s₀ (A * x))
    (q : ℕ → ℝ) (hq : 0 < q 0) (J : ℕ) :
    ∀ᶠ x : ℝ in atTop, q 0 * L / 2 * √x ^ (ν + 2 * (s₀ - 1)) * Real.exp (2 * √A * √x) ≤
      partsMain A s₀ q J x := by
  set S : ℝ → ℝ := fun x => ∑ j ∈ Finset.range J, q (j + 1) / q 0 * qRatio A s₀ (j + 1) x with hS
  have hSin : InS (-(1 / 2)) 0 S :=
    InS.sum_range (fun j => ((inS_qRatio hA s₀ (j + 1) 0).const_mul _).mono (by
      push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])) J
  have hsmall : ∀ᶠ x in atTop, |S x| ≤ 1 / 2 := hSin.eventually_abs_le (by norm_num) (by norm_num)
  filter_upwards [hsmall, hlow, eventually_bT_shift_pos hA s₀ 0, eventually_gt_atTop 0]
    with x hs hl hT hx
  simp only [Nat.cast_zero, sub_zero] at hT
  rw [partsMain_eq hx q hq.ne' J hT.ne']
  have hsx : 0 < √x := Real.sqrt_pos.2 hx
  have hxr : x ^ (s₀ - 1) = √x ^ (2 * (s₀ - 1)) := by
    rw [Real.rpow_mul hsx.le, show (√x) ^ (2 : ℝ) = x by rw [Real.rpow_two, Real.sq_sqrt hx.le]]
  have h1 : 1 / 2 ≤ 1 + S x := by linarith [neg_abs_le (S x)]
  have hpow : √x ^ (ν + 2 * (s₀ - 1)) = √x ^ ν * √x ^ (2 * (s₀ - 1)) := Real.rpow_add hsx _ _
  rw [hpow, hxr]
  have hp0 : 0 < √x ^ (2 * (s₀ - 1)) := by positivity
  calc q 0 * L / 2 * (√x ^ ν * √x ^ (2 * (s₀ - 1))) * Real.exp (2 * √A * √x)
      = q 0 * √x ^ (2 * (s₀ - 1)) * (L * √x ^ ν * Real.exp (2 * √A * √x)) * (1 / 2) := by ring
    _ ≤ q 0 * √x ^ (2 * (s₀ - 1)) * bT s₀ (A * x) * (1 + S x) := by
        gcongr
    _ = _ := by simp only [hS]

/-! ### The rung's statement -/

/-- `Re (∑ e_j S_j) = ∑ Re(e_j) S_j = partsMain` with `q_j = Re e_j`. -/
theorem re_sum_sSer (A s₀ : ℝ) (e : ℕ → ℂ) (J : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.range (J + 1), e j * (sSer A x (s₀ - j) : ℂ)).re =
      partsMain A s₀ (fun j => (e j).re) J x := by
  rw [Complex.re_sum, partsMain]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_mul_ofReal, sSer]; ring

/-- Thresholds for `y = κ/t`. -/
theorem y_conds {κ δ t : ℝ} {p : ℕ} (hκ : 0 < κ) (hδ : 0 < δ) (hp : 0 < p)
    (ht : 1 + √2 * κ / δ + 2 * p * κ + √2 * κ ≤ t) :
    0 < t ∧ √2 * (κ / t) ≤ δ ∧ κ / t ≤ 1 / (2 * p) ∧ √2 * (κ / t) ≤ 1 := by
  have h2 : 0 ≤ √2 * κ / δ := by positivity
  have h3 : (0 : ℝ) ≤ 2 * p * κ := by positivity
  have h4 : 0 ≤ √2 * κ := by positivity
  have ht0 : 0 < t := by linarith
  refine ⟨ht0, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ ht0]
    have : √2 * κ / δ ≤ t := by linarith
    rw [div_le_iff₀ hδ] at this; linarith
  · rw [div_le_div_iff₀ ht0 (by positivity)]; linarith
  · rw [← mul_div_assoc, div_le_iff₀ ht0]; linarith

/-- **R7-5, the circle method for partitions into parts `≡ a (mod p)`** (`p` prime, `1 ≤ a < p`).
With `A = π²/(6p)`, `s₀ = 1/2 − a/p`: there is `c₀` such that for every `J` there are real `q_j`
with `q₀ > 0`
and `C` with, for all large `n`, `b(n) = M_J(n) (1 + ρ(n))`, `|ρ(n)| ≤ C n^{c₀ − J/2}`, where
`M_J = partsMain A s₀ q J` is the model `∑_{j ≤ J} q_j n^{s₀−j−1} bT(s₀ − j, A n)`.

Source: derived here following the circle-method asymptotic of
[J. Bal, F. Haraldson, J. Males and I. Thompson, *Jensen Polynomials Associated with Wright's
Circle Method: Hyperbolicity and Turán Inequalities* (§4, pp. 13–15)][bal2025jensen]. -/
theorem partsMod_asymp {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hap : a < p) :
    ∃ c₀ : ℝ, ∀ J : ℕ, ∃ q : ℕ → ℝ, 0 < q 0 ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ ρ : ℝ,
      |ρ| ≤ C * (n : ℝ) ^ (c₀ - J / 2) ∧
        (bPM p a n : ℝ) = partsMain (pA p) (pS p a) q J n * (1 + ρ) := by
  have hp0 : 0 < p := hp.pos
  have ha0 : 0 < a := ha
  set A := pA p with hAdef
  set s := pS p a with hsdef
  have hA : 0 < A := pA_pos hp0
  set κ := √A with hκdef
  have hκ : 0 < κ := Real.sqrt_pos.2 hA
  obtain ⟨ν, L, hL, hlow⟩ := bT_lower hA s
  refine ⟨(-(2 - s) - (ν + 2 * (s - 1))) / 2, fun J => ?_⟩
  obtain ⟨e, he0, K, δ, hδ, hδ1, hb⟩ := major_expansion_pos hp0 ha0 hap J
  obtain ⟨c, hc, hcb⟩ := minorArc_partsMod_prime hp ha hap
  set q : ℕ → ℝ := fun j => (e j).re with hq
  have hMlow := partsMain_lower hA hlow q he0 J
  set L' := q 0 * L / 2 with hL'
  have hL'0 : 0 < L' := by rw [hL']; have : 0 < q 0 := he0; positivity
  set Cst := (∑ j ∈ Finset.range (J + 1), ‖e j‖ + |K|) * κ ^ (-s) +
        π⁻¹ * κ * |K| * (√2 * κ) ^ ((J + 1 : ℝ) - s) +
        (∑ j ∈ Finset.range (J + 1), ‖e j‖ * (1 / (s + 1) + 1 / (s + 2) + 2 * ((j + 2 : ℕ) : ℝ))) *
          κ ^ (-(s + 2)) / π with hCst
  refine ⟨q, he0, Cst / L', ?_⟩
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hMlow,
    hsq.eventually (ev_rpow_exp ((J : ℝ) + 2) (div_pos hc hκ) one_pos),
    hsq.eventually (ev_rpow_exp ((J : ℝ) + 4) (half_pos hκ) one_pos),
    hsq.eventually (eventually_ge_atTop (1 + √2 * κ / δ + 2 * p * κ + √2 * κ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((J : ℝ) + 3 + A))]
    with n hM h3 h1 hT hn
  set t := √(n : ℝ) with htdef
  obtain ⟨ht, hyδ, hyp, hy1⟩ := y_conds hκ hδ hp0 hT
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnt : (n : ℝ) = t ^ 2 := (Real.sq_sqrt hn0).symm
  have hbd := pm_t_pt hp0 ha0 hap J hδ1 hb hcb ht hnt hyδ hyp hy1 hn h3 h1
  rw [← hCst] at hbd
  set G := t ^ (-((J : ℝ) + 2 - s)) * Real.exp (2 * κ * t) with hG
  set M := partsMain A s q J n with hMdef
  have hlowM : L' * t ^ (ν + 2 * (s - 1)) * Real.exp (2 * κ * t) ≤ M := hM
  have hlow0 : 0 < L' * t ^ (ν + 2 * (s - 1)) * Real.exp (2 * κ * t) := by positivity
  have hM0 : 0 < M := hlow0.trans_le hlowM
  have hdiff : |(bPM p a n : ℝ) - M| ≤ Cst * G := by
    have hre : ((bPM p a n : ℂ) - ∑ j ∈ Finset.range (J + 1), e j * (sSer A n (s - j) : ℂ)).re =
        (bPM p a n : ℝ) - M := by
      rw [Complex.sub_re, re_sum_sSer, Complex.natCast_re]
    rw [← hre]
    exact (Complex.abs_re_le_norm _).trans hbd
  have hCG : 0 ≤ Cst * G := (abs_nonneg _).trans hdiff
  refine ⟨((bPM p a n : ℝ) - M) / M, ?_, by field_simp; ring⟩
  rw [abs_div, abs_of_pos hM0]
  calc |(bPM p a n : ℝ) - M| / M ≤ Cst * G / M := div_le_div_of_nonneg_right hdiff hM0.le
    _ ≤ Cst * G / (L' * t ^ (ν + 2 * (s - 1)) * Real.exp (2 * κ * t)) :=
        div_le_div_of_nonneg_left hCG hlow0 hlowM
    _ = Cst / L' * t ^ (-((J : ℝ) + 2 - s) - (ν + 2 * (s - 1))) := by
        rw [hG, Real.rpow_sub ht]
        have : Real.exp (2 * κ * t) ≠ 0 := (Real.exp_pos _).ne'
        have : t ^ (ν + 2 * (s - 1)) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
        field_simp
    _ = Cst / L' * (n : ℝ) ^ ((-(2 - s) - (ν + 2 * (s - 1))) / 2 - J / 2) := by
        rw [htdef, Real.sqrt_eq_rpow, ← Real.rpow_mul hn0]
        congr 2; ring

end

end MetaMathlibExt.PartitionsModPrimeJensen
