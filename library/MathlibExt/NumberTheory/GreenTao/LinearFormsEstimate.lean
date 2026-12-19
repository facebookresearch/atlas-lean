/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GreenTao.EulerProductEstimate
public import MathlibExt.NumberTheory.GreenTao.SmoothCutoffFourier
public import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The linear forms estimate for the Goldston–Yıldırım majorant

This file proves the linear forms estimate (Conlon–Fox–Zhao, Proposition 8.3) for the smoothed
truncated divisor sums `Λ_{χ, R}` of Tao (2006), the key analytic input in the construction of a
pseudorandom majorant for the `W`-tricked primes in the Green–Tao theorem.

## Main definitions

* `smoothDivisorSum R n`: the smoothed truncated divisor sum
  `Λ_{χ, R}(n) = log R * ∑_{1 ≤ d ≤ R, d ∣ n} μ(d) χ(log d / log R)`.

## Main results

* `smoothDivisorSum_of_prime`: `Λ_{χ, R}(p) = log R` for every prime `p > R`, when `1 < R`.
* `linear_forms_estimate`: for a system of `m` pairwise non-proportional integer linear forms in
  `t` variables, the average over any box with side lengths at least `R ^ (10 m + 1)` of
  `∏_j φ(W) / (W c_χ log R) * Λ_{χ, R}(W L_j(x) + b_j) ^ 2` is `1 + o(1)`, uniformly in shifts
  `b_j` coprime to `W = primorial w`, as `w → ∞` and then `R → ∞`. The forms must be nonzero
  and pairwise non-proportional (`NoProportionalForms`).

## Proof outline

Following Section 9 of Conlon–Fox–Zhao, expanding the squares writes the box average as a sum over
tuples `d` of divisors weighted by `μ(d_k) χ(log d_k / log R)`; the proportion of the box on which
the divisibility conditions hold is replaced by the local density `ρ(d)`
(`abs_box_divisibility_sub_localDensity_le`). Each cutoff is then replaced by its truncated Fourier
integral (`chi_truncated_fourier_approx`, with the error controlled by
`sum_sqfree_localDensity_rpow_le`), the sum over `d` is exchanged with the integral over the
frequencies, the Euler product asymptotic (`euler_product_dirichlet_asymptotic`) evaluates the
resulting Dirichlet series, and the remaining double integrals tend to `c_χ`
(`double_integral_chiFourier_truncated_tendsto`).

## References

* T. Tao, *The Gaussian primes contain arbitrarily shaped constellations*, J. Anal. Math. 99
  (2006).
* D. Conlon, J. Fox, Y. Zhao, *The Green–Tao theorem: an exposition*, EMS Surv. Math. Sci. 1
  (2014), 257–291, arXiv:1403.2957v2, Definition 8.2, Proposition 8.3 and Section 9.
-/

namespace MathlibExt.NumberTheory.GreenTao

open Finset Filter MeasureTheory Topology

@[expose] public section

/-- The smoothed truncated divisor sum
`Λ_{χ, R}(n) = log R * ∑_{1 ≤ d ≤ ⌊R⌋, d ∣ n} μ(d) χ(log d / log R)`
(Tao 2006; Conlon–Fox–Zhao, Definition 8.2). -/
public noncomputable def smoothDivisorSum (R : ℝ) (n : ℤ) : ℝ :=
  Real.log R * ∑ d ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun d : ℕ => (d : ℤ) ∣ n),
    (ArithmeticFunction.moebius d : ℝ) * chi (Real.log (d : ℝ) / Real.log R)

/-- If `1 < R`, `p` is prime and `R < p`, then the only divisor `d ≤ R` of `p` is `d = 1`, so
`Λ_{χ, R}(p) = log R`. -/
public theorem smoothDivisorSum_of_prime {R : ℝ} (hR : 1 < R) {p : ℕ}
    (hp : p.Prime) (hpR : R < (p : ℝ)) :
    smoothDivisorSum R (p : ℤ) = Real.log R := by
  have h1 : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by exact_mod_cast hR.le)
  have hfilter : (Finset.Icc 1 ⌊R⌋₊).filter (fun d : ℕ => (d : ℤ) ∣ (p : ℤ)) = {1} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, Int.natCast_dvd_natCast]
    constructor
    · rintro ⟨⟨-, hdR⟩, hdp⟩
      rcases hp.eq_one_or_self_of_dvd d hdp with h | h
      · exact h
      · exfalso
        have : (d : ℝ) ≤ R := (Nat.cast_le.mpr hdR).trans (Nat.floor_le (by linarith))
        rw [h] at this
        linarith
    · rintro rfl
      exact ⟨⟨le_rfl, h1⟩, one_dvd p⟩
  rw [smoothDivisorSum, hfilter, Finset.sum_singleton]
  simp [chi_zero]

/-! ### The frequency weight and the double-integral kernel -/

/-- The frequency weight `1 - 2π i ξ`. -/
private noncomputable def zW (ξ : ℝ) : ℂ := (1 : ℂ) - 2 * ↑Real.pi * Complex.I * (ξ : ℂ)

private theorem zParam_eq (R ξ : ℝ) : zParam R ξ = zW ξ / (Real.log R : ℂ) := rfl

private theorem zW_re (ξ : ℝ) : (zW ξ).re = 1 := by simp [zW]

private theorem continuous_zW : Continuous zW := by
  unfold zW
  fun_prop

private theorem norm_zW_le (ξ : ℝ) : ‖zW ξ‖ ≤ 1 + 2 * Real.pi * |ξ| := by
  unfold zW
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

private theorem two_le_norm_zW_add (ξ ξ' : ℝ) : 2 ≤ ‖zW ξ + zW ξ'‖ := by
  calc (2 : ℝ) = |(zW ξ + zW ξ').re| := by
        rw [Complex.add_re, zW_re, zW_re]
        norm_num
    _ ≤ _ := Complex.abs_re_le_norm _

private theorem zW_add_ne_zero (ξ ξ' : ℝ) : zW ξ + zW ξ' ≠ 0 := by
  intro h
  have := two_le_norm_zW_add ξ ξ'
  rw [h, norm_zero] at this
  norm_num at this

/-- The integrand of `double_integral_chiFourier_eq_cChi`. -/
private noncomputable def kern2 (ξ ξ' : ℝ) : ℂ :=
  (((1 : ℂ) - 2 * ↑Real.pi * Complex.I * (ξ : ℂ)) *
    ((1 : ℂ) - 2 * ↑Real.pi * Complex.I * (ξ' : ℂ)) /
    ((2 : ℂ) - 2 * ↑Real.pi * Complex.I * ((ξ : ℂ) + (ξ' : ℂ)))) *
    chiFourier ξ * chiFourier ξ'

private theorem kern2_eq (ξ ξ' : ℝ) :
    kern2 ξ ξ' = zW ξ * zW ξ' / (zW ξ + zW ξ') * chiFourier ξ * chiFourier ξ' := by
  have hden : (2 : ℂ) - 2 * ↑Real.pi * Complex.I * ((ξ : ℂ) + (ξ' : ℂ)) = zW ξ + zW ξ' := by
    unfold zW
    ring
  unfold kern2
  rw [hden]
  rfl

private theorem integrable_normW : Integrable (fun ξ : ℝ => ‖zW ξ‖ * ‖chiFourier ξ‖) := by
  have h1 : Integrable (fun ξ : ℝ => |ξ| ^ 1 * ‖chiFourier ξ‖) :=
    integrable_pow_mul_norm_chiFourier 1
  have hw : Integrable (fun ξ : ℝ => (1 + 2 * Real.pi * |ξ|) * ‖chiFourier ξ‖) := by
    refine (integrable_chiFourier.norm.add (h1.const_mul (2 * Real.pi))).congr
      (ae_of_all _ fun ξ => ?_)
    simp only [Pi.add_apply, pow_one]
    ring
  refine hw.mono' (continuous_zW.norm.mul continuous_chiFourier.norm).aestronglyMeasurable
    (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (norm_zW_le ξ) (norm_nonneg _)

private theorem continuous_kern2 : Continuous (fun p : ℝ × ℝ => kern2 p.1 p.2) := by
  simp_rw [kern2_eq]
  exact ((((continuous_zW.comp continuous_fst).mul (continuous_zW.comp continuous_snd)).div
    ((continuous_zW.comp continuous_fst).add (continuous_zW.comp continuous_snd))
    (fun p => zW_add_ne_zero p.1 p.2)).mul (continuous_chiFourier.comp continuous_fst)).mul
    (continuous_chiFourier.comp continuous_snd)

private theorem norm_kern2_le (ξ ξ' : ℝ) :
    ‖kern2 ξ ξ'‖ ≤ (‖zW ξ‖ * ‖chiFourier ξ‖) * (‖zW ξ'‖ * ‖chiFourier ξ'‖) := by
  rw [kern2_eq, norm_mul, norm_mul, norm_div, norm_mul]
  have h2 := two_le_norm_zW_add ξ ξ'
  have h1 : ‖zW ξ‖ * ‖zW ξ'‖ / ‖zW ξ + zW ξ'‖ ≤ ‖zW ξ‖ * ‖zW ξ'‖ :=
    div_le_self (by positivity) (by linarith)
  calc ‖zW ξ‖ * ‖zW ξ'‖ / ‖zW ξ + zW ξ'‖ * ‖chiFourier ξ‖ * ‖chiFourier ξ'‖
      ≤ ‖zW ξ‖ * ‖zW ξ'‖ * ‖chiFourier ξ‖ * ‖chiFourier ξ'‖ := by gcongr
    _ = _ := by ring

private theorem integrable_kern2 :
    Integrable (fun p : ℝ × ℝ => kern2 p.1 p.2) ((volume : Measure ℝ).prod volume) :=
  (integrable_normW.mul_prod integrable_normW).mono' continuous_kern2.aestronglyMeasurable
    (ae_of_all _ fun p => norm_kern2_le p.1 p.2)

/-! ### Finite products -/

private theorem prod_pairs {m : ℕ} {M : Type*} [CommMonoid M] (h : Fin m × Bool → M) :
    ∏ k, h k = ∏ j, (h (j, false) * h (j, true)) := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.prod_bool, mul_comm]

/-- Telescoping bound for the difference of two products. -/
private theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a c : ι → ℂ) (u : ι → ℝ)
    {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hu : ∀ i ∈ s, 0 ≤ u i)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ M * u i) (hc : ∀ i ∈ s, ‖c i‖ ≤ M * u i)
    (hac : ∀ i ∈ s, ‖a i - c i‖ ≤ δ * u i) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, c i‖ ≤ s.card * δ * M ^ s.card * ∏ i ∈ s, u i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hmem : ∀ i ∈ s, i ∈ insert j s := fun i hi => Finset.mem_insert_of_mem hi
    have hjs : j ∈ insert j s := Finset.mem_insert_self j s
    have ih' := ih (fun i hi => hu i (hmem i hi)) (fun i hi => ha i (hmem i hi))
      (fun i hi => hc i (hmem i hi)) (fun i hi => hac i (hmem i hi))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj,
      Finset.card_insert_of_notMem hj]
    have hcs : ‖∏ i ∈ s, c i‖ ≤ M ^ s.card * ∏ i ∈ s, u i := by
      rw [norm_prod]
      calc ∏ i ∈ s, ‖c i‖ ≤ ∏ i ∈ s, (M * u i) :=
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i hi => hc i (hmem i hi))
        _ = M ^ s.card * ∏ i ∈ s, u i := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    have huj := hu j hjs
    have hus : 0 ≤ ∏ i ∈ s, u i := Finset.prod_nonneg fun i hi => hu i (hmem i hi)
    have hM0 : 0 ≤ M := by linarith
    have e : a j * ∏ i ∈ s, a i - c j * ∏ i ∈ s, c i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, c i) + (a j - c j) * ∏ i ∈ s, c i := by ring
    rw [e]
    have hX : 0 ≤ δ * u j * M ^ s.card * ∏ i ∈ s, u i := by positivity
    have key : 0 ≤ (δ * u j * M ^ s.card * ∏ i ∈ s, u i) * (M - 1) :=
      mul_nonneg hX (sub_nonneg.2 hM)
    calc ‖a j * (∏ i ∈ s, a i - ∏ i ∈ s, c i) + (a j - c j) * ∏ i ∈ s, c i‖
        ≤ ‖a j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, c i‖ + ‖a j - c j‖ * ‖∏ i ∈ s, c i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ (M * u j) * (s.card * δ * M ^ s.card * ∏ i ∈ s, u i) +
          (δ * u j) * (M ^ s.card * ∏ i ∈ s, u i) := by
          gcongr
          · exact ha j hjs
          · exact hac j hjs
      _ ≤ ((s.card + 1 : ℕ) : ℝ) * δ * M ^ (s.card + 1) * (u j * ∏ i ∈ s, u i) := by
          push_cast
          rw [pow_succ]
          nlinarith [key]

/-! ### Expanding the squares and the box-to-local-density step -/

/-- The weight `μ(n) χ(log n / log R)` of the smoothed divisor sum. -/
private noncomputable def aChi (R : ℝ) (n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n : ℝ) * chi (Real.log (n : ℝ) / Real.log R)

private theorem abs_moebius_le_one' (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

private theorem norm_moebius_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact abs_moebius_le_one' n

private theorem abs_aChi_le_one (R : ℝ) (n : ℕ) : |aChi R n| ≤ 1 := by
  unfold aChi
  rw [abs_mul]
  have h2 : |chi (Real.log (n : ℝ) / Real.log R)| ≤ 1 := by
    rw [abs_of_nonneg (chi_nonneg _)]
    exact chi_le_one _
  calc _ ≤ 1 * 1 := mul_le_mul (abs_moebius_le_one' n) h2 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private theorem smoothDivisorSum_eq (R : ℝ) (n : ℤ) :
    smoothDivisorSum R n =
      Real.log R * ∑ d ∈ Finset.Icc 1 ⌊R⌋₊, if (d : ℤ) ∣ n then aChi R d else 0 := by
  rw [smoothDivisorSum, Finset.sum_filter]
  rfl

/-- Expanding the squares in the box average (Conlon–Fox–Zhao, Eq. (28)). -/
private theorem sum_prod_smoothDivisorSum_eq {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ)
    (b : Fin m → ℤ) (R κ : ℝ) (B : Finset (Fin t → ℤ)) :
    ∑ x ∈ B, ∏ j : Fin m, (κ * (smoothDivisorSum R (thetaForm W L b j x)) ^ 2) =
      (κ * Real.log R ^ 2) ^ m *
        ∑ d ∈ Fintype.piFinset (fun _ : Fin m × Bool => Finset.Icc 1 ⌊R⌋₊),
          (∏ k, aChi R (d k)) *
            ((B.filter fun x => ∀ k : Fin m × Bool, (d k : ℤ) ∣ thetaForm W L b k.1 x).card :
              ℝ) := by
  classical
  have hx : ∀ x : Fin t → ℤ,
      ∏ j : Fin m, (κ * (smoothDivisorSum R (thetaForm W L b j x)) ^ 2) =
        (κ * Real.log R ^ 2) ^ m *
          ∑ d ∈ Fintype.piFinset (fun _ : Fin m × Bool => Finset.Icc 1 ⌊R⌋₊),
            if (∀ k : Fin m × Bool, (d k : ℤ) ∣ thetaForm W L b k.1 x) then
              ∏ k, aChi R (d k) else 0 := by
    intro x
    set Sx : Fin m × Bool → ℝ := fun k =>
      ∑ n ∈ Finset.Icc 1 ⌊R⌋₊, if (n : ℤ) ∣ thetaForm W L b k.1 x then aChi R n else 0
      with hSx
    have h1 : ∀ j : Fin m, κ * (smoothDivisorSum R (thetaForm W L b j x)) ^ 2 =
        κ * Real.log R ^ 2 * (Sx (j, false) * Sx (j, true)) := by
      intro j
      rw [smoothDivisorSum_eq]
      simp only [hSx]
      ring
    have h2 : ∑ d ∈ Fintype.piFinset (fun _ : Fin m × Bool => Finset.Icc 1 ⌊R⌋₊),
        (if (∀ k : Fin m × Bool, (d k : ℤ) ∣ thetaForm W L b k.1 x) then
          ∏ k, aChi R (d k) else 0) = ∏ k, Sx k := by
      simp only [hSx]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.prod_ite_zero]
      simp only [Finset.mem_univ, true_implies]
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, h2, prod_pairs]
  rw [Finset.sum_congr rfl fun x _ => hx x, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem card_box {t : ℕ} (a : Fin t → ℤ) (S : Fin t → ℕ) :
    ((Fintype.piFinset fun r : Fin t => Finset.Ico (a r) (a r + (S r : ℤ))).card : ℝ) =
      ∏ r, (S r : ℝ) := by
  rw [Fintype.card_piFinset]
  push_cast
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Int.card_Ico]
  simp

private theorem card_fin_prod_bool (m : ℕ) : Fintype.card (Fin m × Bool) = 2 * m := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Replacing box proportions by local densities (Conlon–Fox–Zhao, Eq. (28) to (29)). -/
private theorem abs_avg_sub_main_le {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ)
    (b : Fin m → ℤ) {R : ℝ} (hR : 1 ≤ R) (a : Fin t → ℤ) (S : Fin t → ℕ)
    (hS : ∀ r, R ^ (10 * m + 1) ≤ (S r : ℝ)) :
    |(∑ d ∈ Fintype.piFinset (fun _ : Fin m × Bool => Finset.Icc 1 ⌊R⌋₊),
        (∏ k, aChi R (d k)) *
          (((Fintype.piFinset fun r : Fin t => Finset.Ico (a r) (a r + (S r : ℤ))).filter
            fun x => ∀ k : Fin m × Bool, (d k : ℤ) ∣ thetaForm W L b k.1 x).card : ℝ)) /
        ((Fintype.piFinset fun r : Fin t => Finset.Ico (a r) (a r + (S r : ℤ))).card : ℝ) -
      ∑ d ∈ Fintype.piFinset (fun _ : Fin m × Bool => Finset.Icc 1 ⌊R⌋₊),
        (∏ k, aChi R (d k)) * localDensity W L b d| ≤ t / R ^ (6 * m + 1) := by
  classical
  have hR0 : 0 < R := by linarith
  have hN : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR0.le
  have hS1 : ∀ r, 1 ≤ S r := fun r => by
    have : (1 : ℝ) ≤ S r := le_trans (one_le_pow₀ hR) (hS r)
    exact_mod_cast this
  have hBc := card_box a S
  have hterm : ∀ d ∈ Fintype.piFinset (fun _ : Fin m × Bool => Finset.Icc 1 ⌊R⌋₊),
      |(∏ k, aChi R (d k)) *
          (((Fintype.piFinset fun r : Fin t => Finset.Ico (a r) (a r + (S r : ℤ))).filter
            fun x => ∀ k : Fin m × Bool, (d k : ℤ) ∣ thetaForm W L b k.1 x).card : ℝ) /
          ((Fintype.piFinset fun r : Fin t => Finset.Ico (a r) (a r + (S r : ℤ))).card : ℝ) -
        (∏ k, aChi R (d k)) * localDensity W L b d| ≤
        t * (R ^ (2 * m) / R ^ (10 * m + 1)) := by
    intro d hd
    have hd' : ∀ k, d k ∈ Finset.Icc 1 ⌊R⌋₊ := Fintype.mem_piFinset.1 hd
    have hd1 : ∀ k, 1 ≤ d k := fun k => (Finset.mem_Icc.1 (hd' k)).1
    have hlcm : ((Finset.univ.lcm d : ℕ) : ℝ) ≤ R ^ (2 * m) := by
      have hprod_pos : 0 < ∏ k, d k := Finset.prod_pos fun k _ => hd1 k
      have h1 : Finset.univ.lcm d ≤ ∏ k, d k :=
        Nat.le_of_dvd hprod_pos
          (Finset.lcm_dvd fun k _ => Finset.dvd_prod_of_mem d (Finset.mem_univ k))
      calc ((Finset.univ.lcm d : ℕ) : ℝ) ≤ ((∏ k, d k : ℕ) : ℝ) := by exact_mod_cast h1
        _ = ∏ k, (d k : ℝ) := by push_cast; rfl
        _ ≤ ∏ _k : Fin m × Bool, R := Finset.prod_le_prod₀ (fun k _ => by positivity)
            (fun k _ => (Nat.cast_le.2 (Finset.mem_Icc.1 (hd' k)).2).trans hN)
        _ = R ^ (2 * m) := by rw [Finset.prod_const, Finset.card_univ, card_fin_prod_bool]
    have hboxd := abs_box_divisibility_sub_localDensity_le W L b a S hS1 d hd1
    rw [← hBc] at hboxd
    have hsum : ∑ r : Fin t, (((Finset.univ.lcm d : ℕ) : ℝ) / (S r : ℝ)) ≤
        t * (R ^ (2 * m) / R ^ (10 * m + 1)) := by
      calc ∑ r : Fin t, (((Finset.univ.lcm d : ℕ) : ℝ) / (S r : ℝ))
          ≤ ∑ _r : Fin t, (R ^ (2 * m) / R ^ (10 * m + 1)) :=
            Finset.sum_le_sum fun r _ => div_le_div₀ (by positivity) hlcm (by positivity) (hS r)
        _ = t * (R ^ (2 * m) / R ^ (10 * m + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hprod : |∏ k, aChi R (d k)| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun k _ => abs_nonneg _) (fun k _ => abs_aChi_le_one R _)
    rw [mul_div_assoc, ← mul_sub, abs_mul]
    calc _ ≤ 1 * (t * (R ^ (2 * m) / R ^ (10 * m + 1))) :=
          mul_le_mul hprod (hboxd.trans hsum) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hcard : ((Fintype.piFinset (fun _ : Fin m × Bool => Finset.Icc 1 ⌊R⌋₊)).card : ℝ) ≤
      R ^ (2 * m) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, card_fin_prod_bool,
      Nat.card_Icc, add_tsub_cancel_right]
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hN _
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (t : ℝ) * (R ^ (2 * m) / R ^ (10 * m + 1)))
    fun d hd => hterm d hd).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hR' : R ^ (10 * m + 1) = R ^ (2 * m) * R ^ (2 * m) * R ^ (6 * m + 1) := by
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  calc _ ≤ R ^ (2 * m) * (t * (R ^ (2 * m) / R ^ (10 * m + 1))) := by gcongr
    _ = t / R ^ (6 * m + 1) := by
        rw [hR']
        field_simp

/-! ### Truncated Fourier integrals -/

/-- The frequency window `[-√(log R), √(log R)]`. -/
private noncomputable def fBox (R : ℝ) : Set ℝ :=
  Set.Icc (-Real.sqrt (Real.log R)) (Real.sqrt (Real.log R))

private theorem measurableSet_fBox (R : ℝ) : MeasurableSet (fBox R) := measurableSet_Icc

/-- The truncated Fourier integrand `1_{fBox R}(ξ) n^{-z(ξ)} chiFourier(ξ)`. -/
private noncomputable def trInt (R : ℝ) (n : ℕ) (ξ : ℝ) : ℂ :=
  (fBox R).indicator (fun ξ => (n : ℂ) ^ (-(zParam R ξ)) * chiFourier ξ) ξ

/-- The truncated Fourier integral of `chi_truncated_fourier_approx`. -/
private noncomputable def trF (R : ℝ) (n : ℕ) : ℂ := ∫ ξ, trInt R n ξ

private theorem neg_zParam_re (R ξ : ℝ) : (-(zParam R ξ)).re = -(1 / Real.log R) := by
  rw [Complex.neg_re, zParam_eq, Complex.div_ofReal_re, zW_re]

private theorem norm_cpow_neg_zParam {R : ℝ} {n : ℕ} (hn : 1 ≤ n) (ξ : ℝ) :
    ‖(n : ℂ) ^ (-(zParam R ξ))‖ = (n : ℝ) ^ (-(1 / Real.log R)) := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega), neg_zParam_re]

private theorem neg_zParam_ne_zero {R : ℝ} (hR : 0 < Real.log R) (ξ : ℝ) : -(zParam R ξ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [neg_zParam_re, Complex.zero_re] at this
  have : 0 < 1 / Real.log R := by positivity
  linarith

private theorem norm_cpow_neg_zParam_le_one {R : ℝ} (hR : 0 < Real.log R) (n : ℕ) (ξ : ℝ) :
    ‖(n : ℂ) ^ (-(zParam R ξ))‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Complex.zero_cpow (neg_zParam_ne_zero hR ξ), norm_zero]
    exact zero_le_one
  · rw [norm_cpow_neg_zParam hn]
    refine Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) ?_
    have : 0 < 1 / Real.log R := by positivity
    linarith

private theorem continuous_cpow_neg_zParam {R : ℝ} (hR : 0 < Real.log R) (n : ℕ) :
    Continuous (fun ξ : ℝ => (n : ℂ) ^ (-(zParam R ξ))) := by
  refine Continuous.const_cpow ?_ (Or.inr fun ξ => neg_zParam_ne_zero hR ξ)
  simp only [zParam_eq]
  exact (continuous_zW.div_const _).neg

private theorem integrable_trInt {R : ℝ} (hR : 0 < Real.log R) (n : ℕ) :
    Integrable (trInt R n) := by
  unfold trInt
  refine Integrable.indicator ?_ (measurableSet_fBox R)
  refine integrable_chiFourier.norm.mono'
    ((continuous_cpow_neg_zParam hR n).mul continuous_chiFourier).aestronglyMeasurable
    (ae_of_all _ fun ξ => ?_)
  rw [norm_mul]
  calc ‖(n : ℂ) ^ (-(zParam R ξ))‖ * ‖chiFourier ξ‖ ≤ 1 * ‖chiFourier ξ‖ :=
        mul_le_mul_of_nonneg_right (norm_cpow_neg_zParam_le_one hR n ξ) (norm_nonneg _)
    _ = ‖chiFourier ξ‖ := one_mul _

private theorem norm_trInt_le {R : ℝ} {n : ℕ} (hn : 1 ≤ n) (ξ : ℝ) :
    ‖trInt R n ξ‖ ≤ (n : ℝ) ^ (-(1 / Real.log R)) * ‖chiFourier ξ‖ := by
  unfold trInt
  by_cases hξ : ξ ∈ fBox R
  · rw [Set.indicator_of_mem hξ, norm_mul, norm_cpow_neg_zParam hn]
  · rw [Set.indicator_of_notMem hξ, norm_zero]
    positivity

private theorem norm_trF_le {R : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ‖trF R n‖ ≤ (n : ℝ) ^ (-(1 / Real.log R)) * ∫ ξ, ‖chiFourier ξ‖ := by
  unfold trF
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (integrable_chiFourier.norm.const_mul _)
    (ae_of_all _ fun ξ => norm_trInt_le hn ξ)

private theorem trF_eq (R : ℝ) (n : ℕ) :
    trF R n = ∫ ξ in Set.Icc (-Real.sqrt (Real.log R)) (Real.sqrt (Real.log R)),
      ((n : ℂ) ^ (-(((1 : ℂ) - 2 * ↑Real.pi * Complex.I * (ξ : ℂ)) /
        (Real.log R : ℂ)))) * chiFourier ξ := by
  unfold trF trInt
  rw [integral_indicator (measurableSet_fBox R)]
  rfl

private theorem one_le_exp_mul_rpow {R : ℝ} (hR : 0 < Real.log R) {n : ℕ} (hn : 1 ≤ n)
    (hnR : Real.log n ≤ Real.log R) : 1 ≤ Real.exp 1 * (n : ℝ) ^ (-(1 / Real.log R)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos hn0, ← Real.exp_add]
  apply Real.one_le_exp
  have : Real.log n * (1 / Real.log R) ≤ 1 := by
    rw [mul_one_div, div_le_one hR]
    exact hnR
  rw [mul_neg]
  linarith

private theorem abs_chi_le {R : ℝ} (hR : 0 < Real.log R) {n : ℕ} (hn : 1 ≤ n) :
    |chi (Real.log n / Real.log R)| ≤ Real.exp 1 * (n : ℝ) ^ (-(1 / Real.log R)) := by
  rw [abs_of_nonneg (chi_nonneg _)]
  by_cases hnR : Real.log n ≤ Real.log R
  · exact (chi_le_one _).trans (one_le_exp_mul_rpow hR hn hnR)
  · push Not at hnR
    rw [chi_eq_zero_of_one_le_abs]
    · positivity
    · rw [abs_of_nonneg (div_nonneg (Real.log_natCast_nonneg n) hR.le), le_div_iff₀ hR]
      linarith

private theorem localDensity_nonneg' {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ)
    (b : Fin m → ℤ) (d : Fin m × Bool → ℕ) : 0 ≤ localDensity W L b d := by
  unfold localDensity
  dsimp only
  split_ifs <;> positivity

/-- The real squarefree Dirichlet weights of `sum_sqfree_localDensity_rpow_le`. -/
private noncomputable def uTerm {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (R : ℝ) (d : Fin m × Bool → ℕ) : ℝ :=
  if (∀ k, 1 ≤ d k ∧ Squarefree (d k)) then
    localDensity W L b d * ∏ k : Fin m × Bool, ((d k : ℝ) ^ (-(1 / Real.log R)))
  else 0

/-- The local density, restricted to tuples of squarefree positive integers. -/
private noncomputable def wt {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (d : Fin m × Bool → ℕ) : ℂ :=
  if (∀ k, 1 ≤ d k ∧ Squarefree (d k)) then (localDensity W L b d : ℂ) else 0

/-- The summands of the main term before the Fourier expansion. -/
private noncomputable def gTerm {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (R : ℝ) (d : Fin m × Bool → ℕ) : ℝ :=
  if (∀ k, 1 ≤ d k ∧ Squarefree (d k)) then localDensity W L b d * ∏ k, aChi R (d k) else 0

/-- The finite sum over divisors up to `R` is the full sum over squarefree tuples, since the
cutoff vanishes beyond `R` and the Möbius function vanishes off squarefree integers. -/
private theorem sum_box_eq_tsum {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    {R : ℝ} (hR : 1 < R) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin m × Bool => Finset.Icc 1 ⌊R⌋₊),
        (∏ k, aChi R (d k)) * localDensity W L b d = ∑' d, gTerm W L b R d := by
  classical
  rw [tsum_eq_sum (s := Fintype.piFinset (fun _ : Fin m × Bool => Finset.Icc 1 ⌊R⌋₊))]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : ∀ k, d k ∈ Finset.Icc 1 ⌊R⌋₊ := Fintype.mem_piFinset.1 hd
    unfold gTerm
    split_ifs with hP
    · ring
    · push Not at hP
      obtain ⟨k, hk⟩ := hP
      have hsq : ¬ Squarefree (d k) := hk (Finset.mem_Icc.1 (hd' k)).1
      rw [Finset.prod_eq_zero (Finset.mem_univ k)
        (by simp [aChi, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]), zero_mul]
  · intro d hd
    unfold gTerm
    split_ifs with hP
    · rw [Fintype.mem_piFinset] at hd
      push Not at hd
      obtain ⟨k, hk⟩ := hd
      have hk1 : 1 ≤ d k := (hP k).1
      have hkR : ⌊R⌋₊ < d k := by
        rw [Finset.mem_Icc] at hk
        push Not at hk
        exact hk hk1
      have hRk : R < (d k : ℝ) := Nat.lt_of_floor_lt hkR
      have hlogR : 0 < Real.log R := Real.log_pos hR
      have hchi : chi (Real.log (d k : ℝ) / Real.log R) = 0 := by
        apply chi_eq_zero_of_one_le_abs
        have hlt : Real.log R < Real.log (d k : ℝ) := Real.log_lt_log (by linarith) hRk
        rw [abs_of_nonneg (div_nonneg (Real.log_natCast_nonneg _) hlogR.le),
          le_div_iff₀ hlogR]
        linarith
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [aChi, hchi]), mul_zero]
    · rfl

/-- Replacing each cutoff by its truncated Fourier integral (Conlon–Fox–Zhao, Eq. (29) to
(32)): the error is `O((log R) ^ (-A))` times the real Dirichlet series. -/
private theorem norm_tsum_sub_tsum_le {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ)
    (b : Fin m → ℤ) {R : ℝ} (hR : Real.exp 1 ≤ R) {A : ℕ} {CA : ℝ} (hCA : 0 < CA)
    (htrunc : ∀ {d : ℕ}, 1 ≤ d →
      ‖(chi (Real.log (d : ℝ) / Real.log R) : ℂ) -
          ∫ ξ in Set.Icc (-Real.sqrt (Real.log R)) (Real.sqrt (Real.log R)),
            ((d : ℂ) ^ (-(((1 : ℂ) - 2 * ↑Real.pi * Complex.I * (ξ : ℂ)) /
              (Real.log R : ℂ)))) * chiFourier ξ‖ ≤
        CA * (d : ℝ) ^ (-(1 / Real.log R)) * (Real.log R) ^ (-(A : ℝ)))
    (hu : Summable (uTerm W L b R)) :
    Summable (fun d => wt W L b d * ∏ k, ((ArithmeticFunction.moebius (d k) : ℂ) * trF R (d k)))
      ∧ ‖((∑' d, gTerm W L b R d : ℝ) : ℂ) -
          ∑' d, wt W L b d * ∏ k, ((ArithmeticFunction.moebius (d k) : ℂ) * trF R (d k))‖ ≤
        Fintype.card (Fin m × Bool) * CA *
          (Real.exp 1 + ∫ ξ, ‖chiFourier ξ‖) ^ Fintype.card (Fin m × Bool) *
          (Real.log R) ^ (-(A : ℝ)) * ∑' d, uTerm W L b R d := by
  classical
  have hlog : 1 ≤ Real.log R := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hR
  have hlog0 : 0 < Real.log R := by linarith
  set M0 : ℝ := ∫ ξ, ‖chiFourier ξ‖ with hM0
  have hM00 : 0 ≤ M0 := integral_nonneg fun ξ => norm_nonneg _
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  set M : ℝ := Real.exp 1 + M0 with hM
  have hM1 : 1 ≤ M := by linarith
  set δ : ℝ := CA * (Real.log R) ^ (-(A : ℝ)) with hδ
  have hδ0 : 0 ≤ δ := mul_nonneg hCA.le (Real.rpow_nonneg hlog0.le _)
  set N2 := Fintype.card (Fin m × Bool) with hN2
  -- bounds for a single coordinate
  have hu0 : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-(1 / Real.log R)) := fun n =>
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  have ha : ∀ n : ℕ, 1 ≤ n → ‖((aChi R n : ℝ) : ℂ)‖ ≤ M * (n : ℝ) ^ (-(1 / Real.log R)) := by
    intro n hn
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold aChi
    rw [abs_mul]
    calc |(ArithmeticFunction.moebius n : ℝ)| * |chi (Real.log n / Real.log R)|
        ≤ 1 * (Real.exp 1 * (n : ℝ) ^ (-(1 / Real.log R))) :=
          mul_le_mul (abs_moebius_le_one' n) (abs_chi_le hlog0 hn) (abs_nonneg _) zero_le_one
      _ ≤ M * (n : ℝ) ^ (-(1 / Real.log R)) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (hu0 n)
  have hc : ∀ n : ℕ, 1 ≤ n →
      ‖(ArithmeticFunction.moebius n : ℂ) * trF R n‖ ≤ M * (n : ℝ) ^ (-(1 / Real.log R)) := by
    intro n hn
    rw [norm_mul]
    calc ‖(ArithmeticFunction.moebius n : ℂ)‖ * ‖trF R n‖
        ≤ 1 * ((n : ℝ) ^ (-(1 / Real.log R)) * M0) :=
          mul_le_mul (norm_moebius_le_one n) (norm_trF_le hn) (norm_nonneg _) zero_le_one
      _ ≤ M * (n : ℝ) ^ (-(1 / Real.log R)) := by
          rw [one_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith) (hu0 n)
  have hac : ∀ n : ℕ, 1 ≤ n →
      ‖((aChi R n : ℝ) : ℂ) - (ArithmeticFunction.moebius n : ℂ) * trF R n‖ ≤
        δ * (n : ℝ) ^ (-(1 / Real.log R)) := by
    intro n hn
    have e : ((aChi R n : ℝ) : ℂ) - (ArithmeticFunction.moebius n : ℂ) * trF R n =
        (ArithmeticFunction.moebius n : ℂ) *
          ((chi (Real.log (n : ℝ) / Real.log R) : ℂ) - trF R n) := by
      unfold aChi
      push_cast
      ring
    rw [e, norm_mul, trF_eq]
    calc _ ≤ 1 * (CA * (n : ℝ) ^ (-(1 / Real.log R)) * (Real.log R) ^ (-(A : ℝ))) :=
          mul_le_mul (norm_moebius_le_one n) (htrunc hn) (norm_nonneg _) zero_le_one
      _ = δ * (n : ℝ) ^ (-(1 / Real.log R)) := by rw [hδ]; ring
  -- bounds for whole tuples
  have hT : ∀ d, ‖wt W L b d * ∏ k, ((ArithmeticFunction.moebius (d k) : ℂ) * trF R (d k))‖ ≤
      M ^ N2 * uTerm W L b R d := by
    intro d
    unfold wt uTerm
    split_ifs with hP
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (localDensity_nonneg' W L b d),
        norm_prod]
      calc localDensity W L b d * ∏ k, ‖(ArithmeticFunction.moebius (d k) : ℂ) * trF R (d k)‖
          ≤ localDensity W L b d * ∏ k, (M * (d k : ℝ) ^ (-(1 / Real.log R))) := by
            gcongr with k
            · exact localDensity_nonneg' W L b d
            · exact hc (d k) (hP k).1
        _ = M ^ N2 * (localDensity W L b d *
            ∏ k : Fin m × Bool, ((d k : ℝ) ^ (-(1 / Real.log R)))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
            ring
    · simp
  have hg : ∀ d, ‖((gTerm W L b R d : ℝ) : ℂ)‖ ≤ M ^ N2 * uTerm W L b R d := by
    intro d
    unfold gTerm uTerm
    split_ifs with hP
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (localDensity_nonneg' W L b d), Finset.abs_prod]
      calc localDensity W L b d * ∏ k, |aChi R (d k)|
          ≤ localDensity W L b d * ∏ k, (M * (d k : ℝ) ^ (-(1 / Real.log R))) := by
            gcongr with k
            · exact localDensity_nonneg' W L b d
            · have := ha (d k) (hP k).1
              rwa [Complex.norm_real, Real.norm_eq_abs] at this
        _ = M ^ N2 * (localDensity W L b d *
            ∏ k : Fin m × Bool, ((d k : ℝ) ^ (-(1 / Real.log R)))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
            ring
    · simp
  have hgT : ∀ d, ‖((gTerm W L b R d : ℝ) : ℂ) -
      wt W L b d * ∏ k, ((ArithmeticFunction.moebius (d k) : ℂ) * trF R (d k))‖ ≤
        N2 * CA * M ^ N2 * (Real.log R) ^ (-(A : ℝ)) * uTerm W L b R d := by
    intro d
    unfold gTerm wt uTerm
    split_ifs with hP
    · have e : ((localDensity W L b d * ∏ k, aChi R (d k) : ℝ) : ℂ) -
          (localDensity W L b d : ℂ) *
            ∏ k, ((ArithmeticFunction.moebius (d k) : ℂ) * trF R (d k)) =
          (localDensity W L b d : ℂ) * (∏ k, ((aChi R (d k) : ℝ) : ℂ) -
            ∏ k, ((ArithmeticFunction.moebius (d k) : ℂ) * trF R (d k))) := by
        push_cast
        ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (localDensity_nonneg' W L b d)]
      have htel := norm_prod_sub_prod_le Finset.univ (fun k => ((aChi R (d k) : ℝ) : ℂ))
        (fun k => (ArithmeticFunction.moebius (d k) : ℂ) * trF R (d k))
        (fun k => (d k : ℝ) ^ (-(1 / Real.log R))) hM1 hδ0 (fun k _ => hu0 _)
        (fun k _ => ha (d k) (hP k).1) (fun k _ => hc (d k) (hP k).1)
        (fun k _ => hac (d k) (hP k).1)
      rw [Finset.card_univ] at htel
      calc localDensity W L b d * ‖∏ k, ((aChi R (d k) : ℝ) : ℂ) -
            ∏ k, ((ArithmeticFunction.moebius (d k) : ℂ) * trF R (d k))‖
          ≤ localDensity W L b d * (N2 * δ * M ^ N2 *
              ∏ k : Fin m × Bool, ((d k : ℝ) ^ (-(1 / Real.log R)))) :=
            mul_le_mul_of_nonneg_left htel (localDensity_nonneg' W L b d)
        _ = _ := by rw [hδ]; ring
    · simp
  have hsT : Summable
      (fun d => wt W L b d * ∏ k, ((ArithmeticFunction.moebius (d k) : ℂ) * trF R (d k))) :=
    Summable.of_norm_bounded (hu.mul_left (M ^ N2)) hT
  have hsg : Summable (fun d => ((gTerm W L b R d : ℝ) : ℂ)) :=
    Summable.of_norm_bounded (hu.mul_left (M ^ N2)) hg
  refine ⟨hsT, ?_⟩
  rw [Complex.ofReal_tsum, ← hsg.tsum_sub hsT]
  exact tsum_of_norm_bounded ((hu.hasSum).mul_left _) hgT

/-! ### Exchanging the sum over divisors with the frequency integral -/

/-- The frequency vector attached to `η : Fin m → ℝ × ℝ`: `ξ_{(j, false)} = (η j).1` and
`ξ_{(j, true)} = (η j).2`. -/
private def xiOf {m : ℕ} (η : Fin m → ℝ × ℝ) (k : Fin m × Bool) : ℝ :=
  cond k.2 (η k.1).2 (η k.1).1

private theorem xiOf_false {m : ℕ} (η : Fin m → ℝ × ℝ) (j : Fin m) :
    xiOf η (j, false) = (η j).1 := rfl

private theorem xiOf_true {m : ℕ} (η : Fin m → ℝ × ℝ) (j : Fin m) :
    xiOf η (j, true) = (η j).2 := rfl

private theorem continuous_xiOf (m : ℕ) : Continuous (xiOf (m := m)) := by
  refine continuous_pi fun k => ?_
  rcases k with ⟨j, _ | _⟩
  · exact (continuous_apply j).fst
  · exact (continuous_apply j).snd

/-- The product measure on `(ℝ × ℝ) ^ m`. -/
private noncomputable abbrev muPi (m : ℕ) : Measure (Fin m → ℝ × ℝ) :=
  Measure.pi fun _ : Fin m => (volume : Measure ℝ).prod volume

/-- The integrand on `(ℝ × ℝ) ^ m` whose integral is `∏_k μ(d_k) F_R(d_k)`. -/
private noncomputable def phiD {m : ℕ} (R : ℝ) (d : Fin m × Bool → ℕ) (η : Fin m → ℝ × ℝ) :
    ℂ :=
  ∏ j, (((ArithmeticFunction.moebius (d (j, false)) : ℂ) * trInt R (d (j, false)) (η j).1) *
    ((ArithmeticFunction.moebius (d (j, true)) : ℂ) * trInt R (d (j, true)) (η j).2))

private theorem integral_phiD {m : ℕ} (R : ℝ) (d : Fin m × Bool → ℕ) :
    ∫ η, phiD R d η ∂(muPi m) =
      ∏ k, ((ArithmeticFunction.moebius (d k) : ℂ) * trF R (d k)) := by
  unfold phiD muPi
  rw [integral_fintype_prod_eq_prod (fun (j : Fin m) (p : ℝ × ℝ) =>
    ((ArithmeticFunction.moebius (d (j, false)) : ℂ) * trInt R (d (j, false)) p.1) *
    ((ArithmeticFunction.moebius (d (j, true)) : ℂ) * trInt R (d (j, true)) p.2)), prod_pairs]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [integral_prod_mul (fun x => (ArithmeticFunction.moebius (d (j, false)) : ℂ) *
      trInt R (d (j, false)) x)
    (fun y => (ArithmeticFunction.moebius (d (j, true)) : ℂ) * trInt R (d (j, true)) y),
    integral_const_mul, integral_const_mul]
  rfl

private theorem integrable_phiD {m : ℕ} {R : ℝ} (hR : 0 < Real.log R)
    (d : Fin m × Bool → ℕ) : Integrable (phiD R d) (muPi m) := by
  unfold phiD muPi
  exact Integrable.fintype_prod (f := fun (j : Fin m) (p : ℝ × ℝ) =>
    ((ArithmeticFunction.moebius (d (j, false)) : ℂ) * trInt R (d (j, false)) p.1) *
    ((ArithmeticFunction.moebius (d (j, true)) : ℂ) * trInt R (d (j, true)) p.2))
    fun j => ((integrable_trInt hR _).const_mul _).mul_prod ((integrable_trInt hR _).const_mul _)

/-- `∏_j ‖chiFourier‖ ‖chiFourier‖`, an integrable majorant on `(ℝ × ℝ) ^ m`. -/
private noncomputable def gNorm {m : ℕ} (η : Fin m → ℝ × ℝ) : ℝ :=
  ∏ j, (‖chiFourier (η j).1‖ * ‖chiFourier (η j).2‖)

private theorem gNorm_nonneg {m : ℕ} (η : Fin m → ℝ × ℝ) : 0 ≤ gNorm η :=
  Finset.prod_nonneg fun _ _ => by positivity

private theorem integrable_gNorm (m : ℕ) : Integrable (gNorm (m := m)) (muPi m) := by
  unfold gNorm muPi
  exact Integrable.fintype_prod (f := fun (_ : Fin m) (p : ℝ × ℝ) =>
    ‖chiFourier p.1‖ * ‖chiFourier p.2‖)
    fun _ => integrable_chiFourier.norm.mul_prod integrable_chiFourier.norm

private theorem norm_phiD_le {m : ℕ} {R : ℝ} {d : Fin m × Bool → ℕ} (hd : ∀ k, 1 ≤ d k)
    (η : Fin m → ℝ × ℝ) :
    ‖phiD R d η‖ ≤ (∏ k, (d k : ℝ) ^ (-(1 / Real.log R))) * gNorm η := by
  unfold phiD gNorm
  rw [norm_prod, prod_pairs (fun k => (d k : ℝ) ^ (-(1 / Real.log R))),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_mul, norm_mul, norm_mul]
  have h1 := norm_trInt_le (R := R) (hd (j, false)) (η j).1
  have h2 := norm_trInt_le (R := R) (hd (j, true)) (η j).2
  calc _ ≤ (1 * ((d (j, false) : ℝ) ^ (-(1 / Real.log R)) * ‖chiFourier (η j).1‖)) *
        (1 * ((d (j, true) : ℝ) ^ (-(1 / Real.log R)) * ‖chiFourier (η j).2‖)) :=
        mul_le_mul (mul_le_mul (norm_moebius_le_one _) h1 (norm_nonneg _) zero_le_one)
          (mul_le_mul (norm_moebius_le_one _) h2 (norm_nonneg _) zero_le_one)
          (by positivity) (by positivity)
    _ = _ := by ring

private theorem norm_wt_mul_phiD_le {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ)
    (b : Fin m → ℤ) {R : ℝ} (d : Fin m × Bool → ℕ) (η : Fin m → ℝ × ℝ) :
    ‖wt W L b d * phiD R d η‖ ≤ uTerm W L b R d * gNorm η := by
  unfold wt uTerm
  split_ifs with hP
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (localDensity_nonneg' W L b d),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_phiD_le (fun k => (hP k).1) η)
      (localDensity_nonneg' W L b d)
  · simp

/-- The summand of the Dirichlet series of `euler_product_dirichlet_asymptotic`. -/
private noncomputable def eTerm {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (R : ℝ) (ξ : Fin m × Bool → ℝ) (d : Fin m × Bool → ℕ) : ℂ :=
  wt W L b d *
    ∏ k, ((ArithmeticFunction.moebius (d k) : ℂ) * ((d k : ℂ) ^ (-(zParam R (ξ k)))))

private theorem eTerm_eq {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (R : ℝ) (ξ : Fin m × Bool → ℝ) (d : Fin m × Bool → ℕ) :
    eTerm W L b R ξ d = if (∀ k, 1 ≤ d k ∧ Squarefree (d k)) then
      (localDensity W L b d : ℂ) * ∏ k : Fin m × Bool,
        ((ArithmeticFunction.moebius (d k) : ℂ) * ((d k : ℂ) ^ (-(zParam R (ξ k)))))
      else 0 := by
  unfold eTerm wt
  split_ifs <;> simp

private theorem norm_eTerm_le {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    {R : ℝ} (ξ : Fin m × Bool → ℝ) (d : Fin m × Bool → ℕ) :
    ‖eTerm W L b R ξ d‖ ≤ uTerm W L b R d := by
  unfold eTerm wt uTerm
  split_ifs with hP
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (localDensity_nonneg' W L b d),
      norm_prod]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun k _ => norm_nonneg _)
      fun k _ => ?_) (localDensity_nonneg' W L b d)
    rw [norm_mul, norm_cpow_neg_zParam (hP k).1]
    calc _ ≤ 1 * (d k : ℝ) ^ (-(1 / Real.log R)) :=
          mul_le_mul_of_nonneg_right (norm_moebius_le_one _) (by positivity)
      _ = _ := one_mul _
  · simp

private theorem continuous_tsum_eTerm {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ)
    (b : Fin m → ℤ) {R : ℝ} (hR : 0 < Real.log R) (hu : Summable (uTerm W L b R)) :
    Continuous (fun ξ : Fin m × Bool → ℝ => ∑' d, eTerm W L b R ξ d) := by
  refine continuous_tsum (fun d => ?_) hu (fun d ξ => norm_eTerm_le W L b ξ d)
  unfold eTerm
  exact continuous_const.mul (continuous_finsetProd _ fun k _ =>
    continuous_const.mul ((continuous_cpow_neg_zParam hR (d k)).comp (continuous_apply k)))

/-- `∏_k chiFourier(ξ_k)` in the coordinates `η`. -/
private noncomputable def chiProd {m : ℕ} (η : Fin m → ℝ × ℝ) : ℂ :=
  ∏ j, (chiFourier (η j).1 * chiFourier (η j).2)

private theorem continuous_chiProd (m : ℕ) : Continuous (chiProd (m := m)) := by
  unfold chiProd
  exact continuous_finsetProd _ fun j _ =>
    (continuous_chiFourier.comp (continuous_apply j).fst).mul
      (continuous_chiFourier.comp (continuous_apply j).snd)

private theorem norm_chiProd {m : ℕ} (η : Fin m → ℝ × ℝ) : ‖chiProd η‖ = gNorm η := by
  unfold chiProd gNorm
  rw [norm_prod]
  simp only [norm_mul]

/-- The frequency box `[-√(log R), √(log R)] ^ (2m)`. -/
private noncomputable def boxSet (m : ℕ) (R : ℝ) : Set (Fin m → ℝ × ℝ) :=
  Set.univ.pi fun _ => fBox R ×ˢ fBox R

private theorem measurableSet_boxSet (m : ℕ) (R : ℝ) : MeasurableSet (boxSet m R) :=
  MeasurableSet.univ_pi fun _ => (measurableSet_fBox R).prod (measurableSet_fBox R)

private theorem mem_boxSet {m : ℕ} {R : ℝ} {η : Fin m → ℝ × ℝ} :
    η ∈ boxSet m R ↔ ∀ j, (η j).1 ∈ fBox R ∧ (η j).2 ∈ fBox R := by
  simp only [boxSet, Set.mem_univ_pi, Set.mem_prod]

private theorem phiD_of_mem {m : ℕ} {R : ℝ} (d : Fin m × Bool → ℕ) {η : Fin m → ℝ × ℝ}
    (hη : η ∈ boxSet m R) :
    phiD R d η = (∏ k, ((ArithmeticFunction.moebius (d k) : ℂ) *
      ((d k : ℂ) ^ (-(zParam R (xiOf η k)))))) * chiProd η := by
  rw [mem_boxSet] at hη
  unfold phiD chiProd trInt
  rw [prod_pairs (fun k => (ArithmeticFunction.moebius (d k) : ℂ) *
      ((d k : ℂ) ^ (-(zParam R (xiOf η k))))), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Set.indicator_of_mem (hη j).1, Set.indicator_of_mem (hη j).2, xiOf_false, xiOf_true]
  ring

private theorem phiD_of_notMem {m : ℕ} {R : ℝ} (d : Fin m × Bool → ℕ)
    {η : Fin m → ℝ × ℝ} (hη : η ∉ boxSet m R) : phiD R d η = 0 := by
  rw [mem_boxSet] at hη
  push Not at hη
  obtain ⟨j, hj⟩ := hη
  unfold phiD
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  unfold trInt
  by_cases h1 : (η j).1 ∈ fBox R
  · rw [Set.indicator_of_notMem (hj h1)]
    simp
  · rw [Set.indicator_of_notMem h1]
    simp

/-- The integrand after summing over the divisor tuples. -/
private noncomputable def fInt {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (R : ℝ) (η : Fin m → ℝ × ℝ) : ℂ :=
  (boxSet m R).indicator (fun η => (∑' d, eTerm W L b R (xiOf η) d) * chiProd η) η

private theorem tsum_wt_mul_phiD {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (R : ℝ) (η : Fin m → ℝ × ℝ) :
    ∑' d, wt W L b d * phiD R d η = fInt W L b R η := by
  unfold fInt
  by_cases hη : η ∈ boxSet m R
  · rw [Set.indicator_of_mem hη, ← tsum_mul_right]
    congr 1
    funext d
    rw [phiD_of_mem d hη, eTerm, mul_assoc]
  · rw [Set.indicator_of_notMem hη]
    simp [phiD_of_notMem _ hη]

/-- Exchanging the sum over `d` with the integral over the frequencies (Conlon–Fox–Zhao,
Eq. (32) to (33)). -/
private theorem tsum_eq_integral_fInt {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ)
    (b : Fin m → ℤ) {R : ℝ} (hR : 0 < Real.log R) (hu : Summable (uTerm W L b R)) :
    ∑' d, wt W L b d * ∏ k, ((ArithmeticFunction.moebius (d k) : ℂ) * trF R (d k)) =
      ∫ η, fInt W L b R η ∂(muPi m) := by
  have hF : ∀ d, Integrable (fun η => wt W L b d * phiD R d η) (muPi m) := fun d =>
    (integrable_phiD hR d).const_mul _
  have hsum : Summable fun d => ∫ η, ‖wt W L b d * phiD R d η‖ ∂(muPi m) := by
    refine Summable.of_nonneg_of_le (fun d => integral_nonneg fun η => norm_nonneg _)
      (fun d => ?_) (hu.mul_right (∫ η, gNorm η ∂(muPi m)))
    rw [← integral_const_mul]
    exact integral_mono (hF d).norm ((integrable_gNorm m).const_mul _)
      fun η => norm_wt_mul_phiD_le W L b d η
  have h := integral_tsum_of_summable_integral_norm hF hsum
  simp_rw [integral_const_mul, integral_phiD] at h
  rw [h]
  exact integral_congr_ae (ae_of_all _ fun η => tsum_wt_mul_phiD W L b R η)

private theorem integrable_fInt {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    {R : ℝ} (hR : 0 < Real.log R) (hu : Summable (uTerm W L b R)) :
    Integrable (fInt W L b R) (muPi m) := by
  have hmeas : AEStronglyMeasurable (fInt W L b R) (muPi m) := by
    unfold fInt
    exact (((continuous_tsum_eTerm W L b hR hu).comp (continuous_xiOf m)).mul
      (continuous_chiProd m)).aestronglyMeasurable.indicator (measurableSet_boxSet m R)
  refine ((integrable_gNorm m).const_mul (∑' d, uTerm W L b R d)).mono' hmeas
    (ae_of_all _ fun η => ?_)
  rw [← tsum_wt_mul_phiD]
  exact tsum_of_norm_bounded ((hu.hasSum).mul_right (gNorm η))
    fun d => norm_wt_mul_phiD_le W L b d η

/-! ### The Euler product inside the frequency integral -/

/-- The kernel of `double_integral_chiFourier_eq_cChi`, truncated to the frequency window. -/
private noncomputable def gp (R : ℝ) (p : ℝ × ℝ) : ℂ :=
  (fBox R ×ˢ fBox R).indicator (fun q : ℝ × ℝ => kern2 q.1 q.2) p

/-- The double integral of `double_integral_chiFourier_truncated_tendsto` over `[-T, T]²`. -/
private noncomputable def dInt (T : ℝ) : ℂ :=
  ∫ ξ in Set.Icc (-T) T, ∫ ξ' in Set.Icc (-T) T, kern2 ξ ξ'

private theorem tendsto_dInt : Tendsto dInt atTop (𝓝 (cChi : ℂ)) :=
  double_integral_chiFourier_truncated_tendsto

private theorem integrable_gp (R : ℝ) :
    Integrable (gp R) ((volume : Measure ℝ).prod volume) :=
  integrable_kern2.indicator ((measurableSet_fBox R).prod (measurableSet_fBox R))

private theorem integral_gp (R : ℝ) :
    ∫ p, gp R p ∂((volume : Measure ℝ).prod volume) = dInt (Real.sqrt (Real.log R)) := by
  unfold gp
  rw [integral_indicator ((measurableSet_fBox R).prod (measurableSet_fBox R))]
  exact setIntegral_prod _ integrable_kern2.integrableOn

private theorem kern2_eq_zParam {R : ℝ} (hR : 0 < Real.log R) (ξ ξ' : ℝ) :
    kern2 ξ ξ' = (Real.log R : ℂ) * (zParam R ξ * zParam R ξ' / (zParam R ξ + zParam R ξ')) *
      (chiFourier ξ * chiFourier ξ') := by
  have hℓ : (Real.log R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hs := zW_add_ne_zero ξ ξ'
  rw [kern2_eq, zParam_eq, zParam_eq, ← add_div]
  field_simp

private theorem norm_zratio_le {R : ℝ} (hR : 0 < Real.log R) (ξ ξ' : ℝ) :
    ‖zParam R ξ‖ * ‖zParam R ξ'‖ / ‖zParam R ξ + zParam R ξ'‖ ≤
      (Real.log R)⁻¹ * (‖zW ξ‖ * ‖zW ξ'‖) := by
  have h2 := two_le_norm_zW_add ξ ξ'
  have hs : ‖zW ξ + zW ξ'‖ ≠ 0 := (by linarith : (0 : ℝ) < ‖zW ξ + zW ξ'‖).ne'
  have hℓ : Real.log R ≠ 0 := hR.ne'
  rw [zParam_eq, zParam_eq, ← add_div, norm_div, norm_div, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hR.le]
  have e : ‖zW ξ‖ / Real.log R * (‖zW ξ'‖ / Real.log R) / (‖zW ξ + zW ξ'‖ / Real.log R) =
      (Real.log R)⁻¹ * (‖zW ξ‖ * ‖zW ξ'‖) / ‖zW ξ + zW ξ'‖ := by
    field_simp
  rw [e]
  exact div_le_self (by positivity) (by linarith)

/-- Inserting the Euler product asymptotic inside the frequency integral (Conlon–Fox–Zhao,
Eqs. (33)–(40)). -/
private theorem norm_integral_fInt_sub_le {m t : ℕ} (W : ℕ) (L : Fin m → Fin t → ℤ)
    (b : Fin m → ℤ) {R : ℝ} (hR : 0 < Real.log R) (hu : Summable (uTerm W L b R))
    {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (heuler : ∀ ξ : Fin m × Bool → ℝ, (∀ k, |ξ k| ≤ Real.sqrt (Real.log R)) →
      ‖(∑' d, eTerm W L b R ξ d) - ((W : ℂ) / (Nat.totient W : ℂ)) ^ m *
          ∏ j : Fin m, (zParam R (ξ (j, false)) * zParam R (ξ (j, true)) /
            (zParam R (ξ (j, false)) + zParam R (ξ (j, true))))‖ ≤
        ε₁ * (((W : ℝ) / (Nat.totient W : ℝ)) ^ m * ∏ j : Fin m,
          (‖zParam R (ξ (j, false))‖ * ‖zParam R (ξ (j, true))‖ /
            ‖zParam R (ξ (j, false)) + zParam R (ξ (j, true))‖))) :
    ‖(∫ η, fInt W L b R η ∂(muPi m)) -
        ((W : ℂ) / (Nat.totient W : ℂ)) ^ m * ((Real.log R : ℂ) ^ m)⁻¹ *
          dInt (Real.sqrt (Real.log R)) ^ m‖ ≤
      ε₁ * (((W : ℝ) / (Nat.totient W : ℝ)) ^ m * (Real.log R ^ m)⁻¹ *
        ((∫ ξ, ‖zW ξ‖ * ‖chiFourier ξ‖) * (∫ ξ, ‖zW ξ‖ * ‖chiFourier ξ‖)) ^ m) := by
  have hg_int : Integrable (fun η : Fin m → ℝ × ℝ =>
      ((W : ℂ) / (Nat.totient W : ℂ)) ^ m * ((Real.log R : ℂ) ^ m)⁻¹ * ∏ j, gp R (η j))
      (muPi m) :=
    (Integrable.fintype_prod (μ := fun _ : Fin m => (volume : Measure ℝ).prod volume)
      (f := fun _ => gp R) fun _ => integrable_gp R).const_mul _
  have hg_eq : ∫ η, ((W : ℂ) / (Nat.totient W : ℂ)) ^ m * ((Real.log R : ℂ) ^ m)⁻¹ *
      ∏ j, gp R (η j) ∂(muPi m) =
      ((W : ℂ) / (Nat.totient W : ℂ)) ^ m * ((Real.log R : ℂ) ^ m)⁻¹ *
        dInt (Real.sqrt (Real.log R)) ^ m := by
    rw [integral_const_mul]
    congr 1
    rw [integral_fintype_prod_eq_pow (fun p => gp R p), Fintype.card_fin, integral_gp]
  have hb_int : Integrable (fun η : Fin m → ℝ × ℝ =>
      ε₁ * (((W : ℝ) / (Nat.totient W : ℝ)) ^ m * (Real.log R ^ m)⁻¹) *
        ∏ j, ((‖zW (η j).1‖ * ‖chiFourier (η j).1‖) * (‖zW (η j).2‖ * ‖chiFourier (η j).2‖)))
      (muPi m) :=
    (Integrable.fintype_prod (μ := fun _ : Fin m => (volume : Measure ℝ).prod volume)
      (f := fun _ (p : ℝ × ℝ) => (‖zW p.1‖ * ‖chiFourier p.1‖) * (‖zW p.2‖ * ‖chiFourier p.2‖))
      fun _ => integrable_normW.mul_prod integrable_normW).const_mul _
  have hb_eq : ∫ η, ε₁ * (((W : ℝ) / (Nat.totient W : ℝ)) ^ m * (Real.log R ^ m)⁻¹) *
      ∏ j, ((‖zW (η j).1‖ * ‖chiFourier (η j).1‖) * (‖zW (η j).2‖ * ‖chiFourier (η j).2‖))
        ∂(muPi m) =
      ε₁ * (((W : ℝ) / (Nat.totient W : ℝ)) ^ m * (Real.log R ^ m)⁻¹ *
        ((∫ ξ, ‖zW ξ‖ * ‖chiFourier ξ‖) * (∫ ξ, ‖zW ξ‖ * ‖chiFourier ξ‖)) ^ m) := by
    rw [integral_const_mul, integral_fintype_prod_eq_pow (fun p : ℝ × ℝ =>
      (‖zW p.1‖ * ‖chiFourier p.1‖) * (‖zW p.2‖ * ‖chiFourier p.2‖)), Fintype.card_fin,
      integral_prod_mul (fun ξ => ‖zW ξ‖ * ‖chiFourier ξ‖) (fun ξ => ‖zW ξ‖ * ‖chiFourier ξ‖)]
    ring
  have hpt : ∀ η, ‖fInt W L b R η -
      ((W : ℂ) / (Nat.totient W : ℂ)) ^ m * ((Real.log R : ℂ) ^ m)⁻¹ * ∏ j, gp R (η j)‖ ≤
      ε₁ * (((W : ℝ) / (Nat.totient W : ℝ)) ^ m * (Real.log R ^ m)⁻¹) *
        ∏ j, ((‖zW (η j).1‖ * ‖chiFourier (η j).1‖) *
          (‖zW (η j).2‖ * ‖chiFourier (η j).2‖)) := by
    intro η
    by_cases hη : η ∈ boxSet m R
    · have hmem := mem_boxSet.1 hη
      have hξ : ∀ k, |xiOf η k| ≤ Real.sqrt (Real.log R) := by
        rintro ⟨j, _ | _⟩
        · rw [xiOf_false]
          exact abs_le.2 (hmem j).1
        · rw [xiOf_true]
          exact abs_le.2 (hmem j).2
      have hE := heuler (xiOf η) hξ
      simp only [xiOf_false, xiOf_true] at hE
      have hℓ : (Real.log R : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hR.ne')
      have hgp : ∀ j, gp R (η j) = (Real.log R : ℂ) * (zParam R (η j).1 * zParam R (η j).2 /
          (zParam R (η j).1 + zParam R (η j).2)) *
            (chiFourier (η j).1 * chiFourier (η j).2) := by
        intro j
        change (fBox R ×ˢ fBox R).indicator (fun q : ℝ × ℝ => kern2 q.1 q.2) (η j) = _
        rw [Set.indicator_of_mem (Set.mem_prod.2 (hmem j))]
        exact kern2_eq_zParam hR _ _
      have hprodgp : ∏ j, gp R (η j) = (Real.log R : ℂ) ^ m * ((∏ j : Fin m,
          (zParam R (η j).1 * zParam R (η j).2 / (zParam R (η j).1 + zParam R (η j).2))) *
            chiProd η) := by
        rw [Finset.prod_congr rfl fun j _ => hgp j]
        unfold chiProd
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        ring
      have hgη : ((W : ℂ) / (Nat.totient W : ℂ)) ^ m * ((Real.log R : ℂ) ^ m)⁻¹ *
          ∏ j, gp R (η j) = (((W : ℂ) / (Nat.totient W : ℂ)) ^ m *
            ∏ j : Fin m, (zParam R (η j).1 * zParam R (η j).2 /
              (zParam R (η j).1 + zParam R (η j).2))) * chiProd η := by
        rw [hprodgp]
        calc _ = ((W : ℂ) / (Nat.totient W : ℂ)) ^ m *
              (((Real.log R : ℂ) ^ m)⁻¹ * (Real.log R : ℂ) ^ m) *
              ((∏ j : Fin m, (zParam R (η j).1 * zParam R (η j).2 /
                (zParam R (η j).1 + zParam R (η j).2))) * chiProd η) := by ring
          _ = _ := by
              rw [inv_mul_cancel₀ hℓ, mul_one]
              ring
      rw [fInt, Set.indicator_of_mem hη, hgη, ← sub_mul, norm_mul, norm_chiProd]
      have hprod : (∏ j : Fin m, (‖zParam R (η j).1‖ * ‖zParam R (η j).2‖ /
          ‖zParam R (η j).1 + zParam R (η j).2‖)) * gNorm η ≤
          (Real.log R ^ m)⁻¹ * ∏ j, ((‖zW (η j).1‖ * ‖chiFourier (η j).1‖) *
            (‖zW (η j).2‖ * ‖chiFourier (η j).2‖)) := by
        have e : (Real.log R ^ m)⁻¹ * ∏ j, ((‖zW (η j).1‖ * ‖chiFourier (η j).1‖) *
            (‖zW (η j).2‖ * ‖chiFourier (η j).2‖)) = ∏ j : Fin m, ((Real.log R)⁻¹ *
            ((‖zW (η j).1‖ * ‖chiFourier (η j).1‖) *
              (‖zW (η j).2‖ * ‖chiFourier (η j).2‖))) := by
          rw [Finset.prod_mul_distrib (f := fun _ : Fin m => (Real.log R)⁻¹), Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, inv_pow]
        rw [e, gNorm, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
        calc _ ≤ ((Real.log R)⁻¹ * (‖zW (η j).1‖ * ‖zW (η j).2‖)) *
              (‖chiFourier (η j).1‖ * ‖chiFourier (η j).2‖) :=
              mul_le_mul_of_nonneg_right (norm_zratio_le hR _ _) (by positivity)
          _ = _ := by ring
      calc ‖(∑' d, eTerm W L b R (xiOf η) d) - ((W : ℂ) / (Nat.totient W : ℂ)) ^ m *
            ∏ j : Fin m, (zParam R (η j).1 * zParam R (η j).2 /
              (zParam R (η j).1 + zParam R (η j).2))‖ * gNorm η
          ≤ ε₁ * (((W : ℝ) / (Nat.totient W : ℝ)) ^ m * ∏ j : Fin m,
              (‖zParam R (η j).1‖ * ‖zParam R (η j).2‖ /
                ‖zParam R (η j).1 + zParam R (η j).2‖)) * gNorm η :=
            mul_le_mul_of_nonneg_right hE (gNorm_nonneg η)
        _ = ε₁ * ((W : ℝ) / (Nat.totient W : ℝ)) ^ m * ((∏ j : Fin m,
              (‖zParam R (η j).1‖ * ‖zParam R (η j).2‖ /
                ‖zParam R (η j).1 + zParam R (η j).2‖)) * gNorm η) := by ring
        _ ≤ ε₁ * ((W : ℝ) / (Nat.totient W : ℝ)) ^ m * ((Real.log R ^ m)⁻¹ *
              ∏ j, ((‖zW (η j).1‖ * ‖chiFourier (η j).1‖) *
                (‖zW (η j).2‖ * ‖chiFourier (η j).2‖))) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = _ := by ring
    · have hmem : ¬ ∀ j, (η j).1 ∈ fBox R ∧ (η j).2 ∈ fBox R := fun h => hη (mem_boxSet.2 h)
      push Not at hmem
      obtain ⟨j, hj⟩ := hmem
      have hgj : gp R (η j) = 0 := by
        unfold gp
        exact Set.indicator_of_notMem
          (fun h => hj (Set.mem_prod.1 h).1 (Set.mem_prod.1 h).2) _
      rw [fInt, Set.indicator_of_notMem hη, Finset.prod_eq_zero (Finset.mem_univ j) hgj,
        mul_zero, sub_zero, norm_zero]
      positivity
  rw [← hg_eq, ← integral_sub (integrable_fInt W L b hR hu) hg_int, ← hb_eq]
  exact norm_integral_le_of_norm_le hb_int (ae_of_all _ hpt)

/-! ### The linear forms estimate -/

/-- **The linear forms estimate** (Conlon–Fox–Zhao, Proposition 8.3; Tao 2006). Let `L` be a
system of `m` integer linear forms in `t` variables with `NoProportionalForms L`: every row is
nonzero (`∀ j, ∃ r, L j r ≠ 0`) and no two rows are proportional. For every `ε > 0` there is `w₀`
such that for every `w ≥ w₀` there is `R₀ ≥ exp 1` such that for every `R ≥ R₀`, every family of
shifts `b` with `Nat.Coprime (b j).natAbs (primorial w)` for every `j`, and every box
`B = ∏_r [a_r, a_r + S_r)` with `R ^ (10 m + 1) ≤ S_r` for every `r`, the average over `B` of
`∏_j φ(W) / (W c_χ log R) * Λ_{χ, R}(W L_j(x) + b_j) ^ 2` is within `ε` of `1`, where
`W = primorial w`. -/
public theorem linear_forms_estimate {m t : ℕ}
    (L : Fin m → Fin t → ℤ) (hL : NoProportionalForms L)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ R₀ : ℝ, Real.exp 1 ≤ R₀ ∧
      ∀ (R : ℝ), R₀ ≤ R →
      ∀ (b : Fin m → ℤ), (∀ j, Nat.Coprime (b j).natAbs (primorial w)) →
      ∀ (a : Fin t → ℤ) (S : Fin t → ℕ), (∀ r, R ^ (10 * m + 1) ≤ (S r : ℝ)) →
        let W := primorial w
        let B := Fintype.piFinset (fun r : Fin t => Finset.Ico (a r) (a r + (S r : ℤ)))
        |(∑ x ∈ B, ∏ j : Fin m,
            ((Nat.totient W : ℝ) / ((W : ℝ) * cChi * Real.log R) *
              (smoothDivisorSum R (thetaForm W L b j x)) ^ 2)) / (B.card : ℝ)
          - 1| ≤ ε := by
  classical
  have hc : 0 < cChi := cChi_pos
  obtain ⟨Ctail, hCtail, K, htail⟩ := sum_sqfree_localDensity_rpow_le L hL
  obtain ⟨CA, hCA, htrunc⟩ := chi_truncated_fourier_approx (K + m + 1)
  obtain ⟨Ctel, hCtel⟩ : ∃ C : ℝ, C = (Fintype.card (Fin m × Bool) : ℝ) * CA *
      (Real.exp 1 + ∫ ξ, ‖chiFourier ξ‖) ^ Fintype.card (Fin m × Bool) := ⟨_, rfl⟩
  have hCtel0 : 0 ≤ Ctel := by
    rw [hCtel]
    have : 0 ≤ ∫ ξ, ‖chiFourier ξ‖ := integral_nonneg fun ξ => norm_nonneg _
    positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = cChi⁻¹ ^ m *
      ((∫ ξ, ‖zW ξ‖ * ‖chiFourier ξ‖) * (∫ ξ, ‖zW ξ‖ * ‖chiFourier ξ‖)) ^ m := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    have : 0 ≤ ∫ ξ, ‖zW ξ‖ * ‖chiFourier ξ‖ := integral_nonneg fun ξ => by positivity
    positivity
  obtain ⟨ε₁, hε₁⟩ : ∃ e : ℝ, e = ε / (4 * (Q + 1)) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by
    rw [hε₁]
    positivity
  have hε₁Q : ε₁ * Q ≤ ε / 4 := by
    rw [hε₁, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hlim : Tendsto (fun R : ℝ => (cChi : ℂ)⁻¹ ^ m * dInt (Real.sqrt (Real.log R)) ^ m)
      atTop (𝓝 1) := by
    have h2 := ((tendsto_dInt.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).pow
      m).const_mul ((cChi : ℂ)⁻¹ ^ m)
    have hc' : (cChi : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [← mul_pow, inv_mul_cancel₀ hc', one_pow] at h2
    exact h2
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.1
    (hlim.eventually (Metric.closedBall_mem_nhds (1 : ℂ) (by positivity : (0 : ℝ) < ε / 4)))
  obtain ⟨w₀, hw₀⟩ := euler_product_dirichlet_asymptotic L hL ε₁ hε₁0
  refine ⟨w₀, fun w hw => ?_⟩
  obtain ⟨R₁, hR₁e, hR₁⟩ := hw₀ w hw
  refine ⟨max (max R₁ R₂) (max (4 * cChi⁻¹ ^ m * t / ε)
    (Real.exp (4 * cChi⁻¹ ^ m * Ctel * Ctail / ε))),
    le_max_of_le_left (le_max_of_le_left hR₁e), ?_⟩
  intro R hR b hb a S hS
  dsimp only
  have hRR₁ : R₁ ≤ R := le_trans (le_max_of_le_left (le_max_left _ _)) hR
  have hRR₂ : R₂ ≤ R := le_trans (le_max_of_le_left (le_max_right _ _)) hR
  have hRt : 4 * cChi⁻¹ ^ m * t / ε ≤ R := le_trans (le_max_of_le_right (le_max_left _ _)) hR
  have hRe2 : Real.exp (4 * cChi⁻¹ ^ m * Ctel * Ctail / ε) ≤ R :=
    le_trans (le_max_of_le_right (le_max_right _ _)) hR
  have hRe : Real.exp 1 ≤ R := le_trans hR₁e hRR₁
  have he1 : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
    linarith
  have hR1 : 1 < R := lt_of_lt_of_le he1 hRe
  have hR0 : 0 < R := by linarith
  have hlog : 1 ≤ Real.log R := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hRe
  have hlog0 : 0 < Real.log R := by linarith
  have hW0 : (0 : ℝ) < (primorial w : ℝ) := by exact_mod_cast primorial_pos w
  have hφ0 : (0 : ℝ) < ((primorial w).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (primorial_pos w)
  have hφW : ((primorial w).totient : ℝ) ≤ (primorial w : ℝ) := by
    exact_mod_cast Nat.totient_le _
  -- the normalization `(φ(W) / (W c_χ log R) * (log R) ^ 2) ^ m`
  obtain ⟨Pf, hPf⟩ : ∃ P : ℝ, P = (((primorial w).totient : ℝ) /
      ((primorial w : ℝ) * cChi * Real.log R) * Real.log R ^ 2) ^ m := ⟨_, rfl⟩
  have hPf0 : 0 ≤ Pf := by
    rw [hPf]
    positivity
  have hPfle : Pf ≤ cChi⁻¹ ^ m * Real.log R ^ m := by
    rw [hPf, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have e : cChi⁻¹ * Real.log R * ((primorial w : ℝ) * cChi * Real.log R) =
        (cChi⁻¹ * cChi) * ((primorial w : ℝ) * Real.log R ^ 2) := by ring
    rw [e, inv_mul_cancel₀ hc.ne', one_mul]
    exact mul_le_mul_of_nonneg_right hφW (by positivity)
  have hbaseR : (((primorial w).totient : ℝ) / ((primorial w : ℝ) * cChi * Real.log R) *
      Real.log R ^ 2) * (((primorial w : ℕ) : ℝ) / ((primorial w).totient : ℝ) *
        (Real.log R)⁻¹) = cChi⁻¹ := by
    field_simp
  have hPfR : Pf * ((((primorial w : ℕ) : ℝ) / ((primorial w).totient : ℝ)) ^ m *
      (Real.log R ^ m)⁻¹) = cChi⁻¹ ^ m := by
    rw [hPf, ← inv_pow, ← mul_pow, ← mul_pow, hbaseR]
  -- the Dirichlet series bounds
  have hu : Summable (uTerm (primorial w) L b R) := (htail w b hb hRe).1
  have hutsum : ∑' d, uTerm (primorial w) L b R d ≤ Ctail * Real.log R ^ K :=
    (htail w b hb hRe).2
  have heuler : ∀ ξ : Fin m × Bool → ℝ, (∀ k, |ξ k| ≤ Real.sqrt (Real.log R)) →
      ‖(∑' d, eTerm (primorial w) L b R ξ d) -
          (((primorial w : ℕ) : ℂ) / ((primorial w).totient : ℂ)) ^ m *
            ∏ j : Fin m, (zParam R (ξ (j, false)) * zParam R (ξ (j, true)) /
              (zParam R (ξ (j, false)) + zParam R (ξ (j, true))))‖ ≤
        ε₁ * ((((primorial w : ℕ) : ℝ) / ((primorial w).totient : ℝ)) ^ m * ∏ j : Fin m,
          (‖zParam R (ξ (j, false))‖ * ‖zParam R (ξ (j, true))‖ /
            ‖zParam R (ξ (j, false)) + zParam R (ξ (j, true))‖)) := by
    intro ξ hξ
    obtain ⟨-, hE⟩ := hR₁ R hRR₁ b hb ξ hξ
    simpa only [eTerm_eq] using hE
  set T : ℂ := ∑' d, wt (primorial w) L b d *
    ∏ k, ((ArithmeticFunction.moebius (d k) : ℂ) * trF R (d k)) with hT
  -- truncating the Fourier integrals (Eq. (29) to (32))
  have h2 : ‖(Pf : ℂ) * ((∑' d, gTerm (primorial w) L b R d : ℝ) : ℂ) - (Pf : ℂ) * T‖ ≤
      ε / 4 := by
    obtain ⟨-, hB⟩ := norm_tsum_sub_tsum_le (primorial w) L b hRe hCA
      (fun hd => htrunc hRe hd) hu
    rw [← hCtel] at hB
    have hpowA : Real.log R ^ m * Real.log R ^ K *
        Real.log R ^ (-((K + m + 1 : ℕ) : ℝ)) = (Real.log R)⁻¹ := by
      rw [Real.rpow_neg hlog0.le, Real.rpow_natCast, ← pow_add,
        show K + m + 1 = (m + K) + 1 by ring, pow_succ]
      field_simp
    have hlogbig : 4 * cChi⁻¹ ^ m * Ctel * Ctail / ε ≤ Real.log R := by
      rw [← Real.log_exp (4 * cChi⁻¹ ^ m * Ctel * Ctail / ε)]
      exact Real.log_le_log (Real.exp_pos _) hRe2
    rw [div_le_iff₀ hε] at hlogbig
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hPf0]
    calc Pf * ‖((∑' d, gTerm (primorial w) L b R d : ℝ) : ℂ) - T‖
        ≤ (cChi⁻¹ ^ m * Real.log R ^ m) *
            (Ctel * Real.log R ^ (-((K + m + 1 : ℕ) : ℝ)) * (Ctail * Real.log R ^ K)) :=
          mul_le_mul hPfle (hB.trans (mul_le_mul_of_nonneg_left hutsum (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = cChi⁻¹ ^ m * Ctel * Ctail * (Real.log R ^ m * Real.log R ^ K *
            Real.log R ^ (-((K + m + 1 : ℕ) : ℝ))) := by ring
      _ = cChi⁻¹ ^ m * Ctel * Ctail / Real.log R := by
          rw [hpowA]
          ring
      _ ≤ ε / 4 := by
          rw [div_le_iff₀ hlog0]
          linarith
  -- the Euler product and the frequency integral (Eqs. (33)–(40))
  have h3 : ‖(Pf : ℂ) * T - (cChi : ℂ)⁻¹ ^ m * dInt (Real.sqrt (Real.log R)) ^ m‖ ≤
      ε / 4 := by
    have hS6 := norm_integral_fInt_sub_le (primorial w) L b hlog0 hu hε₁0.le heuler
    rw [← tsum_eq_integral_fInt (primorial w) L b hlog0 hu, ← hT] at hS6
    have hbaseC : ((((primorial w).totient : ℝ) / ((primorial w : ℝ) * cChi * Real.log R) *
        Real.log R ^ 2 : ℝ) : ℂ) * ((((primorial w : ℕ) : ℂ) / ((primorial w).totient : ℂ)) *
          (Real.log R : ℂ)⁻¹) = (cChi : ℂ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hbaseR,
        Complex.ofReal_inv]
    have hid : (cChi : ℂ)⁻¹ ^ m * dInt (Real.sqrt (Real.log R)) ^ m = (Pf : ℂ) *
        ((((primorial w : ℕ) : ℂ) / ((primorial w).totient : ℂ)) ^ m *
          ((Real.log R : ℂ) ^ m)⁻¹ * dInt (Real.sqrt (Real.log R)) ^ m) := by
      rw [← hbaseC, mul_pow, hPf, Complex.ofReal_pow, mul_pow, inv_pow]
      ring
    rw [hid, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hPf0]
    calc Pf * _ ≤ Pf * (ε₁ * ((((primorial w : ℕ) : ℝ) / ((primorial w).totient : ℝ)) ^ m *
          (Real.log R ^ m)⁻¹ *
            ((∫ ξ, ‖zW ξ‖ * ‖chiFourier ξ‖) * (∫ ξ, ‖zW ξ‖ * ‖chiFourier ξ‖)) ^ m)) :=
          mul_le_mul_of_nonneg_left hS6 hPf0
      _ = ε₁ * Q := by
          rw [hQ, ← hPfR]
          ring
      _ ≤ ε / 4 := hε₁Q
  -- the limit of the double integrals
  have h4 : ‖(cChi : ℂ)⁻¹ ^ m * dInt (Real.sqrt (Real.log R)) ^ m - 1‖ ≤ ε / 4 := by
    have := hR₂ R hRR₂
    rwa [dist_eq_norm] at this
  have hfinal : ∀ x : ℝ, |x - Pf * ∑' d, gTerm (primorial w) L b R d| ≤ ε / 4 →
      |x - 1| ≤ ε := by
    intro x hx
    have h1 : ‖(x : ℂ) - (Pf : ℂ) * ((∑' d, gTerm (primorial w) L b R d : ℝ) : ℂ)‖ ≤
        ε / 4 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hx
    have hx1 : |x - 1| = ‖(x : ℂ) - 1‖ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hx1]
    calc ‖(x : ℂ) - 1‖
        ≤ ‖(x : ℂ) - (Pf : ℂ) * ((∑' d, gTerm (primorial w) L b R d : ℝ) : ℂ)‖ +
          (‖(Pf : ℂ) * ((∑' d, gTerm (primorial w) L b R d : ℝ) : ℂ) - (Pf : ℂ) * T‖ +
          (‖(Pf : ℂ) * T - (cChi : ℂ)⁻¹ ^ m * dInt (Real.sqrt (Real.log R)) ^ m‖ +
            ‖(cChi : ℂ)⁻¹ ^ m * dInt (Real.sqrt (Real.log R)) ^ m - 1‖)) :=
          (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le_rfl
            ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
              (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))))
      _ ≤ ε / 4 + (ε / 4 + (ε / 4 + ε / 4)) := by gcongr
      _ = ε := by ring
  -- the box average (Eq. (28) to (29))
  refine hfinal _ ?_
  rw [sum_prod_smoothDivisorSum_eq, ← hPf, mul_div_assoc, ← sum_box_eq_tsum (primorial w) L b hR1,
    ← mul_sub, abs_mul, abs_of_nonneg hPf0]
  have hℓR : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR0).trans (by linarith)
  rw [div_le_iff₀ hε] at hRt
  calc Pf * |_| ≤ (cChi⁻¹ ^ m * Real.log R ^ m) * (t / R ^ (6 * m + 1)) :=
        mul_le_mul hPfle (abs_avg_sub_main_le (primorial w) L b hR1.le a S hS) (abs_nonneg _)
          (by positivity)
    _ ≤ (cChi⁻¹ ^ m * R ^ m) * (t / R ^ (6 * m + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hlog0.le hℓR m) (by positivity)) (by positivity)
    _ = cChi⁻¹ ^ m * t / R / R ^ (5 * m) := by
        rw [show R ^ (6 * m + 1) = R ^ m * R ^ (5 * m) * R by ring]
        field_simp
    _ ≤ cChi⁻¹ ^ m * t / R := div_le_self (by positivity) (one_le_pow₀ hR1.le)
    _ ≤ ε / 4 := by
        rw [div_le_iff₀ hR0]
        linarith

end

end MathlibExt.NumberTheory.GreenTao
