/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.CDF

/-!
# Sums of independent exponential variables with distinct rates

Let `W 0, …, W (n - 1)` be independent exponential variables with positive pairwise distinct
rates `u 0, …, u (n - 1)`. Their sum `τ_n = W 0 + ⋯ + W (n - 1)` has the hypoexponential law,
with density

$$f_n(x) = \sum_{i < n} \Big(\prod_{j < n,\ j \ne i} \frac{u_j}{u_j - u_i}\Big)\, u_i\,
e^{-u_i x} \qquad (x \ge 0).$$

Read `W i` as the time a walk spends in phase `i` before it moves to phase `i + 1`, so that `τ_l`
is the time at which it enters phase `l` (`τ_0 = 0`). The walk is in phase `l` at time `t ≥ 0`
with probability

$$p_l(t) = P(\tau_l \le t < \tau_{l+1}) = \Big(\prod_{i=0}^{l-1} u_i\Big) \sum_{i=0}^{l}
\frac{e^{-u_i t}}{\prod_{j \le l,\ j \ne i} (u_j - u_i)},$$

and for small nonnegative pairwise distinct rates `p_l(t)` is the Armitage–Doll power law
`(∏_{i < l} u_i) t^l / l!` up to an error of order `‖u‖^{l+1}`, with the explicit two-sided bound
`e^{-m t} A ≤ p_l(t) ≤ A` for `A = (∏_{i < l} u_i) t^l / l!` and pairwise distinct rates in
`[0, m]`.

## Main definitions

* `ProbabilityTheory.hypoexpCoeff u n i`: the partial-fraction coefficient
  `∏_{j < n, j ≠ i} u j / (u j - u i)`.
* `ProbabilityTheory.hypoexpPDFReal u n`, `hypoexpPDF u n`, `hypoexpMeasure u n`: the
  hypoexponential density and law.
* `ProbabilityTheory.hypoexpOccupancy u l t`: the occupancy probability `p_l(t)`.

## Main results

* `ProbabilityTheory.hasLaw_sum_hypoexpMeasure`: the sum of independent exponential variables
  with positive pairwise distinct rates has the law `hypoexpMeasure`.
* `ProbabilityTheory.measure_sum_le_lt_sum_eq_hypoexpOccupancy`: `P(τ_l ≤ t < τ_{l+1}) = p_l(t)`.
* `ProbabilityTheory.hypoexpPDFReal_succ_eq_mul_hypoexpOccupancy`: `f_{l+1}(t) = u_l p_l(t)`.
* `ProbabilityTheory.hypoexpOccupancy_bounds`, `hypoexpOccupancy_armitageDoll`,
  `isBigO_hypoexpOccupancy_sub`: the Armitage–Doll power law with an explicit remainder.
* `ProbabilityTheory.integral_hypoexpMeasure_eq`: integrals against the hypoexponential law.

The proofs go by induction on the number of phases: the density of `τ_{l+1} + W (l + 1)` is the
convolution of `f_{l+1}` with an exponential density, and the partial-fraction identity
`∏_{j ≤ l} 1 / (u j - z) = ∑_{i ≤ l} (∏_{j ≤ l, j ≠ i} 1 / (u j - u i)) / (u i - z)` turns it into
`f_{l+2}`.

## References

* R. Zhang, I. Bozic, "Accumulation of Oncogenic Mutations During Progression from Healthy
  Tissue to Cancer", *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2 (the
  density of `τ'_{l+1}` and Equation (A6)), <https://doi.org/10.1007/s11538-024-01372-3>.
* P. Armitage, R. Doll, "The age distribution of cancer and a multi-stage theory of
  carcinogenesis", *British Journal of Cancer* 8 (1954), 1–12.
-/

open MeasureTheory Finset Real

open scoped ENNReal

namespace ProbabilityTheory

@[expose] public section

noncomputable section

/-- The partial-fraction weight `∏_{j < n, j ≠ i} 1 / (u j - u i)`. -/
private def hypoexpWeight (u : ℕ → ℝ) (n i : ℕ) : ℝ :=
  ∏ j ∈ (range n).erase i, (u j - u i)⁻¹

private lemma prod_erase_range_succ_of_lt {f : ℕ → ℝ} {n i : ℕ} (hi : i < n) :
    ∏ j ∈ (range (n + 1)).erase i, f j = f n * ∏ j ∈ (range n).erase i, f j := by
  rw [range_add_one, erase_insert_of_ne (by omega : n ≠ i), prod_insert (by simp)]

private lemma prod_erase_range_succ_self (f : ℕ → ℝ) (n : ℕ) :
    ∏ j ∈ (range (n + 1)).erase n, f j = ∏ j ∈ range n, f j := by
  rw [range_add_one, erase_insert (by simp)]

private lemma hypoexpWeight_succ_of_lt (u : ℕ → ℝ) {n i : ℕ} (hi : i < n) :
    hypoexpWeight u (n + 1) i = (u n - u i)⁻¹ * hypoexpWeight u n i :=
  prod_erase_range_succ_of_lt hi

private lemma hypoexpWeight_succ_self (u : ℕ → ℝ) (n : ℕ) :
    hypoexpWeight u (n + 1) n = ∏ j ∈ range n, (u j - u n)⁻¹ :=
  prod_erase_range_succ_self _ n

private lemma ne_of_injOn {u : ℕ → ℝ} {n i j : ℕ} (hu : Set.InjOn u (range n : Set ℕ))
    (hi : i < n) (hj : j < n) (hij : i ≠ j) : u i ≠ u j := fun h ↦
  hij (hu (by simpa using hi) (by simpa using hj) h)

/-- Partial fractions: `∏_{j ≤ n} 1 / (u j - z) = ∑_{i ≤ n} w_i / (u i - z)` for pairwise
distinct `u 0, …, u n` and `z` different from all of them. -/
private lemma prod_inv_sub_eq_sum (u : ℕ → ℝ) :
    ∀ (n : ℕ) (z : ℝ), Set.InjOn u (range (n + 1) : Set ℕ) → (∀ j < n + 1, u j ≠ z) →
      ∏ j ∈ range (n + 1), (u j - z)⁻¹ =
        ∑ i ∈ range (n + 1), hypoexpWeight u (n + 1) i * (u i - z)⁻¹ := by
  intro n
  induction n with
  | zero =>
    intro z _ _
    simp [hypoexpWeight]
  | succ n ih =>
    intro z hu hz
    have hu' : Set.InjOn u (range (n + 1) : Set ℕ) :=
      hu.mono (by simp)
    have hv : ∀ j < n + 1, u j ≠ u (n + 1) := fun j hj ↦
      ne_of_injOn hu (by omega) (by omega) (by omega)
    have hlast := ih (u (n + 1)) hu' hv
    rw [prod_range_succ, ih z hu' (fun j hj ↦ hz j (by omega)), sum_range_succ (n := n + 1),
      hypoexpWeight_succ_self, hlast, sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' : i < n + 1 := mem_range.1 hi
    rw [hypoexpWeight_succ_of_lt u hi']
    have h1 : u i - z ≠ 0 := sub_ne_zero.2 (hz i (by omega))
    have h2 : u (n + 1) - z ≠ 0 := sub_ne_zero.2 (hz (n + 1) (by omega))
    have h3 : u i - u (n + 1) ≠ 0 := sub_ne_zero.2 (hv i hi')
    have h4 : u (n + 1) - u i ≠ 0 := sub_ne_zero.2 (hv i hi').symm
    field_simp
    ring

/-- The weights of at least two pairwise distinct nodes sum to `0`. -/
private lemma sum_hypoexpWeight_eq_zero (u : ℕ → ℝ) (n : ℕ)
    (hu : Set.InjOn u (range (n + 1 + 1) : Set ℕ)) :
    ∑ i ∈ range (n + 1 + 1), hypoexpWeight u (n + 1 + 1) i = 0 := by
  have hu' : Set.InjOn u (range (n + 1) : Set ℕ) := hu.mono (by simp)
  have hv : ∀ j < n + 1, u j ≠ u (n + 1) := fun j hj ↦
    ne_of_injOn hu (by omega) (by omega) (by omega)
  rw [sum_range_succ, hypoexpWeight_succ_self, prod_inv_sub_eq_sum u n _ hu' hv,
    ← sum_add_distrib]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [hypoexpWeight_succ_of_lt u (mem_range.1 hi), ← neg_sub (u (n + 1)) (u i), inv_neg]
  ring

/-- The kernel `K_l(t) = ∑_{i ≤ l} w_i e^{-u_i t}`, the divided difference of `x ↦ e^{-t x}` at
`u 0, …, u l` times `(-1) ^ l`. -/
private def hypoexpKernel (u : ℕ → ℝ) (l : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range (l + 1), hypoexpWeight u (l + 1) i * exp (-(u i * t))

private lemma continuous_hypoexpKernel (u : ℕ → ℝ) (l : ℕ) : Continuous (hypoexpKernel u l) := by
  unfold hypoexpKernel
  fun_prop

private lemma hypoexpKernel_zero (u : ℕ → ℝ) (t : ℝ) : hypoexpKernel u 0 t = exp (-(u 0 * t)) := by
  simp [hypoexpKernel, hypoexpWeight]

private lemma integral_exp_mul_exp {a v : ℝ} (h : a ≠ v) (x : ℝ) :
    ∫ y in (0 : ℝ)..x, exp (-(a * y)) * exp (-(v * (x - y))) =
      (exp (-(a * x)) - exp (-(v * x))) / (v - a) := by
  have hva : v - a ≠ 0 := sub_ne_zero.2 h.symm
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) x, HasDerivAt
      (fun y ↦ exp (-(a * y)) * exp (-(v * (x - y))) / (v - a))
      (exp (-(a * y)) * exp (-(v * (x - y)))) y := by
    intro y _
    have h1 : HasDerivAt (fun y ↦ exp (-(a * y))) (exp (-(a * y)) * (-(a * 1))) y :=
      ((hasDerivAt_id y).const_mul a).neg.exp
    have h2 : HasDerivAt (fun y ↦ exp (-(v * (x - y)))) (exp (-(v * (x - y))) * (-(v * (-1)))) y :=
      (((hasDerivAt_id y).const_sub x).const_mul v).neg.exp
    convert (h1.mul h2).div_const (v - a) using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, neg_zero, exp_zero, sub_zero, mul_one, one_mul]
  ring

private lemma hypoexpKernel_succ (u : ℕ → ℝ) (l : ℕ)
    (hu : Set.InjOn u (range (l + 1 + 1) : Set ℕ)) (x : ℝ) :
    hypoexpKernel u (l + 1) x =
      ∫ y in (0 : ℝ)..x, hypoexpKernel u l y * exp (-(u (l + 1) * (x - y))) := by
  have hv : ∀ i < l + 1, u i ≠ u (l + 1) := fun i hi ↦
    ne_of_injOn hu (by omega) (by omega) (by omega)
  have hR : ∫ y in (0 : ℝ)..x, hypoexpKernel u l y * exp (-(u (l + 1) * (x - y))) =
      ∑ i ∈ range (l + 1), hypoexpWeight u (l + 1) i *
        ((exp (-(u i * x)) - exp (-(u (l + 1) * x))) / (u (l + 1) - u i)) := by
    simp_rw [hypoexpKernel, sum_mul]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦
      (by fun_prop : Continuous _).intervalIntegrable _ _]
    refine sum_congr rfl fun i hi ↦ ?_
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_exp (hv i (mem_range.1 hi))]
  rw [hR, hypoexpKernel]
  have h0 := sum_hypoexpWeight_eq_zero u l hu
  rw [sum_range_succ] at h0
  rw [sum_range_succ, eq_neg_of_add_eq_zero_right h0, neg_mul, sum_mul, ← sub_eq_add_neg,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : i < l + 1 := mem_range.1 hi
  rw [hypoexpWeight_succ_of_lt u hi']
  have h4 : u (l + 1) - u i ≠ 0 := sub_ne_zero.2 (hv i hi').symm
  field_simp

/-- Two-sided bound `e^{-m t} t^l / l! ≤ K_l(t) ≤ t^l / l!` for rates in `[0, m]`. -/
private lemma hypoexpKernel_bounds (u : ℕ → ℝ) {m : ℝ} :
    ∀ l, Set.InjOn u (range (l + 1) : Set ℕ) → (∀ i < l + 1, 0 ≤ u i ∧ u i ≤ m) →
      ∀ t, 0 ≤ t → exp (-(m * t)) * (t ^ l / l.factorial) ≤ hypoexpKernel u l t ∧
        hypoexpKernel u l t ≤ t ^ l / l.factorial := by
  intro l
  induction l with
  | zero =>
    intro _ hum t ht
    rw [hypoexpKernel_zero]
    obtain ⟨h0, hm⟩ := hum 0 (by omega)
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact ⟨exp_le_exp.2 (by nlinarith), exp_le_one_iff.2 (by nlinarith)⟩
  | succ l ih =>
    intro hu hum t ht
    have hu' : Set.InjOn u (range (l + 1) : Set ℕ) := hu.mono (by simp)
    have ih' := ih hu' (fun i hi ↦ hum i (by omega))
    obtain ⟨hv0, hvm⟩ := hum (l + 1) (by omega)
    have hint : ∫ y in (0 : ℝ)..t, y ^ l / (l.factorial : ℝ) =
        t ^ (l + 1) / ((l + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [hypoexpKernel_succ u l hu t]
    have hcont : Continuous fun y ↦ hypoexpKernel u l y * exp (-(u (l + 1) * (t - y))) := by
      have := continuous_hypoexpKernel u l
      fun_prop
    constructor
    · rw [← hint, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht
        ((by fun_prop : Continuous _).intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
        fun y hy ↦ ?_
      obtain ⟨hlo, -⟩ := ih' y hy.1
      have hlo0 : 0 ≤ exp (-(m * y)) * (y ^ l / (l.factorial : ℝ)) :=
        mul_nonneg (exp_pos _).le (div_nonneg (pow_nonneg hy.1 _) (Nat.cast_nonneg _))
      have hexp : exp (-(m * (t - y))) ≤ exp (-(u (l + 1) * (t - y))) :=
        exp_le_exp.2 (by nlinarith [hy.2])
      calc exp (-(m * t)) * (y ^ l / (l.factorial : ℝ))
          = exp (-(m * y)) * (y ^ l / (l.factorial : ℝ)) * exp (-(m * (t - y))) := by
            rw [mul_right_comm, ← exp_add]
            ring_nf
        _ ≤ hypoexpKernel u l y * exp (-(u (l + 1) * (t - y))) :=
            mul_le_mul hlo hexp (exp_pos _).le (hlo0.trans hlo)
    · rw [← hint]
      refine intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun y hy ↦ ?_
      obtain ⟨hlo, hhi⟩ := ih' y hy.1
      have hK : 0 ≤ hypoexpKernel u l y :=
        (mul_nonneg (exp_pos _).le (div_nonneg (pow_nonneg hy.1 _) (Nat.cast_nonneg _))).trans hlo
      exact (mul_le_of_le_one_right hK (exp_le_one_iff.2 (by nlinarith [hy.2]))).trans hhi

private lemma hypoexpKernel_nonneg (u : ℕ → ℝ) (l : ℕ) (hinj : Set.InjOn u (range (l + 1) : Set ℕ))
    (hu : ∀ i < l + 1, 0 ≤ u i) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hypoexpKernel u l t := by
  have hm : ∀ i < l + 1, 0 ≤ u i ∧ u i ≤ ∑ j ∈ range (l + 1), u j := fun i hi ↦
    ⟨hu i hi, single_le_sum (fun j hj ↦ hu j (mem_range.1 hj)) (mem_range.2 hi)⟩
  exact (mul_nonneg (exp_pos _).le (div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _))).trans
    (hypoexpKernel_bounds u l hinj hm t ht).1

/-! ### The hypoexponential density and the occupancy probability -/

/-- **Partial-fraction coefficient of the hypoexponential law.** For rates `u 0, …, u (n - 1)`
and an index `i < n`,

$$c^{(n)}_i = \prod_{j < n,\ j \ne i} \frac{u_j}{u_j - u_i}.$$

For pairwise distinct rates these are the coefficients of the partial-fraction expansion
`∏_{j < n} u j / (u j + s) = ∑_{i < n} c^{(n)}_i u i / (u i + s)` of the Laplace transform of a sum
of independent exponential variables with these rates. The definition is evaluated at any real
rates; when two rates coincide, Lean's convention `a / 0 = 0` applies to the factor concerned. -/
def hypoexpCoeff (u : ℕ → ℝ) (n i : ℕ) : ℝ :=
  ∏ j ∈ (range n).erase i, u j / (u j - u i)

/-- **The hypoexponential density.** For rates `u 0, …, u (n - 1)`,

$$f_n(x) = \sum_{i < n} \Big(\prod_{j < n,\ j \ne i} \frac{u_j}{u_j - u_i}\Big)\, u_i\,
e^{-u_i x} \quad (x \ge 0), \qquad f_n(x) = 0 \quad (x < 0).$$

For `n ≥ 1` positive pairwise distinct rates it is the density of a sum of `n` independent
exponential variables with rates `u 0, …, u (n - 1)`
(`ProbabilityTheory.hasLaw_sum_hypoexpMeasure`); for `n = 1` it is the exponential density
`u 0 e^{-u 0 x}`. The definition is evaluated at any real rates and any `n` (`f_0 = 0`).

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2,
density of `τ'_{l+1}` (with `n = l + 1`). -/
def hypoexpPDFReal (u : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then ∑ i ∈ range n, hypoexpCoeff u n i * u i * exp (-(u i * x)) else 0

/-- **The hypoexponential density as an extended nonnegative real function.** The density
`hypoexpPDFReal u n` read in `ℝ≥0∞` through `ENNReal.ofReal`, which sends negative values to `0`;
for nonnegative pairwise distinct rates it takes no negative value
(`ProbabilityTheory.hypoexpPDFReal_nonneg`), so nothing is lost. -/
def hypoexpPDF (u : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (hypoexpPDFReal u n x)

/-- **The hypoexponential law** with rates `u 0, …, u (n - 1)`: the measure on `ℝ` with density
`hypoexpPDF u n` with respect to Lebesgue measure. For `n ≥ 1` positive pairwise distinct rates
it is the law of a sum of `n` independent exponential variables with these rates
(`ProbabilityTheory.hasLaw_sum_hypoexpMeasure`), and hence a probability measure. -/
def hypoexpMeasure (u : ℕ → ℝ) (n : ℕ) : Measure ℝ :=
  volume.withDensity (hypoexpPDF u n)

/-- **Occupancy probability of a phase.** For rates `u 0, …, u l` and a time `t`,

$$p_l(t) = \Big(\prod_{i=0}^{l-1} u_i\Big) \sum_{i=0}^{l}
\frac{e^{-u_i t}}{\prod_{j \le l,\ j \ne i} (u_j - u_i)}.$$

For positive pairwise distinct rates and `t ≥ 0` it is the probability `P(τ_l ≤ t < τ_{l+1})`
that a walk which leaves phase `i` after an independent exponential time of rate `u i` is in phase
`l` at time `t`, where `τ_l` is the sum of the first `l` waiting times
(`ProbabilityTheory.measure_sum_le_lt_sum_eq_hypoexpOccupancy`). For `l = 0` it is `e^{-u_0 t}`.
The definition is evaluated at any real rates and times, with `a / 0 = 0` when two rates
coincide.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2,
Equations (A5) and (A6). -/
def hypoexpOccupancy (u : ℕ → ℝ) (l : ℕ) (t : ℝ) : ℝ :=
  (∏ i ∈ range l, u i) *
    ∑ i ∈ range (l + 1), exp (-(u i * t)) / ∏ j ∈ (range (l + 1)).erase i, (u j - u i)

private lemma hypoexpOccupancy_eq_kernel (u : ℕ → ℝ) (l : ℕ) (t : ℝ) :
    hypoexpOccupancy u l t = (∏ i ∈ range l, u i) * hypoexpKernel u l t := by
  rw [hypoexpOccupancy, hypoexpKernel]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hypoexpWeight, prod_inv_distrib, div_eq_mul_inv, mul_comm]

private lemma hypoexpCoeff_mul (u : ℕ → ℝ) {n i : ℕ} (hi : i < n) :
    hypoexpCoeff u n i * u i = (∏ j ∈ range n, u j) * hypoexpWeight u n i := by
  rw [hypoexpCoeff, hypoexpWeight]
  simp_rw [div_eq_mul_inv]
  rw [prod_mul_distrib, mul_right_comm, prod_erase_mul _ _ (mem_range.2 hi)]

private lemma hypoexpPDFReal_of_nonneg_eq (u : ℕ → ℝ) (l : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    hypoexpPDFReal u (l + 1) x = (∏ j ∈ range (l + 1), u j) * hypoexpKernel u l x := by
  rw [hypoexpPDFReal, ite_eq_left hx, hypoexpKernel, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [hypoexpCoeff_mul u (mem_range.1 hi), mul_assoc]

lemma hypoexpPDFReal_of_neg (u : ℕ → ℝ) (n : ℕ) {x : ℝ} (hx : x < 0) :
    hypoexpPDFReal u n x = 0 := by
  rw [hypoexpPDFReal, ite_eq_right (not_le.2 hx)]

/-- **The occupancy probability is the density of the next arrival divided by its rate.** For
`x ≥ 0`, `f_{l+1}(x) = u_l p_l(x)`: the hypoexponential density of `τ_{l+1}` is the rate `u l` of
leaving phase `l` times the occupancy probability `p_l(x)` of that phase. -/
lemma hypoexpPDFReal_succ_eq_mul_hypoexpOccupancy (u : ℕ → ℝ) (l : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    hypoexpPDFReal u (l + 1) x = u l * hypoexpOccupancy u l x := by
  rw [hypoexpPDFReal_of_nonneg_eq u l hx, hypoexpOccupancy_eq_kernel, prod_range_succ]
  ring

lemma measurable_hypoexpPDFReal (u : ℕ → ℝ) (n : ℕ) : Measurable (hypoexpPDFReal u n) := by
  unfold hypoexpPDFReal
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

/-- **The occupancy probability is nonnegative.** For nonnegative pairwise distinct rates
`u 0, …, u l` and `t ≥ 0`, `0 ≤ p_l(t)`. -/
lemma hypoexpOccupancy_nonneg (u : ℕ → ℝ) (l : ℕ) (hinj : Set.InjOn u (range (l + 1) : Set ℕ))
    (hu : ∀ i < l + 1, 0 ≤ u i) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hypoexpOccupancy u l t := by
  rw [hypoexpOccupancy_eq_kernel]
  exact mul_nonneg (prod_nonneg fun i hi ↦ hu i (by simp at hi; omega))
    (hypoexpKernel_nonneg u l hinj hu ht)

/-- **Small-rate bounds for the occupancy probability.** Let `u 0, …, u l` be pairwise distinct
and lie in `[0, m]`, and let `t ≥ 0`. Then, with the Armitage–Doll leading term
`A = (∏_{i < l} u_i) t^l / l!`,

$$e^{-m t} A \le p_l(t) \le A.$$

In particular `p_l(t) ≥ 0`, and `p_l(t) = A + O(‖u‖^{l+1})` as the rates tend to `0`
(`ProbabilityTheory.isBigO_hypoexpOccupancy_sub`).

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Results,
"Population Sizes", Equation (2), and Appendix A.2, Equation (A6). -/
theorem hypoexpOccupancy_bounds (u : ℕ → ℝ) (l : ℕ) (hinj : Set.InjOn u (range (l + 1) : Set ℕ))
    {m : ℝ} (hu : ∀ i < l + 1, 0 ≤ u i ∧ u i ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    exp (-(m * t)) * ((∏ i ∈ range l, u i) * t ^ l / l.factorial) ≤ hypoexpOccupancy u l t ∧
      hypoexpOccupancy u l t ≤ (∏ i ∈ range l, u i) * t ^ l / l.factorial := by
  have hP : 0 ≤ ∏ i ∈ range l, u i := prod_nonneg fun i hi ↦ (hu i (by simp at hi; omega)).1
  obtain ⟨hlo, hhi⟩ := hypoexpKernel_bounds u l hinj hu t ht
  rw [hypoexpOccupancy_eq_kernel]
  constructor
  · calc exp (-(m * t)) * ((∏ i ∈ range l, u i) * t ^ l / l.factorial)
        = (∏ i ∈ range l, u i) * (exp (-(m * t)) * (t ^ l / l.factorial)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hP
  · calc (∏ i ∈ range l, u i) * hypoexpKernel u l t
        ≤ (∏ i ∈ range l, u i) * (t ^ l / l.factorial) := mul_le_mul_of_nonneg_left hhi hP
      _ = _ := by ring

/-- **The Armitage–Doll power law, with an explicit remainder.** Let `u 0, …, u l` be pairwise
distinct and lie in `[0, m]`, and let `t ≥ 0`. The occupancy probability differs from the leading
term `A = (∏_{i < l} u_i) t^l / l!` by

$$0 \le A - p_l(t) \le \Big(\prod_{i < l} u_i\Big)\, \frac{m\, t^{l+1}}{l!}
\le \frac{m^{l+1} t^{l+1}}{l!},$$

so `p_l(t) = (∏_{i < l} u_i) t^l / l! + O(‖u‖^{l+1})` as the rates tend to `0`, where `‖u‖` is
the largest rate (take `m = ‖u‖`).

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Results,
"Population Sizes", Equation (2), and Appendix A.2, Equation (A6). -/
theorem hypoexpOccupancy_armitageDoll (u : ℕ → ℝ) (l : ℕ)
    (hinj : Set.InjOn u (range (l + 1) : Set ℕ)) {m : ℝ} (hu : ∀ i < l + 1, 0 ≤ u i ∧ u i ≤ m)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (∏ i ∈ range l, u i) * t ^ l / l.factorial - hypoexpOccupancy u l t ∧
      (∏ i ∈ range l, u i) * t ^ l / l.factorial - hypoexpOccupancy u l t ≤
        (∏ i ∈ range l, u i) * (m * t ^ (l + 1) / l.factorial) ∧
      (∏ i ∈ range l, u i) * (m * t ^ (l + 1) / l.factorial) ≤
        m ^ (l + 1) * t ^ (l + 1) / l.factorial := by
  obtain ⟨hlo, hhi⟩ := hypoexpOccupancy_bounds u l hinj hu ht
  have hm : 0 ≤ m := (hu 0 (by omega)).1.trans (hu 0 (by omega)).2
  have hP : 0 ≤ ∏ i ∈ range l, u i := prod_nonneg fun i hi ↦ (hu i (by simp at hi; omega)).1
  have hPm : ∏ i ∈ range l, u i ≤ m ^ l := by
    calc ∏ i ∈ range l, u i ≤ ∏ _i ∈ range l, m :=
          Finset.prod_le_prod₀ (fun i hi ↦ (hu i (by simp at hi; omega)).1)
            fun i hi ↦ (hu i (by simp at hi; omega)).2
      _ = m ^ l := by rw [prod_const, card_range]
  refine ⟨by linarith, ?_, ?_⟩
  · have h1 : 1 - m * t ≤ exp (-(m * t)) := by linarith [add_one_le_exp (-(m * t))]
    have hA : 0 ≤ (∏ i ∈ range l, u i) * t ^ l / l.factorial := by positivity
    calc (∏ i ∈ range l, u i) * t ^ l / l.factorial - hypoexpOccupancy u l t
        ≤ (∏ i ∈ range l, u i) * t ^ l / l.factorial -
            exp (-(m * t)) * ((∏ i ∈ range l, u i) * t ^ l / l.factorial) := by linarith
      _ ≤ (∏ i ∈ range l, u i) * t ^ l / l.factorial -
            (1 - m * t) * ((∏ i ∈ range l, u i) * t ^ l / l.factorial) := by nlinarith
      _ = _ := by ring
  · calc (∏ i ∈ range l, u i) * (m * t ^ (l + 1) / l.factorial)
        ≤ m ^ l * (m * t ^ (l + 1) / l.factorial) :=
          mul_le_mul_of_nonneg_right hPm (by positivity)
      _ = _ := by ring

/-- **The Armitage–Doll power law as a small-rate asymptotic.** Fix `l` and `t ≥ 0`. As the rate
vector `v = (u 0, …, u l)` tends to `0` through vectors with nonnegative pairwise distinct
entries,

$$p_l(t) = \Big(\prod_{i < l} u_i\Big) \frac{t^l}{l!} + O\big(\|v\|^{l+1}\big),$$

with `‖v‖ = max_i |u i|`; the implied constant is `t^{l+1} / l!`. Here the rates are the entries
of `v`, extended by `0` beyond index `l`.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Results,
"Population Sizes", Equation (2), and Appendix A.2, Equation (A6). -/
theorem isBigO_hypoexpOccupancy_sub (l : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (fun v : Fin (l + 1) → ℝ ↦
        (∏ i ∈ range l, (fun i : ℕ ↦ if h : i < l + 1 then v ⟨i, h⟩ else 0) i) * t ^ l /
            l.factorial -
          hypoexpOccupancy (fun i : ℕ ↦ if h : i < l + 1 then v ⟨i, h⟩ else 0) l t)
      =O[nhdsWithin 0 {v | (∀ i, 0 ≤ v i) ∧ Function.Injective v}]
      fun v ↦ ‖v‖ ^ (l + 1) := by
  refine Asymptotics.IsBigO.of_bound (t ^ (l + 1) / l.factorial) ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  obtain ⟨hv0, hinj⟩ := hv
  set u : ℕ → ℝ := fun i ↦ if h : i < l + 1 then v ⟨i, h⟩ else 0 with hudef
  have huv : ∀ i (hi : i < l + 1), u i = v ⟨i, hi⟩ := fun i hi ↦ by
    rw [hudef]
    exact dite_eq_left hi
  have hinj' : Set.InjOn u (range (l + 1) : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < l + 1 := by simpa using hi
    have hj' : j < l + 1 := by simpa using hj
    rw [huv i hi', huv j hj'] at hij
    exact congrArg Fin.val (hinj hij)
  have hu : ∀ i < l + 1, 0 ≤ u i ∧ u i ≤ ‖v‖ := fun i hi ↦ by
    rw [huv i hi]
    exact ⟨hv0 _, (le_abs_self _).trans (norm_le_pi_norm v ⟨i, hi⟩)⟩
  obtain ⟨h0, h1, h2⟩ := hypoexpOccupancy_armitageDoll u l hinj' hu ht
  rw [Real.norm_eq_abs, abs_of_nonneg h0, norm_pow, norm_norm]
  calc _ ≤ ‖v‖ ^ (l + 1) * t ^ (l + 1) / l.factorial := h1.trans h2
    _ = t ^ (l + 1) / l.factorial * ‖v‖ ^ (l + 1) := by ring

/-- **The hypoexponential density is nonnegative.** For nonnegative pairwise distinct rates
`u 0, …, u (n - 1)` and every real `x`, `0 ≤ f_n(x)`. -/
lemma hypoexpPDFReal_nonneg (u : ℕ → ℝ) {n : ℕ} (hu : ∀ i < n, 0 ≤ u i)
    (hinj : Set.InjOn u (range n : Set ℕ)) (x : ℝ) : 0 ≤ hypoexpPDFReal u n x := by
  by_cases hx : 0 ≤ x
  · cases n with
    | zero => simp [hypoexpPDFReal]
    | succ l =>
      rw [hypoexpPDFReal_of_nonneg_eq u l hx]
      exact mul_nonneg (prod_nonneg fun i hi ↦ hu i (mem_range.1 hi))
        (hypoexpKernel_nonneg u l hinj hu hx)
  · rw [hypoexpPDFReal_of_neg u n (not_le.1 hx)]

/-- **Integrals against the hypoexponential law.** For nonnegative pairwise distinct rates
`u 0, …, u (n - 1)` and every real function `g`,
`∫ g d(hypoexpMeasure u n) = ∫_{(0, ∞)} (∑_{i < n} c^{(n)}_i u_i e^{-u_i x}) g(x) dx`, both sides
being `0` when `g` is not integrable. -/
theorem integral_hypoexpMeasure_eq (u : ℕ → ℝ) {n : ℕ} (hu : ∀ i < n, 0 ≤ u i)
    (hinj : Set.InjOn u (range n : Set ℕ)) (g : ℝ → ℝ) :
    ∫ x, g x ∂hypoexpMeasure u n =
      ∫ x in Set.Ioi 0, (∑ i ∈ range n, hypoexpCoeff u n i * u i * exp (-(u i * x))) * g x := by
  rw [hypoexpMeasure, integral_withDensity_eq_integral_toReal_smul (f := hypoexpPDF u n)
    (ENNReal.measurable_ofReal.comp (measurable_hypoexpPDFReal u n))
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [hypoexpPDF, ENNReal.toReal_ofReal (hypoexpPDFReal_nonneg u hu hinj _), smul_eq_mul]
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  congr 1
  funext x
  by_cases hx : 0 ≤ x
  · rw [Set.indicator_of_mem (show x ∈ Set.Ici 0 from hx), hypoexpPDFReal, ite_eq_left hx]
  · rw [Set.indicator_of_notMem (show x ∉ Set.Ici 0 from hx),
      hypoexpPDFReal_of_neg _ _ (not_le.1 hx), zero_mul]

/-! ### Sums of independent exponential variables -/

/-- `∫⁻ f_{m+1}(x) 1_{x ≤ t} e^{-u_{m+1} (t - x)} dx = (∏_{i ≤ m} u_i) K_{m+1}(t)` for `t ≥ 0`. -/
private lemma lintegral_hypoexpPDF_mul_exp (u : ℕ → ℝ) (m : ℕ) (hu : ∀ i < m + 1 + 1, 0 ≤ u i)
    (hinj : Set.InjOn u (range (m + 1 + 1) : Set ℕ)) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x, hypoexpPDF u (m + 1) x *
        (Set.Iic t).indicator (fun x ↦ ENNReal.ofReal (exp (-(u (m + 1) * (t - x))))) x =
      ENNReal.ofReal ((∏ i ∈ range (m + 1), u i) * hypoexpKernel u (m + 1) t) := by
  have hinj' : Set.InjOn u (range (m + 1) : Set ℕ) := hinj.mono (by simp)
  have hP : 0 ≤ ∏ i ∈ range (m + 1), u i := prod_nonneg fun i hi ↦ hu i (by simp at hi; omega)
  have hpt : ∀ x, hypoexpPDF u (m + 1) x *
      (Set.Iic t).indicator (fun x ↦ ENNReal.ofReal (exp (-(u (m + 1) * (t - x))))) x =
      (Set.Icc 0 t).indicator (fun x ↦ ENNReal.ofReal ((∏ i ∈ range (m + 1), u i) *
        (hypoexpKernel u m x * exp (-(u (m + 1) * (t - x)))))) x := by
    intro x
    by_cases hx : 0 ≤ x
    · by_cases hxt : x ≤ t
      · rw [hypoexpPDF, hypoexpPDFReal_of_nonneg_eq u m hx, Set.indicator_of_mem hxt,
          Set.indicator_of_mem (show x ∈ Set.Icc 0 t from ⟨hx, hxt⟩), ← ENNReal.ofReal_mul
            (mul_nonneg hP (hypoexpKernel_nonneg u m hinj' (fun i hi ↦ hu i (by omega)) hx))]
        congr 1
        ring
      · rw [Set.indicator_of_notMem (by simpa using hxt), mul_zero,
          Set.indicator_of_notMem (by simp [hxt])]
    · rw [hypoexpPDF, hypoexpPDFReal_of_neg _ _ (not_le.1 hx), ENNReal.ofReal_zero, zero_mul,
        Set.indicator_of_notMem (by simp [hx])]
  simp_rw [hpt]
  have hcont : Continuous fun x ↦ (∏ i ∈ range (m + 1), u i) *
      (hypoexpKernel u m x * exp (-(u (m + 1) * (t - x)))) := by
    have := continuous_hypoexpKernel u m
    fun_prop
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
    hcont.integrableOn_Icc]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_const_mul, ← hypoexpKernel_succ u m hinj t]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg hP (mul_nonneg
      (hypoexpKernel_nonneg u m hinj' (fun i hi ↦ hu i (by omega)) hx.1) (exp_pos _).le)

/-- The density of `τ_{m+1} + W` with `W ∼ Exp(u_{m+1})` independent is `f_{m+2}`. -/
private lemma lconvolution_hypoexpPDF_exponentialPDF (u : ℕ → ℝ) (m : ℕ)
    (hu : ∀ i < m + 1 + 1, 0 ≤ u i) (hinj : Set.InjOn u (range (m + 1 + 1) : Set ℕ)) (x : ℝ) :
    ∫⁻ y, hypoexpPDF u (m + 1) y * exponentialPDF (u (m + 1)) (-y + x) =
      hypoexpPDF u (m + 1 + 1) x := by
  by_cases hx : 0 ≤ x
  · have hpt : ∀ y, hypoexpPDF u (m + 1) y * exponentialPDF (u (m + 1)) (-y + x) =
        ENNReal.ofReal (u (m + 1)) * (hypoexpPDF u (m + 1) y *
          (Set.Iic x).indicator (fun y ↦ ENNReal.ofReal (exp (-(u (m + 1) * (x - y))))) y) := by
      intro y
      by_cases hyx : y ≤ x
      · rw [exponentialPDF_of_nonneg (by linarith), Set.indicator_of_mem hyx,
          ENNReal.ofReal_mul (hu (m + 1) (by omega)), show -y + x = x - y by ring]
        ring
      · rw [exponentialPDF_of_neg (by linarith), Set.indicator_of_notMem (by simpa using hyx)]
        simp
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_hypoexpPDF_mul_exp u m hu hinj hx, ← ENNReal.ofReal_mul (hu (m + 1) (by omega)),
      hypoexpPDF, hypoexpPDFReal_of_nonneg_eq u (m + 1) hx, prod_range_succ _ (m + 1)]
    congr 1
    ring
  · have hpt : ∀ y, hypoexpPDF u (m + 1) y * exponentialPDF (u (m + 1)) (-y + x) = 0 := by
      intro y
      by_cases hy : 0 ≤ y
      · rw [exponentialPDF_of_neg (by linarith), mul_zero]
      · rw [hypoexpPDF, hypoexpPDFReal_of_neg _ _ (not_le.1 hy), ENNReal.ofReal_zero, zero_mul]
    simp_rw [hpt]
    rw [lintegral_zero, hypoexpPDF, hypoexpPDFReal_of_neg _ _ (not_le.1 hx), ENNReal.ofReal_zero]

private lemma expMeasure_eq_withDensity (r : ℝ) :
    expMeasure r = volume.withDensity (exponentialPDF r) :=
  rfl

private lemma expMeasure_Ioi {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) :
    expMeasure r (Set.Ioi s) = ENNReal.ofReal (exp (-(r * s))) := by
  have := isProbabilityMeasure_expMeasure hr
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (exp_pos _).le]
  change (expMeasure r).real (Set.Ioi s) = _
  have huniv : (expMeasure r).real Set.univ = 1 := by simp [measureReal_def]
  rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, huniv,
    ← cdf_eq_real, cdf_expMeasure_eq hr, ite_eq_left hs]
  ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- If `W 0, …, W l` are independent, then `W 0 + ⋯ + W (l - 1)` is independent of `W l`. -/
private lemma indepFun_sum_range_of_iIndepFun {W : ℕ → Ω → ℝ} {l : ℕ}
    (hind : iIndepFun (fun i : Fin (l + 1) ↦ W i) P) (hmeas : ∀ i ≤ l, AEMeasurable (W i) P) :
    IndepFun (∑ i ∈ range l, W i) (W l) P := by
  have h := hind.indepFun_finsetSum_of_notMem₀ (fun i ↦ hmeas i (Nat.lt_succ_iff.1 i.2))
    (s := univ.erase (Fin.last l)) (i := Fin.last l) (by simp)
  have hsum : ∑ j ∈ univ.erase (Fin.last l), W (j : ℕ) = ∑ i ∈ range l, W i := by
    have h1 := sum_erase_add (univ : Finset (Fin (l + 1))) (fun j ↦ W (j : ℕ))
      (mem_univ (Fin.last l))
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ W i) (l + 1), sum_range_succ, Fin.val_last] at h1
    exact add_right_cancel h1
  rw [hsum] at h
  simpa using h

/-- **Sums of independent exponential variables with distinct rates are hypoexponential.** Let
`n ≥ 1`, let `W 0, …, W (n - 1)` be independent real random variables on a probability space, and
suppose that `W i` has the exponential law of rate `u i > 0` for every `i < n`, the rates
`u 0, …, u (n - 1)` being pairwise distinct. Then `W 0 + ⋯ + W (n - 1)` has the hypoexponential
law, with density

$$f_n(x) = \sum_{i < n} \Big(\prod_{j < n,\ j \ne i} \frac{u_j}{u_j - u_i}\Big)\, u_i\,
e^{-u_i x}$$

at `x ≥ 0` and `0` at `x < 0`. Nothing is assumed about `W i` for `i ≥ n`.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2,
density of `τ'_{l+1}` (with `n = l + 1`). -/
theorem hasLaw_sum_hypoexpMeasure [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} {u : ℕ → ℝ} {n : ℕ}
    (hind : iIndepFun (fun i : Fin n ↦ W i) P) (hn : 0 < n)
    (hW : ∀ i < n, HasLaw (W i) (expMeasure (u i)) P) (hu : ∀ i < n, 0 < u i)
    (hinj : Set.InjOn u (range n : Set ℕ)) :
    HasLaw (∑ i ∈ range n, W i) (hypoexpMeasure u n) P := by
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction l with
  | zero =>
    have h := hW 0 (by omega)
    convert h using 1
    · simp
    · rw [hypoexpMeasure, expMeasure_eq_withDensity]
      congr 1
      funext x
      by_cases hx : 0 ≤ x
      · rw [hypoexpPDF, hypoexpPDFReal, ite_eq_left hx, exponentialPDF_of_nonneg hx]
        simp [hypoexpCoeff]
      · rw [hypoexpPDF, hypoexpPDFReal_of_neg _ _ (not_le.1 hx),
          exponentialPDF_of_neg (not_le.1 hx), ENNReal.ofReal_zero]
  | succ l ih =>
    have ih' := ih (hind.precomp (Fin.castSucc_injective _)) (fun i hi ↦ hW i (by omega))
      (fun i hi ↦ hu i (by omega)) (hinj.mono (by simp))
    have hi := indepFun_sum_range_of_iIndepFun hind fun i hi ↦ (hW i (by omega)).aemeasurable
    have := isProbabilityMeasure_expMeasure (hu (l + 1) (by omega))
    have : IsProbabilityMeasure (hypoexpMeasure u (l + 1)) := ih'.isProbabilityMeasure_iff.1 ‹_›
    have h := hi.hasLaw_add ih' (hW (l + 1) (by omega))
    rw [hypoexpMeasure, expMeasure_eq_withDensity,
      conv_withDensity_eq_lconvolution (f := hypoexpPDF u _)
        (ENNReal.measurable_ofReal.comp (measurable_hypoexpPDFReal u _))
        (show Measurable (exponentialPDF (u (l + 1))) from
          ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal _))] at h
    convert h using 1
    · ext ω
      simp [sum_range_succ]
    · rw [hypoexpMeasure]
      apply withDensity_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ (lconvolution_hypoexpPDF_exponentialPDF u l
        (fun i hi ↦ (hu i hi).le) hinj x).symm

/-- **Occupancy probability of a phase.** Let `W 0, …, W l` be independent real random variables on
a probability space, `W i` exponential of rate `u i > 0`, the rates `u 0, …, u l` being pairwise
distinct, and let `τ_j = W 0 + ⋯ + W (j - 1)` (so `τ_0 = 0`). Then for every `t ≥ 0`

$$P(\tau_l \le t < \tau_{l+1}) = \Big(\prod_{i=0}^{l-1} u_i\Big) \sum_{i=0}^{l}
\frac{e^{-u_i t}}{\prod_{j \le l,\ j \ne i} (u_j - u_i)} = p_l(t).$$

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2,
Equations (A5) and (A6). -/
theorem measure_sum_le_lt_sum_eq_hypoexpOccupancy [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ}
    {u : ℕ → ℝ} {l : ℕ} (hind : iIndepFun (fun i : Fin (l + 1) ↦ W i) P)
    (hW : ∀ i < l + 1, HasLaw (W i) (expMeasure (u i)) P) (hu : ∀ i < l + 1, 0 < u i)
    (hinj : Set.InjOn u (range (l + 1) : Set ℕ)) {t : ℝ} (ht : 0 ≤ t) :
    P {ω | ∑ i ∈ range l, W i ω ≤ t ∧ t < ∑ i ∈ range (l + 1), W i ω} =
      ENNReal.ofReal (hypoexpOccupancy u l t) := by
  cases l with
  | zero =>
    have heq : {ω | ∑ i ∈ range 0, W i ω ≤ t ∧ t < ∑ i ∈ range (0 + 1), W i ω} =
        {ω | t < W 0 ω} := by
      ext ω
      simp [ht]
    rw [heq, (hW 0 (by omega)).measure_eq (p := fun x ↦ t < x) measurableSet_Ioi]
    rw [show {x : ℝ | t < x} = Set.Ioi t from rfl, expMeasure_Ioi (hu 0 (by omega)) ht]
    simp [hypoexpOccupancy]
  | succ m =>
    have hS := hasLaw_sum_hypoexpMeasure (hind.precomp (Fin.castSucc_injective _)) (by omega)
      (fun i hi ↦ hW i (by omega)) (fun i hi ↦ hu i (by omega)) (hinj.mono (by simp))
    have hi := indepFun_sum_range_of_iIndepFun hind fun i hi ↦ (hW i (by omega)).aemeasurable
    have := isProbabilityMeasure_expMeasure (hu (m + 1) (by omega))
    have hp := hi.hasLaw_prod hS (hW (m + 1) (by omega))
    have hl := hp.measure_eq (p := fun z : ℝ × ℝ ↦ z.1 ≤ t ∧ t < z.1 + z.2) (by measurability)
    have hset : {ω | ∑ i ∈ range (m + 1), W i ω ≤ t ∧ t < ∑ i ∈ range (m + 1 + 1), W i ω} =
        {ω | (∑ i ∈ range (m + 1), W i) ω ≤ t ∧
          t < (∑ i ∈ range (m + 1), W i) ω + W (m + 1) ω} := by
      ext ω
      simp [sum_range_succ]
    rw [hset, hl, Measure.prod_apply (by measurability)]
    have hpt : ∀ x, expMeasure (u (m + 1))
        (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 ≤ t ∧ t < z.1 + z.2}) =
        (Set.Iic t).indicator (fun x ↦ ENNReal.ofReal (exp (-(u (m + 1) * (t - x))))) x := by
      intro x
      by_cases hx : x ≤ t
      · have : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 ≤ t ∧ t < z.1 + z.2} = Set.Ioi (t - x) := by
          ext y
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
          constructor
          · rintro ⟨-, h⟩
            linarith
          · intro h
            exact ⟨hx, by linarith⟩
        rw [this, expMeasure_Ioi (hu (m + 1) (by omega)) (by linarith),
          Set.indicator_of_mem hx]
      · have : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 ≤ t ∧ t < z.1 + z.2} = ∅ := by
          ext y
          simp [hx]
        rw [this, measure_empty, Set.indicator_of_notMem (by simpa using hx)]
    simp_rw [hpt]
    rw [hypoexpMeasure, lintegral_withDensity_eq_lintegral_mul (f := hypoexpPDF u _) _
      (ENNReal.measurable_ofReal.comp (measurable_hypoexpPDFReal u _))
      ((Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Iic)]
    simp only [Pi.mul_apply]
    rw [lintegral_hypoexpPDF_mul_exp u m (fun i hi ↦ (hu i hi).le) hinj ht,
      hypoexpOccupancy_eq_kernel]

end

end

end ProbabilityTheory
