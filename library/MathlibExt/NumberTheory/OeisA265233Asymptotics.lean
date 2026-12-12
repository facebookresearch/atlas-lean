/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.NumberTheory.OeisA265233
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Order.LiminfLimsup
import MathlibExt.MeasureTheory.Function.ScheffeL1Convergence
import MathlibExt.Probability.LocalDeMoivreLaplace

/-!
# Asymptotics of A265233

Jin obtains the asymptotic by singularity analysis. Here we start instead from the explicit
Franel sum. The fair-binomial masses, divided by their standardized mesh width, give densities
converging to the standard normal density. Their cubic integrals determine the leading term of
the Franel numbers. Applying Jin's binomial transform gives the result for A265233.

## References

* Juntao Jin, *An Explicit Formula and a Recurrence for OEIS A265233*,
  [published article](https://cs.uwaterloo.ca/journals/JIS/VOL29/Jin/jin48.pdf),
  Journal of Integer Sequences 29 (2026), Article 26.5.3, Theorem 1(a) and Corollary 2(b), §5.
-/

set_option autoImplicit false

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
open MathlibExt.MeasureTheory.ScheffeL1ConvergenceWanted

namespace MathlibExt.NumberTheory.OeisA265233Wanted

/-! ### A step density for the Franel sum -/

/-- **Fair-binomial step density.** For $y=(n+x\sqrt n)/2\ge 0$ the height is
$(\sqrt n/2)\binom n{\lfloor y\rfloor}/2^n$; for $y<0$ it is zero. -/
private def binStep (n : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ ((n : ℝ) + x * Real.sqrt n) / 2 then
    Real.sqrt n / 2 * binomProbHalf n (localDMLIndex x n)
  else 0

private def edge (n k : ℕ) : ℝ := (2 * (k : ℝ) - n) / Real.sqrt n

private def cell (n k : ℕ) : Set ℝ := Ico (edge n k) (edge n (k + 1))

private lemma mem_cell {n : ℕ} (hn : 0 < n) (k : ℕ) (x : ℝ) :
    x ∈ cell n k ↔ 0 ≤ ((n : ℝ) + x * Real.sqrt n) / 2 ∧ localDMLIndex x n = k := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  rw [cell, mem_Ico, edge, edge, div_le_iff₀ hs, lt_div_iff₀ hs, Nat.cast_add_one,
    localDMLIndex, ← add_div]
  constructor
  · rintro ⟨hl, hu⟩
    have hl' : (k : ℝ) ≤ ((n : ℝ) + x * Real.sqrt n) / 2 := by linarith
    have h₀ := (Nat.cast_nonneg k (α := ℝ)).trans hl'
    exact ⟨h₀, (Nat.floor_eq_iff h₀).2 ⟨hl', by linarith⟩⟩
  · rintro ⟨h₀, hk⟩
    obtain ⟨hl, hu⟩ := (Nat.floor_eq_iff h₀).1 hk
    constructor <;> linarith

private def cellTerm (n p k : ℕ) : ℝ → ℝ :=
  (cell n k).indicator (fun _ => (Real.sqrt n / 2 * binomProbHalf n k) ^ p)

private lemma pow_eq_sum {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (x : ℝ) :
    binStep n x ^ p = ∑ k ∈ Finset.range (n + 1), cellTerm n p k x := by
  classical
  simp only [binStep, cellTerm, indicator_apply, mem_cell hn]
  by_cases hy : 0 ≤ ((n : ℝ) + x * Real.sqrt n) / 2
  · by_cases hj : localDMLIndex x n < n + 1
    · simp [hy, hj, Finset.sum_ite_eq]
    · have hz : binomProbHalf n (localDMLIndex x n) = 0 := by
        simp [binomProbHalf, Nat.choose_eq_zero_of_lt (show n < localDMLIndex x n by omega)]
      simp [hy, hj, Finset.sum_ite_eq, hz, zero_pow hp.ne']
  · simp [hy, zero_pow hp.ne']

private lemma integrable_cellTerm (n p k : ℕ) : Integrable (cellTerm n p k) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ico
  exact integrableOn_const (by simp [Real.volume_Ico])

/-- **Integrability.** For positive $n,p$ the $p$-th power of the step density is integrable. -/
private lemma integrable_binStep_pow (n p : ℕ) (hn : 0 < n) (hp : 0 < p) :
    Integrable (fun x : ℝ => binStep n x ^ p) := by
  simp_rw [pow_eq_sum hn hp]
  exact integrable_finsetSum _ fun k _ => integrable_cellTerm n p k

private lemma integral_cellTerm {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (k : ℕ) :
    (∫ x : ℝ, cellTerm n p k x) = (Real.sqrt n / 2) ^ (p - 1) * binomProbHalf n k ^ p := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hw : edge n (k + 1) - edge n k = 2 / Real.sqrt n := by
    simp only [edge, Nat.cast_add_one]; ring
  rw [cellTerm, cell, integral_indicator measurableSet_Ico, setIntegral_const,
    Measure.real, Real.volume_Ico, hw, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [mul_pow, pow_succ (Real.sqrt n / 2), Nat.succ_sub_one]
  field_simp [hs.ne']

/-- **Power integral.** For positive $n,p$, the integral of the $p$-th power of the density
is $(\sqrt n/2)^{p-1}$ times the sum of the $p$-th powers of the $n+1$ point masses. -/
private lemma integral_binStep_pow (n p : ℕ) (hn : 0 < n) (hp : 0 < p) :
    (∫ x : ℝ, binStep n x ^ p) = (Real.sqrt n / 2) ^ (p - 1) *
      ∑ k ∈ Finset.range (n + 1), (binomProbHalf n k) ^ p := by
  simp_rw [pow_eq_sum hn hp]
  rw [integral_finsetSum _ (fun k _ => integrable_cellTerm n p k), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => integral_cellTerm hn hp k

private lemma scaled_gaussian (n : ℕ) (hn : 0 < n) (a : ℝ) :
    Real.sqrt n / 2 * (Real.sqrt (2 / (Real.pi * n)) * a) = a / Real.sqrt (2 * Real.pi) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (n : ℝ) * (2 / (Real.pi * n)) * (2 * Real.pi) = 2 ^ 2 := by field_simp
  have hs : Real.sqrt n * Real.sqrt (2 / (Real.pi * n)) * Real.sqrt (2 * Real.pi) = 2 := by
    rw [← Real.sqrt_mul hn'.le, ← Real.sqrt_mul (by positivity), h, Real.sqrt_sq (by norm_num)]
  apply (eq_div_iff (by positivity)).2
  linear_combination a / 2 * hs

/-- **Pointwise limit.** At every real $x$, the binomial step function converges to the
standard normal density at $x$. Derived from the local De Moivre–Laplace estimate. -/
private lemma tendsto_binStep (x : ℝ) :
    Tendsto (fun n => binStep n x) atTop
      (𝓝 (Real.exp (-(x ^ 2) / 2) / Real.sqrt (2 * Real.pi))) := by
  have h := binomProbHalf_isEquivalent_fixedGaussian (m := id) tendsto_id
    (localDMLIndex_standardized_tendsto x)
  have hs := (IsEquivalent.refl (u := fun n : ℕ => Real.sqrt n / 2)).mul h
  apply IsEquivalent.tendsto_const
  refine (hs.congr_left ?_).congr_right ?_
  · filter_upwards [(localDMLIndex_tendsto_atTop x).eventually (eventually_gt_atTop 0)] with n hn
    have hp : 0 < (n : ℝ) / 2 + x * Real.sqrt n / 2 := Nat.pos_of_floor_pos hn
    simp only [Pi.mul_apply, id_eq, binStep, add_div, ite_eq_left hp.le]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [Pi.mul_apply, Function.const_apply, id_eq, neg_div] using
      scaled_gaussian n hn (Real.exp (-(x ^ 2 / 2)))

private lemma abs_binStep_le_center (n : ℕ) (x : ℝ) : |binStep n x| ≤ binStep n 0 := by
  have hcenter : binStep n 0 = Real.sqrt n / 2 * binomProbHalf n (n / 2) := by
    simp [binStep, localDMLIndex, Nat.floor_div_ofNat, show (0 : ℝ) ≤ n / 2 by positivity]
  rw [hcenter, binStep]
  split_ifs
  · unfold binomProbHalf
    rw [abs_of_nonneg (by positivity)]
    gcongr
    exact_mod_cast Nat.choose_le_middle (localDMLIndex x n) n
  · rw [abs_zero]
    unfold binomProbHalf
    positivity

/-- **Uniform bound.** A single real constant bounds the absolute binomial step heights for
every natural $n$ and real $x$. Derived here by comparison with the middle coefficient. -/
private lemma exists_binStep_bound : ∃ M : ℝ, ∀ n x, |binStep n x| ≤ M := by
  obtain ⟨M, hM⟩ := (tendsto_binStep 0).bddAbove_range
  exact ⟨M, fun n x => (abs_binStep_le_center n x).trans (hM (Set.mem_range_self n))⟩

/-! ### The cubic mass and the Franel asymptotic -/

open Real in
private lemma gaussian_cube (x : ℝ) : gaussianPDFReal 0 1 x ^ 3 =
    gaussianPDFReal 0 (1 / 3) x / (2 * π * √3) := by
  simp only [gaussianPDFReal, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    mul_one, sub_zero, mul_pow, ← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  have hexp : (3 : ℝ) * (-x ^ 2 / 2) = -x ^ 2 / (2 * (1 / 3)) := by ring
  rw [hexp, show 2 * π * (1 / 3) = 2 * π / 3 by ring,
    Real.sqrt_div (by positivity)]
  have h := Real.sq_sqrt (by positivity : 0 ≤ 2 * π)
  field_simp
  linarith

open Real in
private lemma integral_gaussian_cube :
    (∫ x : ℝ, gaussianPDFReal 0 1 x ^ 3) = 1 / (2 * π * √3) := by
  simp only [gaussian_cube, integral_div]
  rw [integral_gaussianPDFReal_eq_one 0 (by norm_num : (1 / 3 : NNReal) ≠ 0)]

private lemma integrable_gaussian_cube : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x ^ 3) := by
  simp only [gaussian_cube]
  exact (integrable_gaussianPDFReal _ _).div_const _

private lemma binStep_nonneg (n : ℕ) (x : ℝ) : 0 ≤ binStep n x := by
  unfold binStep
  split
  · exact mul_nonneg (by positivity) (by unfold binomProbHalf; positivity)
  · exact le_rfl

private lemma binStep_integrable (n p : ℕ) (hp : 0 < p) :
    Integrable (fun x => binStep n x ^ p) := by
  cases n with
  | zero => simp [binStep, zero_pow hp.ne']
  | succ n => exact integrable_binStep_pow (n + 1) p (by omega) hp

private lemma integral_binStep (n : ℕ) (hn : 0 < n) : (∫ x : ℝ, binStep n x) = 1 := by
  have h := integral_binStep_pow n 1 hn (by decide)
  simp only [pow_one, Nat.sub_self, pow_zero, one_mul, binomProbHalf, ← Finset.sum_div] at h
  rw [h, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat, div_self]
  positivity

private lemma tendsto_integral_binStep_cube :
    Tendsto (fun n => ∫ x : ℝ, binStep n x ^ 3) atTop (𝓝 (∫ x : ℝ, gaussianPDFReal 0 1 x ^ 3)) := by
  let g := gaussianPDFReal 0 1
  have hlim (x : ℝ) : Tendsto (fun n => binStep n x) atTop (𝓝 (g x)) := by
    simpa [g, gaussianPDFReal, div_eq_mul_inv, mul_comm] using tendsto_binStep x
  have hg : Integrable g := integrable_gaussianPDFReal _ _
  have hf (n : ℕ) : Integrable (binStep n) := by simpa using binStep_integrable n 1 (by decide)
  -- The densities have mass one at every positive index, so Scheffé upgrades the local limit
  -- to convergence in L¹ without needing a pointwise Gaussian bound on the tails.
  have hL := tendsto_integral_abs_sub_of_ae_tendsto_of_tendsto_integral_abs g binStep hg hf
    (Eventually.of_forall hlim) (by
      simp only [g, abs_of_nonneg (binStep_nonneg _ _), abs_of_nonneg (gaussianPDFReal_nonneg ..)]
      rw [integral_gaussianPDFReal_eq_one 0 one_ne_zero]
      exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn =>
        (integral_binStep n hn).symm))
  -- Cubing is Lipschitz on the common bounded range of these densities.
  obtain ⟨M, hM⟩ := exists_binStep_bound
  have hgM (x : ℝ) : |g x| ≤ M := le_of_tendsto (hlim x).abs
    (Eventually.of_forall fun n => hM n x)
  have hpoint (n : ℕ) (x : ℝ) : |binStep n x ^ 3 - g x ^ 3| ≤
      (3 * M ^ 2) * |binStep n x - g x| := by
    have hb := max_le (hM n x) (hgM x)
    calc
      _ ≤ |binStep n x - g x| * 3 * max |binStep n x| |g x| ^ 2 := by
        simpa using abs_pow_sub_pow_le (binStep n x) (g x) 3
      _ ≤ |binStep n x - g x| * 3 * M ^ 2 := by gcongr
      _ = _ := by ring
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa using hL.const_mul (3 * M ^ 2))
  intro n
  rw [Real.dist_eq, ← integral_sub (binStep_integrable n 3 (by decide)) integrable_gaussian_cube,
    ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono _ _ (hpoint n)
  · exact ((binStep_integrable n 3 (by decide)).sub integrable_gaussian_cube).abs
  · exact ((hf n).sub hg).abs.const_mul _

private lemma sum_binomProbHalf_cube (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), binomProbHalf n k ^ 3 =
      (MetaMathlibExt.binomialPowerSeq 3 0 n : ℝ) / 8 ^ n := by
  simp only [binomProbHalf, div_pow, MetaMathlibExt.binomialPowerSeq, pow_zero, mul_one,
    Nat.cast_sum, Nat.cast_pow, ← Finset.sum_div]
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private lemma tendsto_franel_scaled :
    Tendsto (fun n : ℕ => (n : ℝ) * (MetaMathlibExt.binomialPowerSeq 3 0 n : ℝ) / 8 ^ n)
      atTop (𝓝 (2 / (Real.pi * Real.sqrt 3))) := by
  have h := tendsto_integral_binStep_cube.const_mul 4
  rw [integral_gaussian_cube, show 4 * (1 / (2 * Real.pi * Real.sqrt 3)) =
      2 / (Real.pi * Real.sqrt 3) by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [integral_binStep_pow n 3 hn (by decide), sum_binomProbHalf_cube]
  norm_num only [Nat.reduceSub, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

/-! ### The outer binomial transform -/

section

open Finset

private def weight (n k : ℕ) : ℝ := (n.choose k : ℝ) * 8 ^ k * 4 ^ (n - k) / 12 ^ n

private lemma weight_nonneg (n k : ℕ) : 0 ≤ weight n k := by
  unfold weight
  positivity

private lemma sum_weight (n : ℕ) : ∑ k ∈ Finset.range (n + 1), weight n k = 1 := by
  simp only [weight, ← sum_div]
  have h := add_pow (8 : ℝ) 4 n
  rw [show (8 : ℝ) + 4 = 12 by norm_num] at h
  apply (div_eq_iff (by positivity : (12 : ℝ) ^ n ≠ 0)).2
  rw [one_mul, h]
  apply sum_congr rfl
  intro k _
  ring

private lemma tendsto_weight (k : ℕ) : Tendsto (fun n => weight n k) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply squeeze_zero (fun n => weight_nonneg n k) (fun n => ?_)
    (by simpa using hpow.const_mul ((8 : ℝ) ^ k))
  have hchoose : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.choose_le_two_pow n k
  have hfour : (4 : ℝ) ^ (n - k) ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n k)
  calc
    weight n k ≤ 2 ^ n * 8 ^ k * 4 ^ n / 12 ^ n := by unfold weight; gcongr
    _ = 8 ^ k * ((2 : ℝ) ^ n * 4 ^ n / 12 ^ n) := by ring
    _ = 8 ^ k * (2 / 3 : ℝ) ^ n := by rw [← mul_pow, ← div_pow]; norm_num

private lemma tendsto_average {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c)) :
    Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), weight n k * a k) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / 2) (half_pos hε)
  -- Beyond N the excess over ε / 2 is nonpositive; the finite initial excess tends to zero.
  let err (n k : ℕ) := weight n k * (|a k - c| - ε / 2)
  have hhead : Tendsto (fun n => ∑ k ∈ Finset.range N, err n k) atTop (𝓝 0) := by
    simpa [err] using tendsto_finsetSum (Finset.range N) (fun k _ =>
      (tendsto_weight k).mul_const (|a k - c| - ε / 2))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hhead.eventually_lt_const (half_pos hε))
  refine ⟨max M N, fun n hn => ?_⟩
  have hsub : Finset.range N ⊆ Finset.range (n + 1) := range_mono (by omega)
  have hcut : ∑ k ∈ Finset.range (n + 1), err n k ≤ ∑ k ∈ Finset.range N, err n k := by
    apply sum_le_sum_of_subset_of_nonpos hsub
    intro k _ hk
    apply mul_nonpos_of_nonneg_of_nonpos (weight_nonneg n k)
    exact sub_nonpos.mpr (by simpa only [Real.dist_eq] using (hN k (by simpa using hk)).le)
  rw [Real.dist_eq]
  calc
    |(∑ k ∈ Finset.range (n + 1), weight n k * a k) - c| =
        |∑ k ∈ Finset.range (n + 1), weight n k * (a k - c)| := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_weight, one_mul]
    _ ≤ ∑ k ∈ Finset.range (n + 1), weight n k * |a k - c| := by
      simpa only [abs_mul, abs_of_nonneg (weight_nonneg _ _)] using
        (abs_sum_le_sum_abs (fun k => weight n k * (a k - c)) (Finset.range (n + 1)))
    _ = (∑ k ∈ Finset.range (n + 1), err n k) + ε / 2 := by
      simp only [err, mul_sub, sum_sub_distrib, ← sum_mul, sum_weight, one_mul, sub_add_cancel]
    _ < ε := by linarith [hM n (show M ≤ n by omega)]

private def sample (F : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => ((m : ℝ) + 1) * F m / 8 ^ m

private lemma tendsto_sample {F : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun m : ℕ => (m : ℝ) * F m / 8 ^ m) atTop (𝓝 c)) :
    Tendsto (sample F) atTop (𝓝 c) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hi : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hf := (tendsto_const_nhds (x := (1 : ℝ))).add hi
  have hc := hf.mul h
  simp only [add_zero, one_mul] at hc
  apply hc.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  change (1 + (m : ℝ)⁻¹) * ((m : ℝ) * F m / 8 ^ m) = ((m : ℝ) + 1) * F m / 8 ^ m
  field_simp

private lemma shift_sum (F : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 2), weight (n + 1) k * sample F k) =
      (2 / 3 * ((n : ℝ) + 1)) * (∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * 4 ^ (n - m) * F m) /
        12 ^ n := by
  rw [sum_range_succ', mul_sum, sum_div]
  simp only [sample, mul_zero, add_zero]
  apply sum_congr rfl
  intro m hm
  have hchoose : ((n + 1).choose (m + 1) : ℝ) * ((m : ℝ) + 1) =
      ((n : ℝ) + 1) * (n.choose m : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n m).symm
  calc
    _ = 2 / 3 * (((n + 1).choose (m + 1) : ℝ) * ((m : ℝ) + 1)) *
        (4 ^ (n - m) * F m) / 12 ^ n := by
      simp only [weight, Nat.add_sub_add_right, pow_succ]
      field_simp
      ring
    _ = _ := by rw [hchoose]; ring

/-- **Binomial mixing.** If $m F_m / 8^m \to c$, then the binomial transform
$\sum_{m=0}^n \binom{n}{m}4^{n-m}F_m$, scaled by $n/12^n$, tends to $3c/2$.
This is a transfer lemma for Jin's Corollary 2(b). -/
private lemma tendsto_franelBinomialMix (F : ℕ → ℝ) {c : ℝ}
    (h : Tendsto (fun m : ℕ => (m : ℝ) * F m / 8 ^ m) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      (∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * 4 ^ (n - m) * F m) / 12 ^ n)
      atTop (𝓝 (3 / 2 * c)) := by
  have hav := (tendsto_add_atTop_iff_nat 1).2 (tendsto_average (tendsto_sample h))
  have hall := ((tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul (3 / 2 : ℝ)).mul hav
  rw [mul_one] at hall
  apply hall.congr'
  filter_upwards with n
  change 3 / 2 * ((n : ℝ) / ((n : ℝ) + 1)) *
    (∑ k ∈ Finset.range (n + 2), weight (n + 1) k * sample F k) = _
  rw [shift_sum]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

end

/-- **Asymptotics of A265233.** The sequence $(a_n)_{n \ge 0}$ A265233 satisfies

$$a_n \sim \frac{\sqrt{3}}{6\pi} \cdot \frac{12^n}{n} \quad \text{as } n \to \infty.$$

Source: Juntao Jin, *An Explicit Formula and a Recurrence for OEIS A265233*, Corollary 2(b). -/
public theorem a265233_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a265233 n : ℝ))
      (fun n : ℕ => Real.sqrt 3 / (6 * Real.pi) * 12 ^ n / n) := by
  have h := tendsto_franelBinomialMix (fun n => (MetaMathlibExt.binomialPowerSeq 3 0 n : ℝ))
    tendsto_franel_scaled
  have hconst : (3 / 2 * (2 / (Real.pi * Real.sqrt 3))) / (Real.sqrt 3 / Real.pi) = 1 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    field_simp
    nlinarith [Real.pi_pos]
  have hscaled := h.div_const (Real.sqrt 3 / Real.pi)
  rw [hconst] at hscaled
  apply (Asymptotics.isEquivalent_iff_tendsto_one _).2
  · apply hscaled.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have heq := congrArg (fun q : ℚ => (q : ℝ)) (a265233_eq_sum_franel n hn)
    push_cast at heq
    change _ = (a265233 n : ℝ) / _
    rw [heq]
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    positivity

end MathlibExt.NumberTheory.OeisA265233Wanted
