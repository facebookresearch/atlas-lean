/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sequence.KalmanFilter
public import Domains.Biology.CancerGenomics.DetectionPower
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Probability.KolmogorovCycleNecessity
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Choose.Cast

/-!
# Pool allele counts and Gaussian recursions

The independent-switch count chain is reversible with binomial stationary law. Its Gaussian
approximation preserves the normal law with mean $1/2$ and variance $1/(4N)$ for $N>0$.
`poolFilter` and `poolSmoother` define the forward and backward moment recursions.

## References

[M. D. Edwards and D. K. Gifford, *High-resolution genetic mapping with pooled sequencing*
(Methods, Model specification, Emission probabilities, Transition probabilities and
Inference: continuous model)][edwardsGifford2012mapping] (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.PoolAllele

open MathlibExt.Biology.CancerGenomics.DetectionPower
open Cslib.MachineLearning.Sequence.KalmanFilter
open Finset Matrix WithLp

noncomputable section

/-- In a pool of $N$ individuals with $a$ carriers, independently switch each allele with
probability $r ∈ [0,1]$. The new count is $a-k+j$ for independent binomial counts $k$ and $j$
with parameters $(a,r)$ and $(N-a,r)$. The transition matrix includes counts zero and $N$. -/
def poolTransition (N : ℕ) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : StochasticMatrix N where
  prob a b := ∑ k ∈ range (a.val + 1), ∑ j ∈ range (N - a.val + 1),
    if a.val - k + j = b.val then binomPmf a.val r k * binomPmf (N - a.val) r j else 0
  nonneg a b := by
    refine sum_nonneg fun k _ => sum_nonneg fun j _ => ?_
    split
    · exact mul_nonneg (binomPmf_nonneg hr.1 hr.2 _) (binomPmf_nonneg hr.1 hr.2 _)
    · exact le_rfl
  row_sum a := by
    rw [sum_comm]
    conv_lhs =>
      arg 2; ext k
      rw [sum_comm]
    refine Eq.trans (b := ∑ k ∈ range (a.val + 1),
      binomPmf a.val r k * ∑ j ∈ range (N - a.val + 1), binomPmf (N - a.val) r j) ?_ ?_
    · refine sum_congr rfl fun k hk => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hk hj
      have h : a.val - k + j < N + 1 := by omega
      rw [Fin.sum_univ_eq_sum_range (fun b => if a.val - k + j = b then
        binomPmf a.val r k * binomPmf (N - a.val) r j else 0)]
      simp [h]
    · simp [sum_binomPmf]

-- Reverse a move by exchanging the losses and gains. The four cell counts in the
-- corresponding two-by-two table are unchanged up to this exchange.
private theorem switch_balance {N a b k j : ℕ} (r : ℝ) (ha : a ≤ N) (hb : b ≤ N)
    (hk : k ≤ a) (hj : j ≤ N - a) (he : a - k + j = b) :
    binomPmf N (1 / 2) a * (binomPmf a r k * binomPmf (N - a) r j) =
      binomPmf N (1 / 2) b * (binomPmf b r j * binomPmf (N - b) r k) := by
  have hj' : j ≤ b := by omega
  have hk' : k ≤ N - b := by omega
  have half (i : ℕ) (hi : i ≤ N) :
      binomPmf N (1 / 2) i = N.choose i * (1 / 2 : ℝ) ^ N := by
    rw [binomPmf, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      Nat.add_sub_of_le hi]
  rw [half a ha, half b hb]
  simp only [binomPmf, Nat.cast_choose ℝ ha, Nat.cast_choose ℝ hb, Nat.cast_choose ℝ hk,
    Nat.cast_choose ℝ hj, Nat.cast_choose ℝ hj', Nat.cast_choose ℝ hk',
    show b - j = a - k by omega, show N - b - k = N - a - j by omega]
  field_simp

/-- For a pool of size $N$ and switch probability $r ∈ [0,1]$, the binomial distribution
with parameters $N$ and $1/2$ satisfies detailed balance, is stationary, and the count chain
is reversible. This includes the singleton chain for $N=0$. -/
theorem poolTransition_reversible (N : ℕ) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let T := poolTransition N r hr
    ∃ π : StochasticMatrix.Distribution N, (∀ a, π.val a = binomPmf N (1 / 2) a.val) ∧
      T.DetailedBalance π ∧ T.IsStationary π ∧ T.IsReversible := by
  let π : StochasticMatrix.Distribution N :=
    ⟨fun a => binomPmf N (1 / 2) a.val, fun _ => binomPmf_nonneg (by norm_num) (by norm_num) _,
      by rw [Fin.sum_univ_eq_sum_range (binomPmf N (1 / 2)), sum_binomPmf]⟩
  let moves (a b : Fin (N + 1)) :=
    ((range (a.val + 1)) ×ˢ (range (N - a.val + 1))).filter fun z => a.val - z.1 + z.2 = b.val
  have flow (a b : Fin (N + 1)) : π.val a * (poolTransition N r hr).prob a b =
      ∑ z ∈ moves a b, π.val a * (binomPmf a.val r z.1 * binomPmf (N - a.val) r z.2) := by
    unfold moves
    rw [← mul_sum, sum_filter, sum_product]
    rfl
  have swap_mem (a b : Fin (N + 1)) (z : ℕ × ℕ) (hz : z ∈ moves a b) : z.swap ∈ moves b a := by
    simp only [moves, mem_filter, mem_product, mem_range, Prod.fst_swap, Prod.snd_swap] at hz ⊢
    omega
  have db : (poolTransition N r hr).DetailedBalance π := by
    intro a b
    rw [flow, flow]
    refine sum_bij' (fun z _ => z.swap) (fun z _ => z.swap) (swap_mem a b) (swap_mem b a)
      (fun _ _ => rfl) (fun _ _ => rfl) ?_
    intro z hz
    simp only [moves, mem_filter, mem_product, mem_range] at hz
    exact switch_balance (N := N) (k := z.1) (j := z.2) r (by omega) (by omega)
      (by omega) (by omega) hz.2
  have stat := (poolTransition N r hr).detailedBalance_isStationary π db
  exact ⟨π, fun _ => rfl, db, stat, π, stat, db⟩

open MeasureTheory ProbabilityTheory

/-- For a pool of size $N>0$ with $a$ carriers, replace the two independent binomial switch
counts by independent normal variables $K,J$ of means $ar,(N-a)r$ and variances
$ar(1-r),(N-a)r(1-r)$, where $0 ≤ r ≤ 1$. The new fraction $(a-K+J)/N$ is normal with mean
$(1-2r)a/N+r$ and variance $r(1-r)/N$. A normal of variance zero is a point mass. -/
theorem gaussian_switch {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K J : Ω → ℝ} {N : ℕ} (hN : 0 < N) (a : Fin (N + 1)) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hK : HasLaw K (gaussianReal (a.val * r) (a.val * r * (1 - r)).toNNReal) μ)
    (hJ : HasLaw J (gaussianReal ((N - (a.val : ℝ)) * r)
      ((N - (a.val : ℝ)) * r * (1 - r)).toNNReal) μ) (hind : IndepFun K J μ) :
    μ.map (fun ω => (a.val - K ω + J ω) / N) =
      gaussianReal ((1 - 2 * r) * (a.val / (N : ℝ)) + r) (r * (1 - r) / N).toNNReal := by
  have ha : (a.val : ℝ) ≤ N := by exact_mod_cast a.is_le
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hr.2
  have h₃ := hr.1
  have h := gaussianReal_add_gaussianReal_of_indepFun
    (hind.comp (show Measurable (fun x : ℝ => a.val - x) by fun_prop) measurable_id)
    (HasLaw.comp ⟨by fun_prop, gaussianReal_map_const_sub a.val⟩ hK) hJ
  have hd := gaussianReal_div_const (X := (fun ω => (a.val : ℝ) - K ω) + J) (P := μ)
    ⟨(aemeasurable_const.sub hK.aemeasurable).add hJ.aemeasurable, h⟩ N
  refine hd.map_eq.trans ?_
  congr 1
  · field_simp
    ring
  · apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_mk,
      Real.coe_toNNReal _ (by positivity : 0 ≤ a.val * r * (1 - r)),
      Real.coe_toNNReal _ (by positivity : 0 ≤ (N - (a.val : ℝ)) * r * (1 - r)),
      Real.coe_toNNReal _ (by positivity : 0 ≤ r * (1 - r) / N)]
    field_simp
    ring

/-- For switch probability $r ∈ [0,1]$ and pool size $N$, let the input be normal with mean
$1/2$ and variance $1/(4N)$ and the independent innovation be centred normal with variance
$r(1-r)/N$. The affine update of slope $1-2r$ and intercept $r$ preserves the input law.
At $N=0$ both variances are interpreted as zero. -/
theorem gaussian_stationary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X W : Ω → ℝ} (N : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hX : HasLaw X (gaussianReal (1 / 2) (1 / (4 * (N : ℝ))).toNNReal) μ)
    (hW : HasLaw W (gaussianReal 0 (r * (1 - r) / N).toNNReal) μ)
    (hind : IndepFun X W μ) :
    μ.map (fun ω => (1 - 2 * r) * X ω + r + W ω) =
      gaussianReal (1 / 2) (1 / (4 * (N : ℝ))).toNNReal := by
  have h := gaussianReal_add_gaussianReal_of_indepFun
    (hind.comp (show Measurable (fun x => (1 - 2 * r) * x + r) by fun_prop) measurable_id)
    (gaussianReal_add_const (gaussianReal_const_mul hX (1 - 2 * r)) r) hW
  refine h.trans ?_
  congr 1
  · ring
  · have hq : 0 ≤ r * (1 - r) / N := div_nonneg
      (mul_nonneg hr.1 (sub_nonneg.mpr hr.2)) (Nat.cast_nonneg _)
    apply NNReal.eq
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hq,
      Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / (4 * (N : ℝ)))]
    ring

/-- At positive depth $d$ and true frequency $x ∈ [0,1]$, the binomial read fraction has
mean $x$ and variance $x(1-x)/d ≤ 1/(4d)$. This also gives the moments of the stationary pool
fraction at $x=1/2$ and $d=N>0$. -/
theorem fractionMoments {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {d : ℕ} (hd : 0 < d) :
    (∑ j ∈ range (d + 1), (j / (d : ℝ)) * binomPmf d x j) = x ∧
    (∑ j ∈ range (d + 1), (x - j / (d : ℝ)) ^ 2 * binomPmf d x j) = x * (1 - x) / d ∧
    x * (1 - x) / d ≤ 1 / (4 * (d : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (Polynomial.aeval x) (bernsteinPolynomial.sum_smul ℝ d)
    simp only [nsmul_eq_mul, bernsteinPolynomial, map_sum, Polynomial.coe_aeval_eq_eval,
      Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one] at h
    simp_rw [div_mul_eq_mul_div, ← sum_div, binomPmf]
    rw [h, mul_div_cancel_left₀ _ hd'.ne']
  · simpa only [Finset.sum_range, bernstein.z, bernstein_apply, binomPmf] using
      bernstein.variance hd.ne' ⟨x, hx⟩
  · field_simp
    nlinarith [sq_nonneg (x - 1 / 2)]

/-- For $d>0$ reads at frequency $x ∈ [0,1]$, replace the count by a normal with mean $dx$
and variance $dx(1-x)$. The resulting fraction has the law of $x$ plus centred normal noise
of variance $x(1-x)/d$, including the point masses at $x=0$ and $x=1$. -/
theorem gaussian_read {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {d : ℕ} (hd : 0 < d) :
    (gaussianReal (d * x) (d * x * (1 - x)).toNNReal).map (fun z : ℝ => z / d) =
      (gaussianReal 0 (x * (1 - x) / d).toNNReal).map (fun v => x + v) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hx₀ := hx.1
  have hx₁ := sub_nonneg.mpr hx.2
  rw [gaussianReal_map_div_const, gaussianReal_map_const_add, zero_add,
    mul_div_cancel_left₀ _ hd'.ne']
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_div, NNReal.coe_mk,
    Real.coe_toNNReal _ (by positivity : 0 ≤ d * x * (1 - x)),
    Real.coe_toNNReal _ (by positivity : 0 ≤ x * (1 - x) / d)]
  field_simp

/-- For pool size $N$, switch parameter $r$, depth $d$ and observation $y$, the scalar
prediction has mean $m'=(1-2r)m+r$ and variance $P=(1-2r)^2 V+r(1-r)/N$, where $m$ and $V$
are the input mean and variance. With both means and observations centred at $1/2$, the Kalman
step gives mean $m'+K(y-m')$ in original units and variance $(1-K)P$. The gain is
$K=P/(P+1/(4d))$ for positive depth. At depth zero the prediction alone gives this formula
with $K=0$. These are algebraic identities with division by zero interpreted as zero. -/
theorem filterStep_eq (N d : ℕ) (r y : ℝ) (b : Belief (Fin 1)) :
    let F := !![1 - 2 * r]
    let Q := !![r * (1 - r) / N]
    let c := if d = 0 then predict F Q b else
      step F Q 1 !![1 / (4 * (d : ℝ))] (toLp 2 ![y - 1 / 2]) b
    let m := (1 - 2 * r) * (b.mean 0 + 1 / 2) + r
    let P := (1 - 2 * r) ^ 2 * b.cov 0 0 + r * (1 - r) / N
    let K := if d = 0 then 0 else P / (P + 1 / (4 * (d : ℝ)))
    c.mean 0 + 1 / 2 = m + K * (y - m) ∧ c.cov 0 0 = (1 - K) * P := by
  by_cases hd : d = 0 <;>
    simp [hd, step, predict, update, gain, Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul,
      Matrix.vecHead, dotProduct, Ring.inverse_eq_inv, div_eq_mul_inv] <;>
    constructor <;> ring

/-- The forward recursion for pool size $N$, switch parameter $r$, depths $d$ and observed
fractions $y$. The mean is stored relative to $1/2$. Start at centred mean zero and variance
$1/(4N)$. At block $i+1$ use array index $i$. Predict with slope $1-2r$ and process variance
$r(1-r)/N$. For positive depth update with $y_i-1/2$ and variance $1/(4d_i)$; otherwise keep
the prediction. All real inputs are allowed algebraically, with zero inverse at zero. -/
def poolFilter (N : ℕ) (r : ℝ) (d : ℕ → ℕ) (y : ℕ → ℝ) : ℕ → Belief (Fin 1)
  | 0 => ⟨0, !![1 / (4 * (N : ℝ))]⟩
  | i + 1 =>
    let F := !![1 - 2 * r]
    let Q := !![r * (1 - r) / N]
    let b := poolFilter N r d y i
    if d i = 0 then predict F Q b else
      step F Q 1 !![1 / (4 * (d i : ℝ))] (toLp 2 ![y i - 1 / 2]) b

/-- The scalar Rauch–Tung–Striebel recursion at time $i$ with $k$ later blocks, in original
frequency units. For pool size $N$, switch parameter $r$, depths $d$ and fractions $y$, write
$m_i,V_i$ for the forward moments with $1/2$ restored to the mean. The terminal pair at
$i+k$ is the forward pair. For $A=1-2r$, $P=A^2 V_i+r(1-r)/N$ and $J=V_i A/P$, the backward
step from pair $(u,t)$ at $i+1$ returns $(m_i+J(u-A m_i-r),V_i+J^2(t-P))$. Division by zero
is zero. This defines the moment pair without asserting a conditional-law identity. -/
def poolSmoother (N : ℕ) (r : ℝ) (d : ℕ → ℕ) (y : ℕ → ℝ) : ℕ → ℕ → ℝ × ℝ
  | i, 0 =>
    let b := poolFilter N r d y i
    (b.mean 0 + 1 / 2, b.cov 0 0)
  | i, k + 1 =>
    let b := poolFilter N r d y i
    let m := b.mean 0 + 1 / 2
    let V := b.cov 0 0
    let A := 1 - 2 * r
    let P := A ^ 2 * V + r * (1 - r) / N
    let J := V * A / P
    let next := poolSmoother N r d y (i + 1) k
    (m + J * (next.1 - (A * m + r)), V + J ^ 2 * (next.2 - P))

end

end Domains.Biology.StatisticalGenetics.PoolAllele
