/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ApproximateValueIterationComponentwise
public import CSLibExt.Algorithms.Lean.MDP.FutureDistribution
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius

/-!
# Weighted `L_p` error bounds for approximate policy iteration

For a finite discounted MDP, these bounds control the loss `V* - V^{π_k}` of a sequence of
deterministic policies in a weighted `L_p` norm `‖·‖_{p,ν}`, from errors measured in another
weighted norm `‖·‖_{p,μ}`, through coefficients `c_m` that bound `ν P^{σ_1} ⋯ P^{σ_m}` by `c_m μ`
for all deterministic rules `σ_1, …, σ_m` (`futureStateWeights`).

## Main statements

* `lp_optimalValue_sub_policyValue_le_of_greedyLoss`: errors in the greedy step, measured by the
  loss `T V^{π_k} - T^{π_{k+1}} V^{π_k}`.
* `lp_optimalValue_sub_policyValue_approxPI_le`: errors in the evaluation step of approximate
  policy iteration.

## Implementation notes

One step: `V* - V^{π'} ≤ γ P^{π*} (V* - V^π) + (I - γ P^{π'})⁻¹ ℓ` with
`ℓ = T V^π - T^{π'} V^π`, from `policyValue_sub_eq_mrpValue_residual`; unrolled with
`le_unrolled`. The loss is then below a finite sum of nonnegative matrices applied to the errors;
Hölder's inequality in each row, the coefficients `c_m` on the expansion of
`(I - γ P)⁻¹ = ∑ᵢ γⁱ Pⁱ` (`tendsto_mrpValue`), and Minkowski's inequality give the bounds.

## References

* A. Lazaric, M. Ghavamzadeh and R. Munos, *Analysis of Classification-based Policy Iteration
  Algorithms*, Journal of Machine Learning Research 17(19), 1–30, 2016 (not read; unverified).
* R. Munos, *Error Bounds for Approximate Policy Iteration*, Proceedings of the Twentieth
  International Conference on Machine Learning (ICML 2003), 560–567 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Matrix Simplex Filter Topology Finset Convexity
open MathlibExt.LinearAlgebra.Matrix.PerronFrobeniusWanted (mulVec_mono)

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {M : MDP S A ℝ} {γ : ℝ}

/-! ### Products of transition matrices -/

-- The product `P^{f 0} ⋯ P^{f (m - 1)}` of the transition matrices of the first `m` rules of `f`.
private noncomputable def rowProd (M : MDP S A ℝ) (f : ℕ → S → A) : ℕ → Matrix S S ℝ
  | 0 => 1
  | m + 1 => rowProd M f m * transitionMatrix M (f m)

omit [Fintype A] in
private theorem futureStateWeights_eq_vecMul (ν : StdSimplex ℝ S) (f : ℕ → S → A) (m : ℕ) :
    futureStateWeights M ν m (fun t => f t) = (fun y => ν.weights y) ᵥ* rowProd M f m := by
  induction m with
  | zero =>
    funext y
    simp [futureStateWeights, rowProd]
  | succ m ih =>
    change futureStateWeights M ν m (fun t => f t) ᵥ* transitionMatrix M (f m) = _
    rw [ih, rowProd, vecMul_vecMul]

omit [Fintype A] in
private theorem rowProd_block (f : ℕ → S → A) (g : S → A) (m n : ℕ)
    (h : ∀ t, m ≤ t → t < m + n → f t = g) :
    rowProd M f (m + n) = rowProd M f m * transitionMatrix M g ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, rowProd, ih (fun t h1 h2 => h t h1 (by omega)),
      h (m + n) (by omega) (by omega), pow_succ, mul_assoc]

omit [Fintype A] in
-- The weights of `ν` moved by `j` steps of `g₁`, `i` steps of `g₂` and `l` steps of `g₃` are
-- bounded by `c (j + i + l) μ`.
private theorem vecMul_three_le (ν : StdSimplex ℝ S) {μ : S → ℝ} {c : ℕ → ℝ}
    (g₁ g₂ g₃ : S → A) (j i l : ℕ)
    (hc : ∀ (σ : Fin (j + i + l) → S → A) y,
      futureStateWeights M ν (j + i + l) σ y ≤ c (j + i + l) * μ y) (y : S) :
    ((fun y => ν.weights y) ᵥ* (transitionMatrix M g₁ ^ j * transitionMatrix M g₂ ^ i *
      transitionMatrix M g₃ ^ l)) y ≤ c (j + i + l) * μ y := by
  set f : ℕ → S → A := fun t => if t < j then g₁ else if t < j + i then g₂ else g₃
  have h1 := rowProd_block (M := M) f g₁ 0 j fun t _ ht => by simp [f, show t < j by omega]
  have h2 := rowProd_block (M := M) f g₂ j i fun t ht ht' => by
    simp [f, show ¬ t < j by omega, show t < j + i by omega]
  have h3 := rowProd_block (M := M) f g₃ (j + i) l fun t ht _ => by
    simp [f, show ¬ t < j by omega, show ¬ t < j + i by omega]
  rw [zero_add, rowProd, one_mul] at h1
  rw [h1] at h2
  rw [h2] at h3
  have := hc (fun t => f t) y
  rwa [futureStateWeights_eq_vecMul, h3] at this

/-! ### Two inequalities on sums -/

/-- **Sums of tails bounded by a weighted series.** Let $g_0, g_1, \dots$ be nonnegative real
numbers and $D$ a real number with $\sum_{m < N} (m + 1)\, g_m \le D$ for every $N$. Then for
every $K$,

$$
\sum_{j < K} \sum_{i \ge 0} g_{j + i} \le D.
$$

Source: derived here. -/
theorem sum_tsum_tail_le {g : ℕ → ℝ} (hg : ∀ m, 0 ≤ g m) {D : ℝ}
    (hD : ∀ N, ∑ m ∈ range N, ((m : ℝ) + 1) * g m ≤ D) (K : ℕ) :
    ∑ j ∈ range K, ∑' i, g (j + i) ≤ D := by
  have hs1 : Summable fun m : ℕ => ((m : ℝ) + 1) * g m :=
    summable_of_sum_range_le (fun m => mul_nonneg (by positivity) (hg m)) hD
  have hs : Summable g := hs1.of_nonneg_of_le hg fun m =>
    le_mul_of_one_le_left (hg m) (by linarith [m.cast_nonneg (α := ℝ)])
  have hmin : ∀ (K : ℕ), Summable fun m : ℕ => min ((m : ℝ) + 1) K * g m := fun K =>
    hs1.of_nonneg_of_le (fun m => mul_nonneg (le_min (by positivity) (Nat.cast_nonneg K)) (hg m))
      fun m => mul_le_mul_of_nonneg_right (min_le_left _ _) (hg m)
  have key : ∀ K : ℕ, ∑ j ∈ range K, ∑' i, g (j + i) ≤ ∑' m : ℕ, min ((m : ℝ) + 1) K * g m := by
    intro K
    induction K with
    | zero => simp [fun m : ℕ => min_eq_right (show (0 : ℝ) ≤ m + 1 by positivity)]
    | succ K ih =>
      set f : ℕ → ℝ := fun m => if K ≤ m then g m else 0
      have hf : Summable f := hs.of_nonneg_of_le
        (fun m => by simp only [f]; split_ifs <;> simp [hg]) fun m => by
          simp only [f]; split_ifs <;> simp [hg]
      have hshift : ∑' i, g (K + i) = ∑' m, f m := by
        rw [← hf.sum_add_tsum_nat_add K, sum_eq_zero fun m hm => by
          simp [f, show ¬ K ≤ m by simpa using hm], zero_add]
        exact tsum_congr fun i => by simp [f, add_comm]
      rw [sum_range_succ, hshift]
      refine (add_le_add ih le_rfl).trans_eq ?_
      rw [← (hmin K).tsum_add hf]
      refine tsum_congr fun m => ?_
      simp only [f, Nat.cast_succ]
      split_ifs with h
      · have h' : (K : ℝ) ≤ m := by exact_mod_cast h
        rw [min_eq_right (by linarith), min_eq_right (by linarith)]
        ring
      · have h' : (m : ℝ) + 1 ≤ K := by exact_mod_cast (show m + 1 ≤ K by omega)
        rw [min_eq_left h', min_eq_left (by linarith), add_zero]
  calc ∑ j ∈ range K, ∑' i, g (j + i) ≤ ∑' m : ℕ, min ((m : ℝ) + 1) K * g m := key K
    _ ≤ ∑' m : ℕ, ((m : ℝ) + 1) * g m :=
        (hmin K).tsum_le_tsum (fun m => mul_le_mul_of_nonneg_right (min_le_left _ _) (hg m)) hs1
    _ ≤ D := Real.tsum_le_of_sum_range_le (fun m => mul_nonneg (by positivity) (hg m)) hD

omit [DecidableEq S] in
/-- **A weighted $L_p$ bound from a sum of nonnegative matrices applied to small functions.** Let
$S$ be a finite set, $p \ge 1$, $\nu$ a probability vector on $S$, $\mu \ge 0$ weights on $S$, and
$T$ a finite index set. For each $t \in T$ let $Q_t$ be a matrix on $S$ with nonnegative entries,
$g_t \ge 0$ a function on $S$ and $\kappa_t \ge 0$ a number, such that
$\sum_s \nu(s)\, Q_t(s, y) \le \kappa_t\, \mu(y)$ for every $y$ and
$\sum_y \mu(y)\, g_t(y)^p \le \varepsilon^p$, with $\varepsilon \ge 0$. Let $W$ bound the row
masses, $\sum_{t \in T} \sum_y Q_t(s, y) \le W$ for every $s$, and let
$\sum_{t \in T} \kappa_t \le L$. If $d \ge 0$ and $\delta \ge 0$ satisfy
$d(s) \le \sum_{t \in T} (Q_t g_t)(s) + \delta$ for every $s$, then

$$
\Bigl(\sum_s \nu(s)\, |d(s)|^p\Bigr)^{1/p} \le W^{1 - 1/p} L^{1/p} \varepsilon + \delta.
$$

Source: derived here. -/
theorem lp_le_of_le_sum {ι : Type*} (T : Finset ι) {p : ℝ} (hp : 1 ≤ p)
    (ν : StdSimplex ℝ S) {μ : S → ℝ} (Q : ι → Matrix S S ℝ) (hQ : ∀ t i j, 0 ≤ Q t i j)
    (g : ι → S → ℝ) (hg : ∀ t y, 0 ≤ g t y) {W : ℝ} (hW : ∀ s, ∑ t ∈ T, ∑ y, Q t s y ≤ W)
    (κ : ι → ℝ) (hκ0 : ∀ t, 0 ≤ κ t) (hκ : ∀ t ∈ T, ∀ y, ∑ s, ν.weights s * Q t s y ≤ κ t * μ y)
    {L : ℝ} (hL : ∑ t ∈ T, κ t ≤ L) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ t ∈ T, ∑ y, μ y * g t y ^ p ≤ ε ^ p) {d : S → ℝ} (hd0 : 0 ≤ d) {δ : ℝ}
    (hδ : 0 ≤ δ) (hd : ∀ s, d s ≤ ∑ t ∈ T, (Q t *ᵥ g t) s + δ) :
    (∑ s, ν.weights s * |d s| ^ p) ^ (1 / p) ≤ W ^ (1 - 1 / p) * L ^ (1 / p) * ε + δ := by
  have hp0 : 0 < p := by linarith
  have hν := ν.weights_nonneg
  set b : S → ℝ := fun s => ∑ t ∈ T, (Q t *ᵥ g t) s with hb
  have hb' : ∀ s, b s = ∑ t ∈ T, ∑ y, Q t s y * g t y := fun s => rfl
  have hb0 : ∀ s, 0 ≤ b s := fun s => by
    rw [hb']
    exact sum_nonneg fun t _ => sum_nonneg fun y _ => mul_nonneg (hQ t s y) (hg t y)
  have hw0 : ∀ s, 0 ≤ ∑ t ∈ T, ∑ y, Q t s y := fun s =>
    sum_nonneg fun t _ => sum_nonneg fun y _ => hQ t s y
  have := ν.nonempty
  have hW0 : 0 ≤ W := (hw0 (Classical.arbitrary S)).trans (hW _)
  have hL0 : 0 ≤ L := (sum_nonneg fun t _ => hκ0 t).trans hL
  -- Hölder in each row
  have hrow : ∀ s, b s ^ p ≤ W ^ (p - 1) * ∑ t ∈ T, ∑ y, Q t s y * g t y ^ p := by
    intro s
    have hH := Real.inner_le_weight_mul_Lp_of_nonneg (T ×ˢ univ) hp (fun q => Q q.1 s q.2)
      (fun q => g q.1 q.2) (fun q => hQ _ _ _) (fun q => hg _ _)
    simp only [sum_product] at hH
    rw [← hb'] at hH
    have hX : 0 ≤ ∑ t ∈ T, ∑ y, Q t s y * g t y ^ p :=
      sum_nonneg fun t _ => sum_nonneg fun y _ =>
        mul_nonneg (hQ t s y) (Real.rpow_nonneg (hg t y) p)
    have h1 := Real.rpow_le_rpow (hb0 s) hH hp0.le
    rw [Real.mul_rpow (Real.rpow_nonneg (hw0 s) _) (Real.rpow_nonneg hX _),
      ← Real.rpow_mul (hw0 s),
      ← Real.rpow_mul hX, inv_mul_cancel₀ hp0.ne', Real.rpow_one,
      show (1 - p⁻¹) * p = p - 1 by field_simp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (hw0 s) (hW s) (by linarith)) hX)
  -- the weighted sum
  have hsum : ∑ s, ν.weights s * b s ^ p ≤ W ^ (p - 1) * (L * ε ^ p) := by
    have hWp : 0 ≤ W ^ (p - 1) := Real.rpow_nonneg hW0 _
    calc ∑ s, ν.weights s * b s ^ p
        ≤ ∑ s, ν.weights s * (W ^ (p - 1) * ∑ t ∈ T, ∑ y, Q t s y * g t y ^ p) :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hrow s) (hν s)
      _ = W ^ (p - 1) * ∑ t ∈ T, ∑ y, (∑ s, ν.weights s * Q t s y) * g t y ^ p := by
          simp only [mul_sum, sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun t _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun y _ => sum_congr rfl fun s _ => by ring
      _ ≤ W ^ (p - 1) * ∑ t ∈ T, ∑ y, (κ t * μ y) * g t y ^ p :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun t ht => sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_right (hκ t ht y) (Real.rpow_nonneg (hg t y) p)) hWp
      _ = W ^ (p - 1) * ∑ t ∈ T, κ t * ∑ y, μ y * g t y ^ p := by
          simp only [mul_sum, mul_assoc]
      _ ≤ W ^ (p - 1) * ∑ t ∈ T, κ t * ε ^ p :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun t ht =>
            mul_le_mul_of_nonneg_left (hε t ht) (hκ0 t)) hWp
      _ ≤ W ^ (p - 1) * (L * ε ^ p) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hε0 p)) hWp
  have hsum' : (∑ s, ν.weights s * b s ^ p) ^ (1 / p) ≤ W ^ (1 - 1 / p) * L ^ (1 / p) * ε := by
    refine (Real.rpow_le_rpow (sum_nonneg fun s _ => mul_nonneg (hν s)
      (Real.rpow_nonneg (hb0 s) p)) hsum (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hW0 _) (mul_nonneg hL0 (Real.rpow_nonneg hε0 p)),
      Real.mul_rpow hL0 (Real.rpow_nonneg hε0 p),
      ← Real.rpow_mul hW0, ← Real.rpow_mul hε0, mul_one_div_cancel hp0.ne', Real.rpow_one,
      show (p - 1) * (1 / p) = 1 - 1 / p by field_simp]
    ring
  -- Minkowski
  have hrp : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → (x ^ (1 / p) * y) ^ p = x * y ^ p :=
    fun x hx y hy => by
      rw [Real.mul_rpow (Real.rpow_nonneg hx _) hy, ← Real.rpow_mul hx, one_div_mul_cancel hp0.ne',
        Real.rpow_one]
  have hM := Real.Lp_add_le_of_nonneg univ (f := fun s => ν.weights s ^ (1 / p) * b s)
    (g := fun s => ν.weights s ^ (1 / p) * δ) hp
    (fun s _ => mul_nonneg (Real.rpow_nonneg (hν s) _) (hb0 s))
    (fun s _ => mul_nonneg (Real.rpow_nonneg (hν s) _) hδ)
  simp only [← mul_add] at hM
  rw [sum_congr rfl fun s _ => hrp _ (hν s) _ (add_nonneg (hb0 s) hδ),
    sum_congr rfl fun s _ => hrp _ (hν s) _ (hb0 s),
    sum_congr rfl fun s _ => hrp _ (hν s) _ hδ, ← sum_mul, ν.total_of_fintype, one_mul,
    ← Real.rpow_mul hδ, mul_one_div_cancel hp0.ne', Real.rpow_one] at hM
  have hle : ∑ s, ν.weights s * |d s| ^ p ≤ ∑ s, ν.weights s * (b s + δ) ^ p :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
      (by rw [abs_of_nonneg (hd0 s)]; exact hd s) hp0.le) (hν s)
  calc (∑ s, ν.weights s * |d s| ^ p) ^ (1 / p)
      ≤ (∑ s, ν.weights s * (b s + δ) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (sum_nonneg fun s _ => mul_nonneg (hν s) (Real.rpow_nonneg
          (abs_nonneg _) p)) hle (by positivity)
    _ ≤ (∑ s, ν.weights s * b s ^ p) ^ (1 / p) + δ := hM
    _ ≤ W ^ (1 - 1 / p) * L ^ (1 / p) * ε + δ := add_le_add hsum' le_rfl

/-! ### The resolvent of a deterministic policy -/

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
include hM hγ0 hγ1

omit [Fintype A] in
/-- **The resolvent of a deterministic policy has nonnegative entries.** For a Markov decision
process with finitely many states and stochastic transitions, $0 \le \gamma < 1$ and a
deterministic policy $\sigma$ with transition matrix $P^\sigma$, every entry of
$(I - \gamma P^\sigma)^{-1}$ is nonnegative.

Source: derived here. -/
theorem resolvent_nonneg (σ : S → A) (i j : S) :
    0 ≤ (1 - γ • transitionMatrix M σ)⁻¹ i j := by
  have h := inv_mulVec_eq_mrpValue (transitionMatrix_mem_rowStochastic hM σ) hγ0 hγ1
    (Pi.single j 1)
  have hv := congrFun h i
  rw [mulVec_single_one] at hv
  change _ = _ at hv
  simp only [col_apply] at hv
  rw [hv]
  exact mrpValue_nonneg _ hγ0 hγ1 (Pi.single_nonneg.2 zero_le_one) i

omit [Fintype A] in
/-- **The rows of the resolvent of a deterministic policy sum to $1/(1 - \gamma)$.** For a Markov
decision process with finitely many states and stochastic transitions, $0 \le \gamma < 1$ and a
deterministic policy $\sigma$ with transition matrix $P^\sigma$, the matrix
$(I - \gamma P^\sigma)^{-1}$ maps the constant function $1$ to the constant function
$1/(1 - \gamma)$.

Source: derived here. -/
theorem resolvent_mulVec_one (σ : S → A) :
    (1 - γ • transitionMatrix M σ)⁻¹ *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 / (1 - γ) := by
  rw [inv_mulVec_eq_mrpValue (transitionMatrix_mem_rowStochastic hM σ) hγ0 hγ1,
    mrpValue_const]

omit [Fintype A] in
/-- **A bound on the resolvent from the partial sums of its series.** For a Markov decision
process with finitely many states and stochastic transitions, $0 \le \gamma < 1$, a deterministic
policy $\sigma$ with transition matrix $P^\sigma$, a real number $a$, functions $\omega$ and $f$ on
the states and a real number $B$: if $a \sum_{i < n} \gamma^i\, \omega \cdot (P^\sigma)^i f \le B$
for every $n$, then $a\, \omega \cdot (I - \gamma P^\sigma)^{-1} f \le B$.

Source: derived here. -/
theorem dot_resolvent_le (σ : S → A) (a : ℝ) (ω f : S → ℝ) {B : ℝ}
    (h : ∀ n, a * ∑ i ∈ range n, γ ^ i * (ω ⬝ᵥ (transitionMatrix M σ ^ i *ᵥ f)) ≤ B) :
    a * (ω ⬝ᵥ ((1 - γ • transitionMatrix M σ)⁻¹ *ᵥ f)) ≤ B := by
  rw [inv_mulVec_eq_mrpValue (transitionMatrix_mem_rowStochastic hM σ) hγ0 hγ1]
  have ht := tendsto_mrpValue (transitionMatrix_mem_rowStochastic hM σ) hγ0 hγ1 f
  have hd : Tendsto (fun n => a * (ω ⬝ᵥ ∑ i ∈ range n, γ ^ i • (transitionMatrix M σ ^ i *ᵥ f)))
      atTop (𝓝 (a * (ω ⬝ᵥ mrpValue (transitionMatrix M σ)
        (transitionMatrix_mem_rowStochastic hM σ) hγ0 hγ1 f))) :=
    ((continuous_const.dotProduct continuous_id).tendsto _ |>.comp ht).const_mul a
  refine le_of_tendsto' hd fun n => ?_
  simpa [dotProduct_sum, dotProduct_smul] using h n

omit [Fintype A] in
/-- **The resolvent times a nonnegative matrix is nonnegative.** For a Markov decision process
with finitely many states and stochastic transitions, $0 \le \gamma < 1$, a deterministic policy
$\sigma$ with transition matrix $P^\sigma$ and a matrix $X$ with nonnegative entries, every entry of
$(I - \gamma P^\sigma)^{-1} X$ is nonnegative.

Source: derived here. -/
theorem resolvent_mul_nonneg (σ : S → A) {X : Matrix S S ℝ} (hX : ∀ i j, 0 ≤ X i j)
    (i j : S) : 0 ≤ ((1 - γ • transitionMatrix M σ)⁻¹ * X) i j :=
  sum_nonneg fun z _ => mul_nonneg (resolvent_nonneg hM hγ0 hγ1 σ i z) (hX z j)

/-! ### One step of policy iteration -/

variable [Nonempty A]

-- One step: `V* - V^{π'} ≤ γ P^{π*} (V* - V^π) + (I - γ P^{π'})⁻¹ (T V^π - T^{π'} V^π)`, with
-- `π*` greedy for `V*`.
private theorem optimalValue_sub_policyValue_le_step (π π' : S → A) :
    optimalValue M γ hM hγ0 hγ1 - policyValue M γ hM hγ0 hγ1 π' ≤
      γ • (transitionMatrix M (greedy M γ (optimalValue M γ hM hγ0 hγ1)) *ᵥ
        (optimalValue M γ hM hγ0 hγ1 - policyValue M γ hM hγ0 hγ1 π)) +
      (1 - γ • transitionMatrix M π')⁻¹ *ᵥ
        (bellman M γ (policyValue M γ hM hγ0 hγ1 π) -
          policyBellman M γ π' (policyValue M γ hM hγ0 hγ1 π)) := by
  set Vs := optimalValue M γ hM hγ0 hγ1
  set Vπ := policyValue M γ hM hγ0 hγ1 π
  set ℓ := bellman M γ Vπ - policyBellman M γ π' Vπ
  have hP' := transitionMatrix_mem_rowStochastic hM π'
  have hVs : policyBellman M γ (greedy M γ Vs) Vs = Vs :=
    (policyBellman_greedy Vs).trans (bellman_optimalValue hM hγ0 hγ1)
  have h1 := policyBellman_sub_policyBellman (M := M) (γ := γ) (greedy M γ Vs) Vs Vπ
  rw [hVs] at h1
  have h2 : Vπ - policyValue M γ hM hγ0 hγ1 π' =
      mrpValue _ hP' hγ0 hγ1 (Vπ - policyBellman M γ π' Vπ) := by
    rw [← neg_sub, policyValue_sub_eq_mrpValue_residual hM hγ0 hγ1 π' Vπ, ← mrpValue_neg,
      neg_sub]
  have hle : Vπ - policyBellman M γ π' Vπ ≤ ℓ := sub_le_sub_right
    ((policyBellman_policyValue hM hγ0 hγ1 π).symm.le.trans
      (policyBellman_le_bellman (M := M) (γ := γ) π Vπ)) _
  have h3 : Vπ - policyValue M γ hM hγ0 hγ1 π' ≤ mrpValue _ hP' hγ0 hγ1 ℓ :=
    h2 ▸ mrpValue_mono hP' hγ0 hγ1 hle
  have h4 := policyBellman_sub_policyBellman (M := M) (γ := γ) π' Vπ
    (policyValue M γ hM hγ0 hγ1 π')
  rw [policyBellman_policyValue hM hγ0 hγ1 π'] at h4
  have h5 := mulVec_mono (transitionMatrix M π') (fun _ _ => nonneg_of_mem_rowStochastic hP') _ _
    h3
  rw [inv_mulVec_eq_mrpValue hP' hγ0 hγ1]
  intro s
  have e1 := congrFun h1 s
  have e4 := congrFun h4 s
  have e5 := mrpValue_eq hP' hγ0 hγ1 ℓ s
  have e6 := policyBellman_le_bellman (M := M) (γ := γ) (greedy M γ Vs) Vπ s
  have e7 := mul_le_mul_of_nonneg_left (h5 s) hγ0
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at e1 e4 ⊢
  simp only [mulVec, dotProduct, Pi.sub_apply] at e4 e7
  simp only [ℓ, Pi.sub_apply] at e5 e7 ⊢
  linarith

omit [DecidableEq S] hM hγ0 hγ1 in
-- If `π'` is greedy for `J`, the greedy loss at `V^π` is at most `γ (P^{π'} - P^σ) (J - V^π)`,
-- with `σ` greedy for `V^π`.
private theorem greedyLoss_le (V J : S → ℝ) (π' : S → A)
    (hπ' : policyBellman M γ π' J = bellman M γ J) :
    bellman M γ V - policyBellman M γ π' V ≤
      γ • (transitionMatrix M π' *ᵥ (J - V)) -
        γ • (transitionMatrix M (greedy M γ V) *ᵥ (J - V)) := by
  have h1 := policyBellman_sub_policyBellman (M := M) (γ := γ) (greedy M γ V) J V
  have h2 := policyBellman_sub_policyBellman (M := M) (γ := γ) π' J V
  rw [policyBellman_greedy] at h1
  intro s
  have e1 := congrFun h1 s
  have e2 := congrFun h2 s
  have e3 := policyBellman_le_bellman (M := M) (γ := γ) (greedy M γ V) J s
  have e4 := congrFun hπ' s
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
  linarith

omit [DecidableEq S] [Fintype A] [Nonempty A] hγ0 hγ1 in
-- The coefficients are nonnegative.
private theorem coeff_nonneg [Nonempty A] (ν : StdSimplex ℝ S) {μ : S → ℝ} (hμ : 0 ≤ μ)
    {c : ℕ → ℝ} (m : ℕ) (hc : ∀ (σ : Fin m → S → A) y, futureStateWeights M ν m σ y ≤ c m * μ y) :
    0 ≤ c m := by
  have h1 := (futureStateWeights_stochastic hM ν m fun _ => Classical.arbitrary (S → A)).2
  have h2 : 1 ≤ c m * ∑ y, μ y := by
    rw [← h1, mul_sum]
    exact sum_le_sum fun y _ => hc _ y
  by_contra h
  have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h)
    (sum_nonneg fun y (_ : y ∈ univ) => hμ y)
  linarith

omit [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] hM hγ0 hγ1 in
/-- **A product of real powers.** For real numbers $a \ge 0$, $C \ge 0$ and $p$,
$a^{1 - 1/p} (a C)^{1/p} = C^{1/p} a$.

Source: derived here. -/
theorem rpow_mul_rpow_eq {a C p : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) :
    a ^ (1 - 1 / p) * (a * C) ^ (1 / p) = C ^ (1 / p) * a := by
  rw [Real.mul_rpow ha hC, ← mul_assoc, ← Real.rpow_add' ha (by simp), sub_add_cancel,
    Real.rpow_one, mul_comm]

/-! ### The common bound -/

-- If `0 ≤ d (n + 1) ≤ γ P^{π*} d n + ∑_{b < r} a (I - γ P^{ρ n})⁻¹ (P^{τ n b})^l g n` with
-- `‖g n‖_{p,μ} ≤ ε`, and the coefficients `c (m + l)` have
-- `(1 - γ)² ∑ₘ (m + 1) γ^m c (m + l) ≤ C`, then
-- `‖d K‖_{p,ν} ≤ C ^ (1/p) (r a / (1 - γ)²) ε + γ^K max d 0`.
private theorem lp_le_of_step {p : ℝ} (hp : 1 ≤ p) (ν : StdSimplex ℝ S) {μ : S → ℝ}
    (hμ : 0 ≤ μ) {c : ℕ → ℝ}
    (l : ℕ) (hc : ∀ m (σ : Fin (m + l) → S → A) y,
      futureStateWeights M ν (m + l) σ y ≤ c (m + l) * μ y) {C : ℝ}
    (hC : ∀ N, (1 - γ) ^ 2 * ∑ m ∈ range N, ((m : ℝ) + 1) * γ ^ m * c (m + l) ≤ C)
    (r : ℕ) {a : ℝ} (ha : 0 ≤ a) (ρ : ℕ → S → A) (τ : ℕ → Fin r → S → A)
    (d g : ℕ → S → ℝ) (hd0 : ∀ n, 0 ≤ d n) (hg : ∀ n y, 0 ≤ g n y)
    (hd : ∀ n, d (n + 1) ≤
      γ • (transitionMatrix M (greedy M γ (optimalValue M γ hM hγ0 hγ1)) *ᵥ d n) +
        ∑ b, a • (((1 - γ • transitionMatrix M (ρ n))⁻¹ * transitionMatrix M (τ n b) ^ l) *ᵥ
          g n))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ n, ∑ y, μ y * g n y ^ p ≤ ε ^ p) {D : ℝ}
    (hD : ∀ s, d 0 s ≤ D) (K : ℕ) :
    (∑ s, ν.weights s * |d K s| ^ p) ^ (1 / p) ≤
      C ^ (1 / p) * (r * a / (1 - γ) ^ 2) * ε + γ ^ K * D := by
  classical
  set Ps := transitionMatrix M (greedy M γ (optimalValue M γ hM hγ0 hγ1))
  have hPs : Ps ∈ rowStochastic ℝ S := transitionMatrix_mem_rowStochastic hM _
  have hPsj : ∀ j, Ps ^ j ∈ rowStochastic ℝ S := fun j => pow_mem hPs j
  have h1γ : 0 < 1 - γ := by linarith
  set R : (S → A) → Matrix S S ℝ := fun σ => (1 - γ • transitionMatrix M σ)⁻¹
  set X : ℕ → Fin r → Matrix S S ℝ := fun n b => transitionMatrix M (τ n b) ^ l
  have hX : ∀ n b, X n b ∈ rowStochastic ℝ S := fun n b =>
    pow_mem (transitionMatrix_mem_rowStochastic hM _) l
  set u : ℕ → S → ℝ := fun n => ∑ b, a • ((R (ρ n) * X n b) *ᵥ g n)
  have hU := le_unrolled (Q := fun _ => Ps) (fun _ _ _ => nonneg_of_mem_rowStochastic hPs) hγ0
    d u hd K
  simp only [unrolled, stageProd_const] at hU
  have hc0 : ∀ m, 0 ≤ c (m + l) := fun m => coeff_nonneg hM ν hμ (m + l) (hc m)
  have hC0 : 0 ≤ C := by simpa using hC 0
  have := ν.nonempty
  have hD0 : 0 ≤ D := (hd0 0 (Classical.arbitrary S)).trans (hD _)
  -- the coefficients
  set f : ℕ → ℝ := fun m => γ ^ m * c (m + l)
  have hf0 : ∀ m, 0 ≤ f m := fun m => mul_nonneg (pow_nonneg hγ0 m) (hc0 m)
  have hfD : ∀ N, ∑ m ∈ range N, ((m : ℝ) + 1) * f m ≤ C / (1 - γ) ^ 2 := fun N => by
    rw [le_div_iff₀ (by positivity), mul_comm]
    simpa only [f, mul_assoc] using hC N
  have hfs : Summable f := (summable_of_sum_range_le (fun m => mul_nonneg (by positivity) (hf0 m))
    hfD).of_nonneg_of_le hf0 fun m => le_mul_of_one_le_left (hf0 m)
      (by linarith [m.cast_nonneg (α := ℝ)])
  set j : ℕ → ℕ := fun k => K - 1 - k
  set Q : ℕ × Fin r → Matrix S S ℝ := fun q =>
    γ ^ j q.1 • (Ps ^ j q.1 * (a • (R (ρ q.1) * X q.1 q.2)))
  set κ : ℕ × Fin r → ℝ := fun q => a * ∑' i, f (j q.1 + i)
  have hQ : ∀ q i k, 0 ≤ Q q i k := fun q i k => mul_nonneg (pow_nonneg hγ0 _)
    (sum_nonneg fun z _ => mul_nonneg (nonneg_of_mem_rowStochastic (hPsj _))
      (mul_nonneg ha (resolvent_mul_nonneg hM hγ0 hγ1 _
        (fun _ _ => nonneg_of_mem_rowStochastic (hX _ _)) _ _)))
  -- row masses
  have hrow : ∀ q s, ∑ y, Q q s y = γ ^ j q.1 * a / (1 - γ) := fun q s => by
    have h := congrFun (show Q q *ᵥ (1 : S → ℝ) = fun _ => γ ^ j q.1 * a / (1 - γ) by
      simp only [Q, smul_mulVec, ← mulVec_mulVec, one_vecMul_of_mem_rowStochastic (hX _ _)]
      rw [show (1 : S → ℝ) = fun _ => 1 from rfl, resolvent_mulVec_one hM hγ0 hγ1]
      funext s
      simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, ← sum_mul,
        sum_row_of_mem_rowStochastic (hPsj _)]
      ring) s
    simpa [mulVec, dotProduct] using h
  have hW : ∀ s, ∑ q ∈ range K ×ˢ univ, ∑ y, Q q s y ≤ r * a / (1 - γ) ^ 2 := fun s => by
    simp only [hrow, sum_product, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg : ∑ k ∈ range K, γ ^ j k ≤ 1 / (1 - γ) := by
      rw [sum_range_reflect (fun k => γ ^ k) K, range_eq_Ico]
      simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := K) hγ0 hγ1
    calc ∑ k ∈ range K, (r : ℝ) * (γ ^ j k * a / (1 - γ))
        = r * a / (1 - γ) * ∑ k ∈ range K, γ ^ j k := by rw [mul_sum]; ring_nf
      _ ≤ r * a / (1 - γ) * (1 / (1 - γ)) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = r * a / (1 - γ) ^ 2 := by field_simp
  -- concentration
  have hκ : ∀ q ∈ range K ×ˢ univ, ∀ y, ∑ s, ν.weights s * Q q s y ≤ κ q * μ y := by
    intro q _ y
    have hcol : ∀ (v : S → ℝ) (N : Matrix S S ℝ), (v ᵥ* N) y = v ⬝ᵥ (N *ᵥ Pi.single y 1) :=
      fun v N => by rw [dotProduct_mulVec, dotProduct_single, mul_one]
    have e : ∑ s, ν.weights s * Q q s y = γ ^ j q.1 * a * (((fun y => ν.weights y) ᵥ*
        Ps ^ j q.1) ⬝ᵥ (R (ρ q.1) *ᵥ (X q.1 q.2 *ᵥ Pi.single y 1))) := by
      have hQ' : Q q = (γ ^ j q.1 * a) • (Ps ^ j q.1 * (R (ρ q.1) * X q.1 q.2)) := by
        simp only [Q, Matrix.mul_smul, smul_smul]
      rw [show ∑ s, ν.weights s * Q q s y = ((fun y => ν.weights y) ᵥ* Q q) y from rfl, hQ',
        vecMul_smul, Pi.smul_apply, smul_eq_mul, ← vecMul_vecMul, hcol, mulVec_mulVec]
    rw [e]
    refine dot_resolvent_le hM hγ0 hγ1 _ _ _ _ fun n => ?_
    have hsum : ∀ i, ((fun y => ν.weights y) ᵥ* Ps ^ j q.1) ⬝ᵥ
        (transitionMatrix M (ρ q.1) ^ i *ᵥ (X q.1 q.2 *ᵥ Pi.single y 1)) ≤
          c (j q.1 + i + l) * μ y := fun i => by
      have h := vecMul_three_le ν (greedy M γ (optimalValue M γ hM hγ0 hγ1)) (ρ q.1)
        (τ q.1 q.2) (j q.1) i l (hc (j q.1 + i)) y
      simpa only [mulVec_mulVec, dotProduct_mulVec, vecMul_vecMul, dotProduct_single, mul_one,
        mul_assoc] using h
    calc γ ^ j q.1 * a * ∑ i ∈ range n, γ ^ i * (((fun y => ν.weights y) ᵥ* Ps ^ j q.1) ⬝ᵥ
          (transitionMatrix M (ρ q.1) ^ i *ᵥ (X q.1 q.2 *ᵥ Pi.single y 1)))
        ≤ γ ^ j q.1 * a * ∑ i ∈ range n, γ ^ i * (c (j q.1 + i + l) * μ y) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hsum i) (pow_nonneg hγ0 i)) (by positivity)
      _ = a * (∑ i ∈ range n, f (j q.1 + i)) * μ y := by
          simp only [f, mul_sum, sum_mul, pow_add]
          exact sum_congr rfl fun i _ => by ring_nf
      _ ≤ κ q * μ y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Summable.sum_le_tsum _ (fun i _ => hf0 _) ((summable_nat_add_iff (j q.1)).2 hfs
            |>.congr fun i => by rw [add_comm])) ha) (hμ y)
  have hL : ∑ q ∈ range K ×ˢ univ, κ q ≤ r * a / (1 - γ) ^ 2 * C := by
    simp only [κ, sum_product, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    rw [sum_range_reflect (fun k => ∑' i, f (k + i)) K]
    calc a * ((r : ℝ) * ∑ k ∈ range K, ∑' i, f (k + i)) ≤ a * (r * (C / (1 - γ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (sum_tsum_tail_le hf0 hfD K) (Nat.cast_nonneg r)) ha
      _ = r * a / (1 - γ) ^ 2 * C := by ring
  have hεT : ∀ q ∈ (range K ×ˢ univ : Finset (ℕ × Fin r)), ∑ y, μ y * g q.1 y ^ p ≤ ε ^ p :=
    fun q _ => hε q.1
  have hdK : ∀ s, d K s ≤ ∑ q ∈ (range K ×ˢ univ : Finset (ℕ × Fin r)), (Q q *ᵥ g q.1) s +
      γ ^ K * D := by
    have hterm : ∀ k, γ ^ j k • (Ps ^ j k *ᵥ u k) = ∑ b, Q (k, b) *ᵥ g k := fun k => by
      simp only [u, mulVec_sum, smul_sum]
      refine sum_congr rfl fun b _ => ?_
      simp only [Q, smul_mulVec, ← mulVec_mulVec, mulVec_smul]
    intro s
    refine (hU s).trans ?_
    rw [sum_product, Pi.add_apply, Finset.sum_apply]
    refine add_le_add (le_of_eq (sum_congr rfl fun k _ => ?_)) ?_
    · rw [hterm k, Finset.sum_apply]
    · simp only [Pi.smul_apply, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 K)
      calc (Ps ^ K *ᵥ d 0) s ≤ ∑ y, (Ps ^ K) s y * D :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hD y)
              (nonneg_of_mem_rowStochastic (hPsj K))
        _ = D := by rw [← sum_mul, sum_row_of_mem_rowStochastic (hPsj K), one_mul]
  have h := lp_le_of_le_sum (range K ×ˢ univ) hp ν Q hQ (fun q => g q.1) (fun q => hg q.1) hW
    κ (fun q => mul_nonneg ha (tsum_nonneg fun i => hf0 _)) hκ hL hε0 hεT (hd0 K)
    (mul_nonneg (pow_nonneg hγ0 K) hD0) hdK
  rwa [rpow_mul_rpow_eq (by positivity) hC0] at h

omit hM [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] in
/-- **A limit superior bound from geometrically decaying excesses.** For $0 \le \gamma < 1$, a
sequence of nonnegative real numbers $F_k$, real numbers $B$ and $D$ and an index $k_0$ with
$F_{k_0 + K} \le B + \gamma^K D$ for every $K$, the limit superior of $F_k$ is at most $B$.

Source: derived here. -/
theorem limsup_le_of_shift {F : ℕ → ℝ} (hF : ∀ k, 0 ≤ F k) {B D : ℝ} (k₀ : ℕ)
    (h : ∀ K, F (k₀ + K) ≤ B + γ ^ K * D) : limsup F atTop ≤ B := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop F := isCoboundedUnder_le_of_le atTop hF
  refine le_of_forall_pos_le_add fun η hη => limsup_le_of_le hcob ?_
  have ht : Tendsto (fun K => γ ^ K * D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const D
  have ht' := (ht.comp (tendsto_sub_atTop_nat k₀)).eventually (gt_mem_nhds hη)
  filter_upwards [ht', eventually_ge_atTop k₀] with k hk hk0
  have := h (k - k₀)
  rw [Nat.add_sub_cancel' hk0] at this
  simp only [Function.comp_apply] at hk
  linarith

-- From weighted `L_p` norms to weighted sums of `p`-th powers.
omit hM hγ0 hγ1 [DecidableEq S] [Fintype A] [Nonempty A] in
private theorem sum_rpow_le_of_lp_le {p : ℝ} (hp : 1 ≤ p) {μ u : S → ℝ} (hμ : 0 ≤ μ) {ε : ℝ}
    (h : (∑ s, μ s * |u s| ^ p) ^ (1 / p) ≤ ε) : ∑ s, μ s * |u s| ^ p ≤ ε ^ p := by
  have hX : 0 ≤ ∑ s, μ s * |u s| ^ p :=
    sum_nonneg fun s _ => mul_nonneg (hμ s) (Real.rpow_nonneg (abs_nonneg _) p)
  have h' := Real.rpow_le_rpow (z := p) (Real.rpow_nonneg hX _) h (by linarith)
  rwa [← Real.rpow_mul hX, one_div_mul_cancel (by linarith), Real.rpow_one] at h'

omit [DecidableEq S] in
/-- **Weighted $L_p$ bound for policy iteration with errors in the greedy step.** Let a Markov
decision process have finitely many states, a nonempty finite set of actions, real rewards
$r(s, a)$ and transition probabilities $P(s' \mid s, a)$, nonnegative and with sum $1$ over $s'$,
and let $0 \le \gamma < 1$. For a deterministic policy $\sigma$, which plays the action
$\sigma(s)$ at the state $s$, let $P^\sigma$ be the matrix with entries
$P^\sigma(s, s') = P(s' \mid s, \sigma(s))$, let $T^\sigma W = r_\sigma + \gamma P^\sigma W$ with
$r_\sigma(s) = r(s, \sigma(s))$, and let $V^\sigma$ be the value of $\sigma$, the unique solution
of $V^\sigma = T^\sigma V^\sigma$. Let
$TW(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, W(s')\bigr)$, and let $V^*$ be
the optimal value, the unique solution of $V^* = T V^*$. Let $\nu$ be a probability vector on the
states, regarded as a row vector, and $\mu \ge 0$ weights on the states, and for $p \ge 1$ write
$\lVert u \rVert_{p, \nu} = \bigl(\sum_s \nu(s) \lvert u(s) \rvert^p\bigr)^{1/p}$, and similarly
$\lVert u \rVert_{p, \mu}$. Let $c_0, c_1, \dots$ be real numbers with
$\nu P^{\sigma_1} \cdots P^{\sigma_m} \le c_m \mu$ entry by entry for every $m \ge 0$ and all
deterministic policies $\sigma_1, \dots, \sigma_m$ (for $m = 0$, $\nu \le c_0 \mu$), and let $C$
be a number with $(1 - \gamma)^2 \sum_{m \ge 0} (m + 1) \gamma^m c_m \le C$. Let
$\pi_0, \pi_1, \dots$ be deterministic policies, let
$\ell_k = T V^{\pi_k} - T^{\pi_{k+1}} V^{\pi_k}$, a nonnegative function, be the loss of the
step from $\pi_k$ to $\pi_{k+1}$, and let $k_0 \ge 0$ and $\varepsilon$ be such that
$\lVert \ell_k \rVert_{p, \mu} \le \varepsilon$ for every $k \ge k_0$. Then:

1. for every $K \ge 0$, $\lVert V^* - V^{\pi_{k_0 + K}} \rVert_{p, \nu} \le
   C^{1/p} \varepsilon / (1 - \gamma)^2 + \gamma^K \max_s \lvert V^*(s) - V^{\pi_{k_0}}(s) \rvert$;
2. $\limsup_{k \to \infty} \lVert V^* - V^{\pi_k} \rVert_{p, \nu} \le
   C^{1/p} \varepsilon / (1 - \gamma)^2$.

Source: for $p = 1$, a bound of the same kind, with the losses of the greedy steps measured in a
weighted $L_1$ norm, is known for classification-based policy iteration: A. Lazaric, M. Ghavamzadeh
and R. Munos, *Analysis of Classification-based Policy Iteration Algorithms*, Journal of Machine
Learning Research 17(19), 1–30, 2016 (not read; unverified). Derived here: the bound for every $p
\ge 1$ with the coefficient $C$, the bound of item 1 after finitely many steps, and the proofs. -/
theorem lp_optimalValue_sub_policyValue_le_of_greedyLoss {p : ℝ} (hp : 1 ≤ p)
    (ν : StdSimplex ℝ S) {μ : S → ℝ} (hμ : 0 ≤ μ) {c : ℕ → ℝ}
    (hc : ∀ m (σ : Fin m → S → A) y, futureStateWeights M ν m σ y ≤ c m * μ y) {C : ℝ}
    (hC : ∀ N, (1 - γ) ^ 2 * ∑ m ∈ range N, ((m : ℝ) + 1) * γ ^ m * c m ≤ C)
    (π : ℕ → S → A) (k₀ : ℕ) {ε : ℝ}
    (hε : ∀ k, k₀ ≤ k → (∑ s, μ s * |bellman M γ (policyValue M γ hM hγ0 hγ1 (π k)) s -
      policyBellman M γ (π (k + 1)) (policyValue M γ hM hγ0 hγ1 (π k)) s| ^ p) ^ (1 / p) ≤ ε) :
    (∀ K, (∑ s, ν.weights s * |optimalValue M γ hM hγ0 hγ1 s -
        policyValue M γ hM hγ0 hγ1 (π (k₀ + K)) s| ^ p) ^ (1 / p) ≤
      C ^ (1 / p) * ε / (1 - γ) ^ 2 +
        γ ^ K * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (π k₀))) ∧
    limsup (fun k => (∑ s, ν.weights s * |optimalValue M γ hM hγ0 hγ1 s -
        policyValue M γ hM hγ0 hγ1 (π k) s| ^ p) ^ (1 / p)) atTop ≤
      C ^ (1 / p) * ε / (1 - γ) ^ 2 := by
  classical
  have hℓ0 : ∀ k y, 0 ≤ (bellman M γ (policyValue M γ hM hγ0 hγ1 (π k)) -
      policyBellman M γ (π (k + 1)) (policyValue M γ hM hγ0 hγ1 (π k))) y := fun k y =>
    sub_nonneg.2 (policyBellman_le_bellman (M := M) (γ := γ) _ _ y)
  have hε0 : 0 ≤ ε := (Real.rpow_nonneg (sum_nonneg fun s _ => mul_nonneg (hμ s)
    (Real.rpow_nonneg (abs_nonneg _) p)) _).trans (hε k₀ le_rfl)
  have hfin : ∀ K, (∑ s, ν.weights s * |optimalValue M γ hM hγ0 hγ1 s -
        policyValue M γ hM hγ0 hγ1 (π (k₀ + K)) s| ^ p) ^ (1 / p) ≤
      C ^ (1 / p) * ε / (1 - γ) ^ 2 +
        γ ^ K * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (π k₀)) := by
    intro K
    have h := lp_le_of_step hM hγ0 hγ1 hp ν hμ 0 (c := c) (fun m => hc m) (C := C)
      (by simpa using hC) 1 (a := 1) zero_le_one (fun n => π (k₀ + n + 1))
      (fun n _ => π (k₀ + n + 1))
      (fun n => optimalValue M γ hM hγ0 hγ1 - policyValue M γ hM hγ0 hγ1 (π (k₀ + n)))
      (fun n => bellman M γ (policyValue M γ hM hγ0 hγ1 (π (k₀ + n))) -
        policyBellman M γ (π (k₀ + n + 1)) (policyValue M γ hM hγ0 hγ1 (π (k₀ + n))))
      (fun n s => sub_nonneg.2 (policyValue_le_optimalValue hM hγ0 hγ1 _ s))
      (fun n => hℓ0 _) (fun n => by
        have := optimalValue_sub_policyValue_le_step hM hγ0 hγ1 (π (k₀ + n)) (π (k₀ + n + 1))
        simp only [pow_zero, mul_one, one_smul, Fin.sum_univ_one]
        exact this)
      hε0 (fun n => by
        have h := sum_rpow_le_of_lp_le hp hμ (hε _ (Nat.le_add_right k₀ n))
        refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) h
        have h0 := hℓ0 (k₀ + n) y
        rw [Pi.sub_apply] at h0 ⊢
        rw [abs_of_nonneg h0])
      (D := dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (π k₀)))
      (fun s => (le_abs_self _).trans (by
        rw [Pi.sub_apply, ← Real.dist_eq]; exact dist_le_pi_dist _ _ s)) K
    calc _ ≤ _ := h
      _ = _ := by push_cast; ring
  exact ⟨hfin, limsup_le_of_shift hγ0 hγ1 (fun k => Real.rpow_nonneg (sum_nonneg fun s _ =>
    mul_nonneg (ν.weights_nonneg s) (Real.rpow_nonneg (abs_nonneg _) p)) _) k₀ hfin⟩

omit [DecidableEq S] in
/-- **Weighted $L_p$ bound for approximate policy iteration.** Let a Markov decision process have
finitely many states, a nonempty finite set of actions, real rewards $r(s, a)$ and transition
probabilities $P(s' \mid s, a)$, nonnegative and with sum $1$ over $s'$, and let
$0 \le \gamma < 1$. For a deterministic policy $\sigma$, which plays the action $\sigma(s)$ at the
state $s$, let $P^\sigma$ be the matrix with entries $P^\sigma(s, s') = P(s' \mid s, \sigma(s))$,
let $T^\sigma W = r_\sigma + \gamma P^\sigma W$ with $r_\sigma(s) = r(s, \sigma(s))$, and let
$V^\sigma$ be the value of $\sigma$, the unique solution of $V^\sigma = T^\sigma V^\sigma$. Let
$TW(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, W(s')\bigr)$, and let $V^*$ be
the optimal value, the unique solution of $V^* = T V^*$. Let $\nu$ be a probability vector on the
states, regarded as a row vector, and $\mu \ge 0$ weights on the states, and for $p \ge 1$ write
$\lVert u \rVert_{p, \nu} = \bigl(\sum_s \nu(s) \lvert u(s) \rvert^p\bigr)^{1/p}$, and similarly
$\lVert u \rVert_{p, \mu}$. Let $c_1, c_2, \dots$ be real numbers with
$\nu P^{\sigma_1} \cdots P^{\sigma_m} \le c_m \mu$ entry by entry for every $m \ge 1$ and all
deterministic policies $\sigma_1, \dots, \sigma_m$, and let $C$ be a number with
$(1 - \gamma)^2 \sum_{m \ge 1} m \gamma^{m - 1} c_m \le C$. Let $\pi_0, \pi_1, \dots$ be
deterministic policies and $J_0, J_1, \dots$ functions on the states such that $\pi_{k+1}$ is
greedy for $J_k$, that is, $T^{\pi_{k+1}} J_k = T J_k$, let $e_k = J_k - V^{\pi_k}$ be the
evaluation error, and let $k_0 \ge 0$ and $\varepsilon$ be such that
$\lVert e_k \rVert_{p, \mu} \le \varepsilon$ for every $k \ge k_0$. Then:

1. for every $K \ge 0$, $\lVert V^* - V^{\pi_{k_0 + K}} \rVert_{p, \nu} \le
   \frac{2 \gamma}{(1 - \gamma)^2} C^{1/p} \varepsilon +
   \gamma^K \max_s \lvert V^*(s) - V^{\pi_{k_0}}(s) \rvert$;
2. $\limsup_{k \to \infty} \lVert V^* - V^{\pi_k} \rVert_{p, \nu} \le
   \frac{2 \gamma}{(1 - \gamma)^2} C^{1/p} \varepsilon$.

Source: for $p = 2$, an asymptotic bound of the same kind for approximate policy iteration, with the
evaluation errors measured in weighted quadratic norms, is known: R. Munos, *Error Bounds for
Approximate Policy Iteration*, Proceedings of the Twentieth International Conference on Machine
Learning (ICML 2003), 560–567 (not read; unverified). Derived here: the bound for every $p \ge 1$
with the coefficient $C$, the bound of item 1 after finitely many steps, and the proofs. -/
theorem lp_optimalValue_sub_policyValue_approxPI_le {p : ℝ} (hp : 1 ≤ p)
    (ν : StdSimplex ℝ S) {μ : S → ℝ} (hμ : 0 ≤ μ) {c : ℕ → ℝ}
    (hc : ∀ m (σ : Fin (m + 1) → S → A) y,
      futureStateWeights M ν (m + 1) σ y ≤ c (m + 1) * μ y) {C : ℝ}
    (hC : ∀ N, (1 - γ) ^ 2 * ∑ m ∈ range N, ((m : ℝ) + 1) * γ ^ m * c (m + 1) ≤ C)
    (π : ℕ → S → A) (J : ℕ → S → ℝ)
    (hπ : ∀ k, policyBellman M γ (π (k + 1)) (J k) = bellman M γ (J k)) (k₀ : ℕ) {ε : ℝ}
    (hε : ∀ k, k₀ ≤ k →
      (∑ s, μ s * |J k s - policyValue M γ hM hγ0 hγ1 (π k) s| ^ p) ^ (1 / p) ≤ ε) :
    (∀ K, (∑ s, ν.weights s * |optimalValue M γ hM hγ0 hγ1 s -
        policyValue M γ hM hγ0 hγ1 (π (k₀ + K)) s| ^ p) ^ (1 / p) ≤
      2 * γ / (1 - γ) ^ 2 * C ^ (1 / p) * ε +
        γ ^ K * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (π k₀))) ∧
    limsup (fun k => (∑ s, ν.weights s * |optimalValue M γ hM hγ0 hγ1 s -
        policyValue M γ hM hγ0 hγ1 (π k) s| ^ p) ^ (1 / p)) atTop ≤
      2 * γ / (1 - γ) ^ 2 * C ^ (1 / p) * ε := by
  classical
  have hε0 : 0 ≤ ε := (Real.rpow_nonneg (sum_nonneg fun s _ => mul_nonneg (hμ s)
    (Real.rpow_nonneg (abs_nonneg _) p)) _).trans (hε k₀ le_rfl)
  let τ : ℕ → Fin 2 → S → A := fun n b =>
    if b = 0 then π (k₀ + n + 1) else greedy M γ (policyValue M γ hM hγ0 hγ1 (π (k₀ + n)))
  have hstep : ∀ n, optimalValue M γ hM hγ0 hγ1 - policyValue M γ hM hγ0 hγ1 (π (k₀ + (n + 1))) ≤
      γ • (transitionMatrix M (greedy M γ (optimalValue M γ hM hγ0 hγ1)) *ᵥ
        (optimalValue M γ hM hγ0 hγ1 - policyValue M γ hM hγ0 hγ1 (π (k₀ + n)))) +
        ∑ b, γ • (((1 - γ • transitionMatrix M (π (k₀ + n + 1)))⁻¹ *
          transitionMatrix M (τ n b) ^ 1) *ᵥ
            fun y => |J (k₀ + n) y - policyValue M γ hM hγ0 hγ1 (π (k₀ + n)) y|) := by
    intro n
    have h1 := optimalValue_sub_policyValue_le_step hM hγ0 hγ1 (π (k₀ + n)) (π (k₀ + n + 1))
    have h2 := greedyLoss_le (policyValue M γ hM hγ0 hγ1 (π (k₀ + n))) (J (k₀ + n))
      (π (k₀ + n + 1)) (hπ (k₀ + n))
    have hP' := transitionMatrix_mem_rowStochastic hM (π (k₀ + n + 1))
    have hPσ := transitionMatrix_mem_rowStochastic hM
      (greedy M γ (policyValue M γ hM hγ0 hγ1 (π (k₀ + n))))
    have h3 := sub_mulVec_le_add_mulVec_abs (A := transitionMatrix M (π (k₀ + n + 1)))
      (B := transitionMatrix M (greedy M γ (policyValue M γ hM hγ0 hγ1 (π (k₀ + n)))))
      (fun _ _ => nonneg_of_mem_rowStochastic hP') (fun _ _ => nonneg_of_mem_rowStochastic hPσ)
      (J (k₀ + n) - policyValue M γ hM hγ0 hγ1 (π (k₀ + n)))
    rw [← smul_sub] at h2
    have h4 := mulVec_mono _ (resolvent_nonneg hM hγ0 hγ1 (π (k₀ + n + 1))) _ _
      (h2.trans (smul_le_smul_of_nonneg_left h3 hγ0))
    have ht0 : τ n 0 = π (k₀ + n + 1) := by simp [τ]
    have ht1 : τ n 1 = greedy M γ (policyValue M γ hM hγ0 hγ1 (π (k₀ + n))) := by simp [τ]
    have h5 : (1 - γ • transitionMatrix M (π (k₀ + n + 1)))⁻¹ *ᵥ
        (γ • ((transitionMatrix M (π (k₀ + n + 1)) +
          transitionMatrix M (greedy M γ (policyValue M γ hM hγ0 hγ1 (π (k₀ + n))))) *ᵥ
            |J (k₀ + n) - policyValue M γ hM hγ0 hγ1 (π (k₀ + n))|)) =
        ∑ b, γ • (((1 - γ • transitionMatrix M (π (k₀ + n + 1)))⁻¹ *
          transitionMatrix M (τ n b) ^ 1) *ᵥ
            fun y => |J (k₀ + n) y - policyValue M γ hM hγ0 hγ1 (π (k₀ + n)) y|) := by
      rw [Fin.sum_univ_two, ht0, ht1, pow_one, pow_one, mulVec_smul, add_mulVec, mulVec_add,
        smul_add, ← mulVec_mulVec, ← mulVec_mulVec]
      rfl
    intro s
    have a := h1 s
    have b := h4 s
    rw [h5] at b
    simp only [Pi.add_apply] at a ⊢
    exact a.trans (add_le_add le_rfl b)
  have hfin : ∀ K, (∑ s, ν.weights s * |optimalValue M γ hM hγ0 hγ1 s -
        policyValue M γ hM hγ0 hγ1 (π (k₀ + K)) s| ^ p) ^ (1 / p) ≤
      2 * γ / (1 - γ) ^ 2 * C ^ (1 / p) * ε +
        γ ^ K * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (π k₀)) := by
    intro K
    have h := lp_le_of_step hM hγ0 hγ1 hp ν hμ 1 (c := c) hc (C := C) hC 2 (a := γ) hγ0
      (fun n => π (k₀ + n + 1)) τ
      (fun n => optimalValue M γ hM hγ0 hγ1 - policyValue M γ hM hγ0 hγ1 (π (k₀ + n)))
      (fun n y => |J (k₀ + n) y - policyValue M γ hM hγ0 hγ1 (π (k₀ + n)) y|)
      (fun n s => sub_nonneg.2 (policyValue_le_optimalValue hM hγ0 hγ1 _ s))
      (fun n y => abs_nonneg _) hstep hε0 (fun n => by
        simpa only [abs_abs] using sum_rpow_le_of_lp_le hp hμ (hε _ (Nat.le_add_right k₀ n)))
      (D := dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (π k₀)))
      (fun s => (le_abs_self _).trans (by
        rw [Pi.sub_apply, ← Real.dist_eq]; exact dist_le_pi_dist _ _ s)) K
    calc _ ≤ _ := h
      _ = _ := by push_cast; ring
  exact ⟨hfin, limsup_le_of_shift hγ0 hγ1 (fun k => Real.rpow_nonneg (sum_nonneg fun s _ =>
    mul_nonneg (ν.weights_nonneg s) (Real.rpow_nonneg (abs_nonneg _) p)) _) k₀ hfin⟩

end Cslib.Algorithms.Lean.MarkovDecision
