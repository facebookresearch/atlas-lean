/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Temporal differences with a target refreshed every N steps

Deep Q-learning keeps a frozen copy of its weights, the target network, and refreshes it every `N`
gradient steps. With a linear value `w ↦ Φ w`, expected updates and a data law `D`, let `A = Φᵀ D
Φ`, `M = γ Φᵀ D P^π Φ` and `b = Φᵀ D r`. One gradient step with target `w̄` is `w ← w - α (A w - b -
M w̄)` (`tdStep`); `N` steps from the target give the next target (`targetUpdate`), and
`targetIterate` lists the targets. For `N = 1` this is the temporal-difference update; as `N → ∞`,
when `(I - α A)^N → 0`, it becomes fitted (projected) value iteration `w̄ ← A⁻¹ (b + M w̄)`.

* `targetIterate_sub`: with `K = A⁻¹ M` and `w*` a solution of `(A - M) w* = b`, one refresh
  multiplies the error by `T_N = K + (I - α A)^N (I - K)`; `T_1 = I - α (A - M)`; if
  `(I - α A)^N → 0`, then `T_N → K`; and if moreover `K^k → 0` (fitted value iteration
  converges), the targets converge to `w*` from every start for every `N` large enough.
* `targetNetwork_helps_or_hurts`: two examples. With `A = diag(1, 1/10)` and `K = [[3/2, -3], [1,
  -2]]`, the update with `N = 1` fails to converge from some start for every step size `α > 0`,
  while for `0 < α < 2` rare refreshes converge. With `A = I` and `K = -3 γ I` for `1/3 < γ < 1`,
  the update with `N = 1` converges for `0 < α < 2 / (1 + 3 γ)`, while for `0 < α < 2` rare
  refreshes diverge from every start other than `w*`.

So, when `(I - α A)^N → 0`, with rare refreshes the targets converge whenever fitted value iteration
does, and the two examples show that this condition is neither weaker nor stronger than the
convergence of temporal differences.

The first example comes from a decision process: two states with data, with features `e₁` and `e₂`
and data law `(10/11, 1/11)`, lead to two states without data with features `(3/2, -3) / γ` and `(1,
-2) / γ`. Then `A = (10/11) diag(1, 1/10)` and `A⁻¹ M` is the matrix `K` above; the factor `10/11`
only rescales the step size. The second is the case of one state with data and feature `1`, leading
to a state without data with feature `-3`.

The proofs are linear algebra. Inside a refresh the distance to `A⁻¹ (b + M w̄)` is multiplied by
`I - α A`, which gives `T_N`. If `K^k → 0`, some power `K^p` has operator norm below `1`; since
`T_N^p → K^p`, the same holds for `T_N^p` when `N` is large, and then the powers of `T_N` tend to
`0`. In the first example `K² = -K/2`, and the determinant of `T_1` is `1 + α/5 + 3α²/20 > 1`,
so the powers of `T_1` do not tend to `0`.

## References

* S. Zhang, H. Yao and S. Whiteson, *Breaking the Deadly Triad with a Target Network*, ICML 2021
  (not read; unverified)
* M. Fellows, M. J. A. Smith and S. Whiteson, *Why Target Networks Stabilise Temporal Difference
  Methods*, ICML 2023, Theorem 4 (not read; unverified)
-/

@[expose] public section

open Matrix Filter
open scoped Topology

namespace Cslib.Algorithms.Lean.MarkovDecision.TargetNetwork

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Gradient step of linear temporal differences towards a frozen target.** Let $d$ be a finite
set of indices, $A$ and $M$ real $d \times d$ matrices, $b \in \mathbb R^d$ and $\alpha$ a real step
size. For a target $\bar w \in \mathbb R^d$ and weights $v \in \mathbb R^d$, the step gives $v -
\alpha (A v - b - M \bar w)$.

Source: introduced here as notation. -/
def tdStep (α : ℝ) (A M : Matrix d d ℝ) (b wt v : d → ℝ) : d → ℝ :=
  v - α • (A *ᵥ v - b - M *ᵥ wt)

/-- **Refresh of a target after $N$ gradient steps.** Let $d$ be a finite set of indices, $A$ and
$M$ real $d \times d$ matrices, $b \in \mathbb R^d$ and $\alpha$ a real step size. For a natural
number $N$ and a target $\bar w$, the next target is the result of $N$ steps $v \mapsto v - \alpha
(A v - b - M \bar w)$ from $v = \bar w$, with $\bar w$ frozen; for $N = 0$ it is $\bar w$.

Source: introduced here as notation. -/
def targetUpdate (α : ℝ) (A M : Matrix d d ℝ) (b : d → ℝ) (N : ℕ) (wt : d → ℝ) : d → ℝ :=
  (tdStep α A M b wt)^[N] wt

/-- **Targets after $k$ refreshes.** Let $d$ be a finite set of indices, $A$ and $M$ real $d \times
d$ matrices, $b \in \mathbb R^d$ and $\alpha$ a real step size. For natural numbers $N$ and $k$ and
a start $w_0$, the target obtained from $w_0$ by $k$ refreshes, each of which makes $N$ steps $v
\mapsto v - \alpha (A v - b - M \bar w)$ from $v = \bar w$ with the current target $\bar w$ frozen
and takes the result as the next target.

Source: introduced here as notation. -/
def targetIterate (α : ℝ) (A M : Matrix d d ℝ) (b : d → ℝ) (N : ℕ) (w₀ : d → ℝ) (k : ℕ) :
    d → ℝ :=
  (targetUpdate α A M b N)^[k] w₀

/-! ### One refresh of the target -/

-- The matrix of one refresh: `T_N = K + (I - α A)^N (I - K)` with `K = A⁻¹ M`.
private noncomputable def refreshMatrix (α : ℝ) (A M : Matrix d d ℝ) (N : ℕ) : Matrix d d ℝ :=
  A⁻¹ * M + (1 - α • A) ^ N * (1 - A⁻¹ * M)

-- Inside a refresh, the distance to `v° = A⁻¹ (b + M wt)` is multiplied by `I - α A` at each step.
private theorem iterate_tdStep_sub {α : ℝ} {A M : Matrix d d ℝ} (hA : IsUnit A) (b wt : d → ℝ) :
    ∀ (N : ℕ) (v : d → ℝ), (tdStep α A M b wt)^[N] v - A⁻¹ *ᵥ (b + M *ᵥ wt) =
      (1 - α • A) ^ N *ᵥ (v - A⁻¹ *ᵥ (b + M *ᵥ wt)) := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det _).1 hA
  set c := A⁻¹ *ᵥ (b + M *ᵥ wt)
  have hAc : A *ᵥ c = b + M *ᵥ wt := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  intro N
  induction N with
  | zero => intro v; simp
  | succ N ih =>
    intro v
    rw [Function.iterate_succ_apply', pow_succ', ← mulVec_mulVec, ← ih v]
    set u := (tdStep α A M b wt)^[N] v
    simp only [tdStep, sub_mulVec, one_mulVec, mulVec_sub, smul_mulVec]
    rw [hAc, smul_sub, smul_sub, smul_add]
    abel

-- One refresh: `targetUpdate wt - w = T_N (wt - w)`.
private theorem targetUpdate_sub {α : ℝ} {A M : Matrix d d ℝ} (hA : IsUnit A) {b w : d → ℝ}
    (hw : (A - M) *ᵥ w = b) (N : ℕ) (wt : d → ℝ) :
    targetUpdate α A M b N wt - w = refreshMatrix α A M N *ᵥ (wt - w) := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det _).1 hA
  set K := A⁻¹ * M
  set c := A⁻¹ *ᵥ (b + M *ᵥ wt)
  -- `v° - w = K (wt - w)`.
  have hc : c - w = K *ᵥ (wt - w) := by
    have hb : b = A *ᵥ w - M *ᵥ w := by rw [← hw, sub_mulVec]
    have e1 : b + M *ᵥ wt = A *ᵥ w + M *ᵥ (wt - w) := by rw [hb, mulVec_sub]; abel
    have e2 : c = w + K *ᵥ (wt - w) := by
      simp only [c, K]
      rw [e1, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_mulVec]
    rw [e2]
    abel
  have h1 : (tdStep α A M b wt)^[N] wt - c = (1 - α • A) ^ N *ᵥ (wt - c) :=
    iterate_tdStep_sub hA b wt N wt
  have hwtc : wt - c = (1 - K) *ᵥ (wt - w) := by
    rw [sub_mulVec, one_mulVec, ← hc]
    abel
  have e : targetUpdate α A M b N wt - w = ((tdStep α A M b wt)^[N] wt - c) + (c - w) := by
    rw [targetUpdate]
    abel
  rw [e, h1, hwtc, hc, refreshMatrix, add_mulVec, mulVec_mulVec]
  abel

-- `k` refreshes: `targetIterate k - w = T_N^k (w₀ - w)`.
private theorem targetIterate_sub_eq {α : ℝ} {A M : Matrix d d ℝ} (hA : IsUnit A) {b w : d → ℝ}
    (hw : (A - M) *ᵥ w = b) (N : ℕ) (w₀ : d → ℝ) :
    ∀ k, targetIterate α A M b N w₀ k - w = refreshMatrix α A M N ^ k *ᵥ (w₀ - w) := by
  intro k
  induction k with
  | zero => simp [targetIterate]
  | succ k ih =>
    have : targetIterate α A M b N w₀ (k + 1) =
        targetUpdate α A M b N (targetIterate α A M b N w₀ k) := by
      simp only [targetIterate, Function.iterate_succ_apply']
    rw [this, targetUpdate_sub hA hw, ih, mulVec_mulVec, ← pow_succ']

-- Iterates converge to `w` from every start when the powers of the refresh matrix tend to `0`.
private theorem tendsto_targetIterate {α : ℝ} {A M : Matrix d d ℝ} (hA : IsUnit A) {b w : d → ℝ}
    (hw : (A - M) *ᵥ w = b) {N : ℕ}
    (hT : Tendsto (fun k ↦ refreshMatrix α A M N ^ k) atTop (𝓝 0)) (w₀ : d → ℝ) :
    Tendsto (targetIterate α A M b N w₀) atTop (𝓝 w) := by
  have hc : Continuous fun X : Matrix d d ℝ ↦ X *ᵥ (w₀ - w) :=
    Continuous.matrix_mulVec continuous_id continuous_const
  have h : Tendsto (fun k ↦ refreshMatrix α A M N ^ k *ᵥ (w₀ - w)) atTop (𝓝 (0 *ᵥ (w₀ - w))) :=
    (hc.tendsto 0).comp hT
  rw [zero_mulVec] at h
  have h2 := h.const_add w
  rw [add_zero] at h2
  refine h2.congr fun k ↦ ?_
  rw [← targetIterate_sub_eq hA hw N w₀ k]
  abel

-- In a normed ring, if some power `a^p` with `p ≥ 1` has norm below `1`, the powers tend to `0`.
private theorem tendsto_pow_of_norm_pow_lt_one {R : Type*} [NormedRing R] {a : R} {p : ℕ}
    (hp : 0 < p) (ha : ‖a ^ p‖ < 1) : Tendsto (fun k ↦ a ^ k) atTop (𝓝 0) := by
  set C := ∑ r ∈ Finset.range p, ‖a ^ r‖
  have hbound : ∀ k, ‖a ^ k‖ ≤ C * ‖(a ^ p) ^ (k / p)‖ := by
    intro k
    have hk : a ^ k = a ^ (k % p) * (a ^ p) ^ (k / p) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div k p]
    rw [hk]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Finset.single_le_sum (f := fun r ↦ ‖a ^ r‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.2 (Nat.mod_lt k hp))
  have h1 : Tendsto (fun j ↦ (a ^ p) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha
  have h2 : Tendsto (fun k ↦ ‖(a ^ p) ^ (k / p)‖) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.1 h1).comp (Nat.tendsto_div_const_atTop hp.ne')
  have h3 : Tendsto (fun k ↦ C * ‖(a ^ p) ^ (k / p)‖) atTop (𝓝 0) := by
    simpa using h2.const_mul C
  exact squeeze_zero_norm hbound h3

open scoped Matrix.Norms.Operator in
-- If `K^k → 0` and `T_N → K`, then `T_N^k → 0` for every `N` large enough.
private theorem eventually_tendsto_pow {T : ℕ → Matrix d d ℝ} {K : Matrix d d ℝ}
    (hK : Tendsto (fun k ↦ K ^ k) atTop (𝓝 0)) (hT : Tendsto T atTop (𝓝 K)) :
    ∃ N₀, ∀ N ≥ N₀, Tendsto (fun k ↦ T N ^ k) atTop (𝓝 0) := by
  -- Some power `K^p` with `p ≥ 1` has norm below `1`.
  have hnorm : Tendsto (fun k ↦ ‖K ^ k‖) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.1 hK
  obtain ⟨p, hp⟩ := ((hnorm.eventually_lt_const zero_lt_one).and (eventually_gt_atTop 0)).exists
  -- `T_N^p → K^p`, so `‖T_N^p‖ < 1` for `N` large.
  have hTp : Tendsto (fun N ↦ T N ^ p) atTop (𝓝 (K ^ p)) := hT.pow p
  have hev : ∀ᶠ N in atTop, ‖T N ^ p‖ < 1 :=
    (continuous_norm.tendsto _ |>.comp hTp).eventually_lt_const hp.1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  exact ⟨N₀, fun N hN ↦ tendsto_pow_of_norm_pow_lt_one hp.2 (hN₀ N hN)⟩

/-- **For an invertible matrix $A$, $K = A^{-1} M$ and a target refreshed every $N$ steps, the error
is multiplied by $K + (I - \alpha A)^N (I - K)$ at each refresh, and when $(I - \alpha A)^N \to 0$
and $K^k \to 0$ the targets converge for every $N$ large enough.** Let $A$ be an invertible real $d
\times d$ matrix, $M$ a real $d \times d$ matrix, $b \in \mathbb{R}^d$, $\alpha$ a real step size,
$K = A^{-1} M$, and let $w^*$ solve $(A - M) w^* = b$. A gradient step towards a target $\bar w$ is
$v \mapsto v - \alpha (A v - b - M \bar w)$; a refresh makes $N$ such steps from $v = \bar w$ with
$\bar w$ frozen and takes the result as the next target; $w_0, w_1, \dots$ are the targets after $0,
1, \dots$ refreshes from a start $w_0$. In reinforcement learning with linear features, $A$, $M$ and
$b$ are the matrices of expected updates; $N = 1$ is the temporal-difference step, and when $(I -
\alpha A)^N \to 0$ a refresh tends to fitted value iteration $\bar w \mapsto A^{-1}(b + M \bar w)$
as $N \to \infty$. Let $T_N = K + (I - \alpha A)^N (I - K)$.

1. One refresh from $\bar w$ gives a target $w'$ with $w' - w^* = T_N (\bar w - w^*)$.
2. $T_1 = I - \alpha (A - M)$.
3. If $(I - \alpha A)^N \to 0$ as $N \to \infty$, then $T_N \to K$.
4. If $(I - \alpha A)^N \to 0$ and $K^k \to 0$ as $k \to \infty$, then there is $N_0$ such that
   for every $N \ge N_0$ and every start the targets converge to $w^*$.

The condition $K^k \to 0$ says that the errors of fitted value iteration, which are multiplied by
$K$ at each iteration, tend to $0$ from every start.

Source: that a target network refreshed after $N$ steps moves temporal differences towards fitted
value iteration as $N$ grows is the subject of M. Fellows, M. J. A. Smith and S. Whiteson, *Why
Target Networks Stabilise Temporal Difference Methods*, ICML 2023 (not read; unverified); their
Theorem 4 makes a refresh a contraction for $N$ large enough under a norm bound with a symmetric
Hessian, which in the linear case reads $\|A^{-1} M\| < 1$ (not read; unverified), while item 4
assumes only $K^k \to 0$. Target networks against the divergence of off-policy temporal differences
with linear features are the subject of S. Zhang, H. Yao and S. Whiteson, *Breaking the Deadly Triad
with a Target Network*, ICML 2021 (not read; unverified). Derived here: items 1 to 4 and the
proofs. -/
theorem targetIterate_sub {α : ℝ} {A M : Matrix d d ℝ} (hA : IsUnit A) {b w : d → ℝ}
    (hw : (A - M) *ᵥ w = b) :
    (∀ N wt, targetUpdate α A M b N wt - w =
      (A⁻¹ * M + (1 - α • A) ^ N * (1 - A⁻¹ * M)) *ᵥ (wt - w)) ∧
    A⁻¹ * M + (1 - α • A) ^ 1 * (1 - A⁻¹ * M) = 1 - α • (A - M) ∧
    (Tendsto (fun N ↦ (1 - α • A) ^ N) atTop (𝓝 0) →
      Tendsto (fun N ↦ A⁻¹ * M + (1 - α • A) ^ N * (1 - A⁻¹ * M)) atTop (𝓝 (A⁻¹ * M))) ∧
    (Tendsto (fun N ↦ (1 - α • A) ^ N) atTop (𝓝 0) →
      Tendsto (fun k ↦ (A⁻¹ * M) ^ k) atTop (𝓝 0) →
      ∃ N₀, ∀ N ≥ N₀, ∀ w₀, Tendsto (targetIterate α A M b N w₀) atTop (𝓝 w)) := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det _).1 hA
  have hlim : Tendsto (fun N ↦ (1 - α • A) ^ N) atTop (𝓝 0) →
      Tendsto (fun N ↦ A⁻¹ * M + (1 - α • A) ^ N * (1 - A⁻¹ * M)) atTop (𝓝 (A⁻¹ * M)) := by
    intro h
    have := (tendsto_const_nhds (x := A⁻¹ * M)).add (h.mul_const (1 - A⁻¹ * M))
    simpa using this
  refine ⟨fun N wt ↦ targetUpdate_sub hA hw N wt, ?_, hlim, fun h hK ↦ ?_⟩
  · have e : α • A * (A⁻¹ * M) = α • M := by
      rw [smul_mul_assoc, ← mul_assoc, mul_nonsing_inv _ hdet, one_mul]
    rw [pow_one, sub_mul, one_mul, mul_sub, mul_one, e, smul_sub]
    abel
  · obtain ⟨N₀, hN₀⟩ := eventually_tendsto_pow hK (hlim h)
    exact ⟨N₀, fun N hN w₀ ↦ tendsto_targetIterate hA hw (hN₀ N hN) w₀⟩

/-! ### Two examples -/

-- Powers of a diagonal matrix of `Fin 2` with entries in `(-1, 1)` tend to `0`.
private theorem tendsto_pow_diagonal_two {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    Tendsto (fun N ↦ (diagonal ![x, y]) ^ N) atTop (𝓝 0) := by
  simp only [diagonal_pow]
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx,
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one hy]

-- The matrices of the first example: `A = diag(1, 1/10)` and `K = [[3/2, -3], [1, -2]]`.
private theorem example1_facts {α : ℝ} :
    IsUnit (!![1, 0; 0, 1 / 10] : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (!![1, 0; 0, 1 / 10] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
      (!![1, 0; 0, 1 / 10] * !![3 / 2, -3; 1, -2]) = !![3 / 2, -3; 1, -2] ∧
    1 - α • (!![1, 0; 0, 1 / 10] : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![1 - α, 1 - α / 10] ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ) - α • (!![1, 0; 0, 1 / 10] -
      !![1, 0; 0, 1 / 10] * !![3 / 2, -3; 1, -2]) = !![1 + α / 2, -3 * α; α / 10, 1 - 3 * α / 10] ∧
    ∀ k : ℕ, (!![3 / 2, -3; 1, -2] : Matrix (Fin 2) (Fin 2) ℝ) ^ (k + 1) =
      (-1 / 2 : ℝ) ^ k • !![3 / 2, -3; 1, -2] := by
  have hA : IsUnit (!![1, 0; 0, 1 / 10] : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [isUnit_iff_isUnit_det, det_fin_two_of]
    norm_num
  refine ⟨hA, ?_, ?_, ?_, fun k ↦ ?_⟩
  · rw [← mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hA), one_mul]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, smul_mul_assoc, pow_succ, mul_smul]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

-- With `A = I` and `M = m I`, the refresh matrix is the scalar `m + (1 - α)^N (1 - m)`.
private theorem refreshMatrix_scalar {n : ℕ} (α m : ℝ) (N : ℕ) :
    refreshMatrix α (1 : Matrix (Fin n) (Fin n) ℝ) (m • 1) N =
      (m + (1 - α) ^ N * (1 - m)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have e : (1 : Matrix (Fin n) (Fin n) ℝ) - α • 1 = (1 - α) • 1 := by rw [sub_smul, one_smul]
  rw [refreshMatrix, inv_one, one_mul, e, smul_pow, one_pow,
    show (1 : Matrix (Fin n) (Fin n) ℝ) - m • 1 = (1 - m) • 1 by rw [sub_smul, one_smul],
    smul_mul_smul_comm, one_mul, ← add_smul]

/-- **Rare refreshes of the target can turn divergence into convergence, and convergence into
divergence.** Let $A$ be an invertible and $K$ any real square matrix, $M = A K$, and let $\alpha$
be a step size. A gradient step towards a target $\bar w$ is $v \mapsto v - \alpha (A v - M \bar
w)$; a refresh makes $N$ such steps from $v = \bar w$ with $\bar w$ frozen and takes the result as
the next target. With $N = 1$ this is the temporal-difference update with matrices $A$ and $M$ and
no reward; as $N \to \infty$, when $(I - \alpha A)^N \to 0$, a refresh tends to fitted value
iteration $\bar w \mapsto K \bar w$. The solution is $0$.

1. Let $A = \mathrm{diag}(1, 1/10)$ and $K = \begin{pmatrix} 3/2 & -3 \\ 1 & -2 \end{pmatrix}$. With
   one step per refresh, for every step size $\alpha > 0$ there is a start from which the targets do
   not converge to $0$. For $0 < \alpha < 2$ there is $N_0$ such that with $N \ge N_0$ steps per
   refresh the targets converge to $0$ from every start.
2. Let $A = I$ and $K = -3 \gamma I$ in any dimension, with $1/3 < \gamma < 1$. With one step per
   refresh and $0 < \alpha < 2/(1 + 3\gamma)$ the targets converge to $0$ from every start. For
   $0 < \alpha < 2$ there is $N_0$ such that with $N \ge N_0$ steps per refresh the norm of the
   targets tends to infinity from every start other than $0$.

Source: the stabilising effect of target networks on temporal differences is the subject of M.
Fellows, M. J. A. Smith and S. Whiteson, *Why Target Networks Stabilise Temporal Difference
Methods*, ICML 2023 (not read; unverified), whose Theorem 4 needs a norm bound (not read;
unverified), and of S. Zhang, H. Yao and S. Whiteson, *Breaking the Deadly Triad with a Target
Network*, ICML 2021 (not read; unverified). Derived here: the two examples and the proofs. -/
theorem targetNetwork_helps_or_hurts :
    (∀ α : ℝ, 0 < α → ∃ w₀, ¬ Tendsto (targetIterate α !![1, 0; 0, 1 / 10]
        (!![1, 0; 0, 1 / 10] * !![3 / 2, -3; 1, -2]) 0 1 w₀) atTop (𝓝 0)) ∧
    (∀ α : ℝ, 0 < α → α < 2 → ∃ N₀, ∀ N ≥ N₀, ∀ w₀, Tendsto (targetIterate α
        !![1, 0; 0, 1 / 10] (!![1, 0; 0, 1 / 10] * !![3 / 2, -3; 1, -2]) 0 N w₀) atTop (𝓝 0)) ∧
    ∀ (n : ℕ) (γ : ℝ), 1 / 3 < γ → γ < 1 →
      (∀ α : ℝ, 0 < α → α < 2 / (1 + 3 * γ) → ∀ w₀ : Fin n → ℝ,
        Tendsto (targetIterate α 1 ((-3 * γ) • 1) 0 1 w₀) atTop (𝓝 0)) ∧
      (∀ α : ℝ, 0 < α → α < 2 → ∃ N₀, ∀ N ≥ N₀, ∀ w₀ : Fin n → ℝ, w₀ ≠ 0 →
        Tendsto (fun k ↦ ‖targetIterate α 1 ((-3 * γ) • 1) 0 N w₀ k‖) atTop atTop) := by
  set A3 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1 / 10]
  set K3 : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 2, -3; 1, -2]
  have hw0 : ∀ {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ), (A - M) *ᵥ (0 : Fin n → ℝ) = 0 :=
    fun A M ↦ mulVec_zero _
  refine ⟨fun α hα ↦ ?_, fun α hα0 hα2 ↦ ?_, fun n γ hγ1 hγ2 ↦ ⟨fun α hα0 hα w₀ ↦ ?_, ?_⟩⟩
  · -- With one step per refresh, the determinant of the refresh matrix exceeds `1`.
    obtain ⟨hA, -, -, hT1, -⟩ := example1_facts (α := α)
    set T := refreshMatrix α A3 (A3 * K3) 1
    have hTeq : T = !![1 + α / 2, -3 * α; α / 10, 1 - 3 * α / 10] := by
      rw [← hT1]
      exact ((targetIterate_sub (α := α) hA (hw0 A3 (A3 * K3))).2.1)
    have hdet : 1 < T.det := by
      rw [hTeq, det_fin_two_of]
      nlinarith
    by_contra hcon
    push Not at hcon
    -- Every column of `T^k` tends to `0`, so `T^k → 0` and `det (T^k) → 0`.
    have hcol : ∀ w₀ : Fin 2 → ℝ, Tendsto (fun k ↦ T ^ k *ᵥ w₀) atTop (𝓝 0) := by
      intro w₀
      refine (hcon w₀).congr fun k ↦ ?_
      have := targetIterate_sub_eq (α := α) hA (hw0 A3 (A3 * K3)) 1 w₀ k
      rw [sub_zero, sub_zero] at this
      exact this
    have hTk : Tendsto (fun k ↦ T ^ k) atTop (𝓝 0) := by
      refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
      have h := (tendsto_pi_nhds.1 (hcol (Pi.single j 1))) i
      simpa [mulVec_single] using h
    have hdk : Tendsto (fun k ↦ (T ^ k).det) atTop (𝓝 (0 : Matrix (Fin 2) (Fin 2) ℝ).det) :=
      ((continuous_id.matrix_det).tendsto _).comp hTk
    rw [det_zero] at hdk
    obtain ⟨k, hk⟩ := (hdk.eventually_lt_const one_pos).exists
    rw [det_pow] at hk
    exact absurd hk (not_lt.2 (one_le_pow₀ hdet.le))
  · -- Rare refreshes: fitted value iteration converges.
    obtain ⟨hA, hK, hdiag, -, hpow⟩ := example1_facts (α := α)
    have h1 : Tendsto (fun N ↦ (1 - α • A3) ^ N) atTop (𝓝 0) := by
      rw [hdiag]
      exact tendsto_pow_diagonal_two (by rw [abs_lt]; constructor <;> linarith)
        (by rw [abs_lt]; constructor <;> linarith)
    have h2 : Tendsto (fun k ↦ (A3⁻¹ * (A3 * K3)) ^ k) atTop (𝓝 0) := by
      rw [hK]
      have : Tendsto (fun k : ℕ ↦ (-1 / 2 : ℝ) ^ k • K3) atTop (𝓝 ((0 : ℝ) • K3)) :=
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)).smul_const K3
      rw [zero_smul] at this
      refine (tendsto_add_atTop_iff_nat 1).1 ?_
      exact this.congr fun k ↦ (hpow k).symm
    exact (targetIterate_sub hA (hw0 A3 (A3 * K3))).2.2.2 h1 h2
  · -- One step per refresh: the scalar `1 - α (1 + 3 γ)` lies in `(-1, 1)`.
    have hT := refreshMatrix_scalar (n := n) α (-3 * γ) 1
    have hc : |(-3 * γ + (1 - α) ^ 1 * (1 - -3 * γ))| < 1 := by
      rw [abs_lt]
      constructor
      · rw [lt_div_iff₀ (by linarith)] at hα; nlinarith
      · nlinarith
    have hTk : ∀ k, targetIterate α 1 ((-3 * γ) • 1) 0 1 w₀ k =
        (-3 * γ + (1 - α) ^ 1 * (1 - -3 * γ)) ^ k • w₀ := by
      intro k
      have := targetIterate_sub_eq (α := α) isUnit_one (hw0 1 ((-3 * γ) • 1)) 1 w₀ k
      rw [hT, smul_pow, one_pow, sub_zero, sub_zero, smul_mulVec, one_mulVec] at this
      exact this
    rw [show targetIterate α 1 ((-3 * γ) • 1) 0 1 w₀ = fun k ↦
      (-3 * γ + (1 - α) ^ 1 * (1 - -3 * γ)) ^ k • w₀ from funext hTk]
    have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hc).smul_const w₀
    rwa [zero_smul] at this
  · -- Rare refreshes: the scalar tends to `-3 γ < -1`.
    intro α hα0 hα2
    have hlim : Tendsto (fun N ↦ -3 * γ + (1 - α) ^ N * (1 - -3 * γ)) atTop (𝓝 (-3 * γ)) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := 1 - α)
        (by rw [abs_lt]; constructor <;> linarith)).mul_const (1 - -3 * γ)
      simpa using h.const_add (-3 * γ)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hlim.eventually_lt_const (by linarith : -3 * γ < -1))
    refine ⟨N₀, fun N hN w₀ hw₀ ↦ ?_⟩
    set c := -3 * γ + (1 - α) ^ N * (1 - -3 * γ)
    have hc : 1 < |c| := by
      have := hN₀ N hN
      rw [lt_abs]; right; linarith
    have hTk : ∀ k, ‖targetIterate α 1 ((-3 * γ) • 1) 0 N w₀ k‖ = |c| ^ k * ‖w₀‖ := by
      intro k
      have := targetIterate_sub_eq (α := α) isUnit_one (hw0 1 ((-3 * γ) • 1)) N w₀ k
      rw [refreshMatrix_scalar, smul_pow, one_pow, sub_zero, sub_zero, smul_mulVec,
        one_mulVec] at this
      rw [this, norm_smul, norm_pow, Real.norm_eq_abs]
    simp_rw [hTk]
    exact (tendsto_pow_atTop_atTop_of_one_lt hc).atTop_mul_const (norm_pos_iff.2 hw₀)

end Cslib.Algorithms.Lean.MarkovDecision.TargetNetwork
