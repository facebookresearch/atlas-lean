/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import MathlibExt.Analysis.ODE.LinearDifferenceStability

/-!
# Gradient descent driven by a lagging estimate of the gradient

A parameter $\theta$ descends the quadratic $h\theta^2/2$ ($h > 0$) with step $\beta$, but the
gradient it uses comes from an estimate $q$ of $\theta$ that follows $\theta$ with a lag:
$$q_{k+1} = q_k + \alpha(\theta_k - q_k), \qquad \theta_{k+1} = \theta_k - b q_k,$$
with $b = \beta h$. This is a simple model of an actor that follows a critic: the critic
tracks the actor at the rate $\alpha$, and the actor moves with the speed $b$. Call a pair of
real sequences $(\theta_k, q_k)$ that satisfies both equations for every $k$ a *run*. Let
$\rho = 1 - \alpha/2 + \sqrt{\alpha^2 - 4\alpha b}/2$ if $b \le \alpha/4$ and
$\rho = \sqrt{1 - \alpha + \alpha b}$ otherwise.

For $0 < \alpha \le 2$:

1. for each run and each $r>\rho$ there is a $C$ bounding the maximum norm by $Cr^k$ for every $k$.
   Some run from a nonzero pair has maximum norm at least $c\rho^k$ for every $k$ for some $c>0$,
   and $\rho\ge1-\alpha/2$ with equality exactly for $b=\alpha/4$;
2. every run converges to $(0, 0)$ if and only if $0 < b < 1$;
3. if $b \le \alpha/4$, some run that does not start at the origin keeps $\theta_k \ge 0$ and
   $q_k \ge 0$ for every $k$; if $b > \alpha/4$ (for this statement $\alpha > 0$ suffices),
   every run that does not start at the origin has $\theta_k < 0$ for infinitely many $k$ and
   $\theta_k > 0$ for infinitely many $k$.

For $0<\alpha\le 2$, $\rho$ is minimized at $b=\alpha/4$. For $b>\alpha/4$ and a nonzero initial
pair, the actor takes both signs infinitely often.

## References

* V. R. Konda and J. N. Tsitsiklis, *On Actor-Critic Algorithms*, SIAM Journal on Control and
  Optimization 42(4), 2003, 1143–1166 (not read; unverified), on actor–critic algorithms with two
  time scales.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.Operator

namespace MathlibExt.Dynamics.LaggedGradientDescent

/-- **Run of gradient descent driven by a lagging estimate.** For real numbers $\alpha$ and $b$, a
pair of real sequences $(\theta_k, q_k)_{k \ge 0}$ is a run when $\theta_{k+1} = \theta_k - b q_k$
and $q_{k+1} = q_k + \alpha(\theta_k - q_k)$ for every $k$.

Source: introduced here. -/
def IsLaggedRun (α b : ℝ) (θ q : ℕ → ℝ) : Prop :=
  ∀ k, θ (k + 1) = θ k - b * q k ∧ q (k + 1) = q k + α * (θ k - q k)

/-- **Formula for the rate of lagged gradient descent in the range $0<\alpha\le2$, extended to real
parameters.** For real numbers $\alpha$ and $b$, $\rho = 1 - \alpha/2 + \sqrt{\alpha^2 - 4\alpha
b}/2$ if $b \le \alpha/4$ and $\rho = \sqrt{1 - \alpha + \alpha b}$ otherwise, where $\sqrt t = 0$
for $t < 0$.

Source: introduced here. -/
noncomputable def laggedRate (α b : ℝ) : ℝ :=
  if b ≤ α / 4 then 1 - α / 2 + √(α ^ 2 - 4 * α * b) / 2 else √(1 - α + α * b)

-- The actor of a run satisfies the second-order recursion with trace `2 - α` and determinant
-- `1 - α + α b`.
private theorem IsLaggedRun.actor_succ_succ {α b : ℝ} {θ q : ℕ → ℝ} (h : IsLaggedRun α b θ q)
    (k : ℕ) : θ (k + 2) = (2 - α) * θ (k + 1) - (1 - α + α * b) * θ k := by
  obtain ⟨h1, h2⟩ := h k
  obtain ⟨h3, -⟩ := h (k + 1)
  rw [h3, h2, h1]
  ring

-- The run from a given start.
private noncomputable def runFrom (α b : ℝ) (x : ℝ × ℝ) (k : ℕ) : ℝ × ℝ :=
  (fun p : ℝ × ℝ ↦ (p.1 - b * p.2, p.2 + α * (p.1 - p.2)))^[k] x

-- The run from a given start is a run.
private theorem isLaggedRun_runFrom (α b : ℝ) (x : ℝ × ℝ) :
    IsLaggedRun α b (fun k ↦ (runFrom α b x k).1) (fun k ↦ (runFrom α b x k).2) := by
  intro k
  refine ⟨?_, ?_⟩ <;> simp only [runFrom, Function.iterate_succ_apply']

-- The matrix of the recursion.
private def lagMatrix (α b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, -b; α, 1 - α]

-- A run is the orbit of its start under the powers of the matrix of the recursion.
private theorem IsLaggedRun.eq_pow_mulVec {α b : ℝ} {θ q : ℕ → ℝ} (h : IsLaggedRun α b θ q)
    (k : ℕ) : ![θ k, q k] = (lagMatrix α b ^ k).mulVec ![θ 0, q 0] :=
  MathlibExt.Analysis.ODE.LinearDifferenceStability.trajectory_eq_pow_mulVec (lagMatrix α b)
    (x := fun k ↦ ![θ k, q k]) (fun k ↦ by
      ext i
      fin_cases i <;>
        simp [(h k).1, (h k).2, lagMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        ring) k

-- Every complex root of `z ^ 2 - (2 - α) z + (1 - α + α b)` has modulus at most the rate, for
-- `0 < α ≤ 2`.
private theorem norm_le_laggedRate {α b : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) {z : ℂ}
    (hz : z ^ 2 - (2 - α) * z + (1 - α + α * b) = 0) : ‖z‖ ≤ laggedRate α b := by
  have hsq : (z - (1 - α / 2 : ℝ)) ^ 2 = ((α ^ 2 - 4 * α * b) / 4 : ℝ) := by
    push_cast
    linear_combination hz
  unfold laggedRate
  split_ifs with hb
  · have hd : 0 ≤ α ^ 2 - 4 * α * b := by nlinarith
    set w : ℝ := √(α ^ 2 - 4 * α * b) / 2 with hw
    have hw0 : 0 ≤ w := by positivity
    have hw2 : ((α ^ 2 - 4 * α * b) / 4 : ℝ) = w ^ 2 := by
      rw [hw, div_pow, Real.sq_sqrt hd]
      ring
    rw [hw2, Complex.ofReal_pow, sq_eq_sq_iff_eq_or_eq_neg] at hsq
    rcases hsq with h | h
    · rw [sub_eq_iff_eq_add.mp h, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [sub_eq_iff_eq_add.mp h, ← Complex.ofReal_neg, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith
  · push Not at hb
    have hd : 0 ≤ -(α ^ 2 - 4 * α * b) := by nlinarith
    set w : ℝ := √(-(α ^ 2 - 4 * α * b)) / 2 with hw
    have hw2 : (((α ^ 2 - 4 * α * b) / 4 : ℝ) : ℂ) = (w * Complex.I) ^ 2 := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hw, div_pow, Real.sq_sqrt hd]
      push_cast
      ring
    rw [hw2, sq_eq_sq_iff_eq_or_eq_neg] at hsq
    have hnorm : ∀ y : ℝ, y ^ 2 = w ^ 2 →
        ‖(((1 - α / 2 : ℝ) : ℂ) + y * Complex.I)‖ ≤ √(1 - α + α * b) := by
      intro y hy
      rw [Complex.norm_add_mul_I, hy, hw, div_pow, Real.sq_sqrt hd]
      exact le_of_eq (congrArg Real.sqrt (by ring))
    rcases hsq with h | h
    · rw [sub_eq_iff_eq_add.mp h, add_comm]
      exact hnorm w rfl
    · rw [sub_eq_iff_eq_add.mp h, add_comm, ← neg_mul, ← Complex.ofReal_neg]
      exact hnorm (-w) (by ring)

-- The spectral radius of the complexified matrix is at most the rate, for `0 < α ≤ 2`.
private theorem spectralRadius_le_laggedRate {α b : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) :
    spectralRadius ℂ ((lagMatrix α b).map Complex.ofReal) ≤ ENNReal.ofReal (laggedRate α b) := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz ↦ ?_
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two] at hz
  have hroot : z ^ 2 - (2 - α) * z + (1 - α + α * b) = 0 := by
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Matrix.trace_fin_two,
      Matrix.det_fin_two, lagMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at hz
    push_cast at hz
    linear_combination hz
  rw [← eNorm_eq_nnNorm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_le_laggedRate hα hα2 hroot)

-- The eigenvalue `λ = 1 - α/2 + √(α² - 4αb)/2` when `b ≤ α/4`, and its run
-- `θ_k = λ^k (λ - 1 + α)`, `q_k = λ^k α`.
private theorem isLaggedRun_eigen {α b : ℝ} (hα : 0 < α) (hb : b ≤ α / 4) :
    IsLaggedRun α b
      (fun k ↦ (1 - α / 2 + √(α ^ 2 - 4 * α * b) / 2) ^ k *
        (1 - α / 2 + √(α ^ 2 - 4 * α * b) / 2 - 1 + α))
      (fun k ↦ (1 - α / 2 + √(α ^ 2 - 4 * α * b) / 2) ^ k * α) := by
  have hd : 0 ≤ α ^ 2 - 4 * α * b := by nlinarith
  have hs := Real.sq_sqrt hd
  set L := 1 - α / 2 + √(α ^ 2 - 4 * α * b) / 2 with hL
  have hL2 : L ^ 2 - (2 - α) * L + (1 - α + α * b) = 0 := by
    rw [hL]
    linear_combination hs / 4
  intro k
  dsimp only
  constructor
  · rw [pow_succ _ k]
    linear_combination L ^ k * hL2
  · rw [pow_succ _ k]
    ring

-- A solution of `x (k + 2) = s x (k + 1) - p x k` with `s ^ 2 < 4 p` that does not vanish at both
-- `0` and `1` is negative for infinitely many `k`.
private theorem frequently_neg_of_sq_lt {s p : ℝ} (hsp : s ^ 2 < 4 * p) {x : ℕ → ℝ}
    (hx : ∀ k, x (k + 2) = s * x (k + 1) - p * x k) (h0 : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    ∃ᶠ k in atTop, x k < 0 := by
  have hp : 0 < p := by nlinarith [sq_nonneg s]
  set m := p - s ^ 2 / 4 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  -- The quadratic form of two consecutive terms is positive at the start.
  have hQ0 : 0 < x 1 ^ 2 - s * x 0 * x 1 + p * x 0 ^ 2 := by
    by_cases h1 : x 1 = 0
    · have h00 : x 0 ≠ 0 := h0.resolve_right (not_not.mpr h1)
      rw [h1]
      have := lt_of_le_of_ne (sq_nonneg (x 0)) (Ne.symm (pow_ne_zero 2 h00))
      nlinarith
    · have hx1 := lt_of_le_of_ne (sq_nonneg (x 1)) (Ne.symm (pow_ne_zero 2 h1))
      have h4 : 0 < 4 * p * (x 1 ^ 2 - s * x 0 * x 1 + p * x 0 ^ 2) := by
        have e : 4 * p * (x 1 ^ 2 - s * x 0 * x 1 + p * x 0 ^ 2) =
            (2 * p * x 0 - s * x 1) ^ 2 + (4 * p - s ^ 2) * x 1 ^ 2 := by ring
        rw [e]
        have := mul_pos (by linarith : 0 < 4 * p - s ^ 2) hx1
        nlinarith [sq_nonneg (2 * p * x 0 - s * x 1)]
      exact pos_of_mul_pos_right h4 (by linarith)
  -- The form is multiplied by `p` at each step, so it stays positive.
  have hQ : ∀ k, 0 < x (k + 1) ^ 2 - s * x k * x (k + 1) + p * x k ^ 2 := by
    have e : ∀ k, x (k + 1) ^ 2 - s * x k * x (k + 1) + p * x k ^ 2 =
        p ^ k * (x 1 ^ 2 - s * x 0 * x 1 + p * x 0 ^ 2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show k + 1 + 1 = k + 2 from rfl, hx k]
        linear_combination p * ih
    intro k
    rw [e k]
    positivity
  by_contra hcon
  rw [not_frequently] at hcon
  obtain ⟨K, hK⟩ := eventually_atTop.mp hcon
  have hnn : ∀ k ≥ K, 0 ≤ x k := fun k hk ↦ not_lt.mp (hK k hk)
  -- Beyond `K + 1` every term is positive.
  have hpos : ∀ k ≥ K + 1, 0 < x k := by
    intro k hk
    rcases (hnn k (by omega)).lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hj : 0 ≤ x j := hnn j (by omega)
      have hj2 : 0 ≤ x (j + 2) := hnn (j + 2) (by omega)
      have hz : x (j + 2) = 0 := by
        rw [hx j, ← h] at hj2 ⊢
        nlinarith
      have := hQ (j + 1)
      rw [show j + 1 + 1 = j + 2 from rfl, hz, ← h] at this
      simp at this
  -- The ratios of consecutive terms decrease by at least `m` divided by the ratio.
  set R := x (K + 2) / x (K + 1) with hR
  have hstep : ∀ k ≥ K + 1, x (k + 2) / x (k + 1) ≤
      x (k + 1) / x k - m / (x (k + 1) / x k) := by
    intro k hk
    have hxk := hpos k hk
    have hxk1 := hpos (k + 1) (by omega)
    have e : x (k + 1) / x k - m / (x (k + 1) / x k) - x (k + 2) / x (k + 1) =
        (x (k + 1) - s * x k / 2) ^ 2 / (x k * x (k + 1)) := by
      rw [hx k, hm]
      field_simp
      ring
    have := div_nonneg (sq_nonneg (x (k + 1) - s * x k / 2)) (mul_pos hxk hxk1).le
    linarith
  have hR0 : 0 < R := div_pos (hpos (K + 2) (by omega)) (hpos (K + 1) le_rfl)
  have hbound : ∀ j : ℕ, x (K + 1 + j + 1) / x (K + 1 + j) ≤ R - j * (m / R) := by
    intro j
    induction j with
    | zero => simp [hR]
    | succ j ih =>
      have hr : 0 < x (K + 1 + j + 1) / x (K + 1 + j) :=
        div_pos (hpos _ (by omega)) (hpos _ (by omega))
      have hle : x (K + 1 + j + 1) / x (K + 1 + j) ≤ R := by
        have : 0 ≤ (j : ℝ) * (m / R) := by positivity
        linarith
      have hmr : m / R ≤ m / (x (K + 1 + j + 1) / x (K + 1 + j)) :=
        div_le_div_of_nonneg_left hm0.le hr hle
      have h2 := hstep (K + 1 + j) (by omega)
      rw [show K + 1 + (j + 1) + 1 = K + 1 + j + 2 by omega,
        show K + 1 + (j + 1) = K + 1 + j + 1 by omega]
      push_cast
      linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (R / (m / R))
  have hjm : R < j * (m / R) := by
    rwa [div_lt_iff₀ (by positivity)] at hj
  have := hbound j
  have := div_pos (hpos (K + 1 + j + 1) (by omega)) (hpos (K + 1 + j) (by omega))
  linarith

/-- **For $0 < \alpha \le 2$, with $\rho = 1 - \alpha/2 + \sqrt{\alpha^2 - 4\alpha b}/2$ if
$b \le \alpha/4$ and $\rho = \sqrt{1 - \alpha + \alpha b}$ otherwise, every run of
$\theta_{k+1} = \theta_k - b q_k$, $q_{k+1} = q_k + \alpha(\theta_k - q_k)$ has
$\max(|\theta_k|, |q_k|) \le C r^k$ for every $r > \rho$ and some $C$, some run with
$(\theta_0, q_0) \ne (0, 0)$ has $\max(|\theta_k|, |q_k|) \ge c \rho^k$ for some $c > 0$, and
$\rho \ge 1 - \alpha/2$ with equality if and only if $b = \alpha/4$.** Let $0 < \alpha \le 2$
and $b$ be real numbers, and let $\rho = 1 - \alpha/2 + \sqrt{\alpha^2 - 4\alpha b}/2$ if
$b \le \alpha/4$ and $\rho = \sqrt{1 - \alpha + \alpha b}$ otherwise. Call a pair of real
sequences a run if $\theta_{k+1} = \theta_k - b q_k$ and $q_{k+1} = q_k + \alpha(\theta_k - q_k)$
for every $k$. Then:

1. for every run and every $r > \rho$ there is $C$ with $\max(|\theta_k|, |q_k|) \le C r^k$ for
   every $k$;
2. there are a run with $(\theta_0, q_0) \ne (0, 0)$ and $c > 0$ with
   $c \rho^k \le \max(|\theta_k|, |q_k|)$ for every $k$;
3. $1 - \alpha/2 \le \rho$, with equality if and only if $b = \alpha/4$.

Source: derived here. Actor–critic algorithms, in which the critic follows the actor on a faster
time scale, are the subject of V. R. Konda and J. N. Tsitsiklis, *On Actor-Critic Algorithms*, SIAM
Journal on Control and Optimization 42(4), 2003, 1143–1166 (not read; unverified). -/
theorem laggedRun_rate {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) (b : ℝ) :
    (∀ θ q : ℕ → ℝ, IsLaggedRun α b θ q → ∀ r, laggedRate α b < r →
      ∃ C, ∀ k, max |θ k| |q k| ≤ C * r ^ k) ∧
    (∃ θ q : ℕ → ℝ, IsLaggedRun α b θ q ∧ (θ 0, q 0) ≠ 0 ∧
      ∃ c > 0, ∀ k, c * laggedRate α b ^ k ≤ max |θ k| |q k|) ∧
    1 - α / 2 ≤ laggedRate α b ∧ (laggedRate α b = 1 - α / 2 ↔ b = α / 4) := by
  have hs0 : 0 ≤ 1 - α / 2 := by linarith
  have h3 : 1 - α / 2 ≤ laggedRate α b ∧ (laggedRate α b = 1 - α / 2 ↔ b = α / 4) := by
    unfold laggedRate
    split_ifs with hb
    · have hd : 0 ≤ α ^ 2 - 4 * α * b := by nlinarith
      refine ⟨by linarith [Real.sqrt_nonneg (α ^ 2 - 4 * α * b)], fun h ↦ ?_, fun h ↦ ?_⟩
      · have h0 : √(α ^ 2 - 4 * α * b) = 0 := by linarith
        rw [Real.sqrt_eq_zero hd] at h0
        have : α * (α - 4 * b) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> linarith
      · rw [h, show α ^ 2 - 4 * α * (α / 4) = 0 by ring, Real.sqrt_zero]
        ring
    · push Not at hb
      have hlt : 1 - α / 2 < √(1 - α + α * b) := (Real.lt_sqrt hs0).mpr (by nlinarith)
      exact ⟨hlt.le, fun h ↦ absurd h hlt.ne', fun h ↦ absurd h hb.ne'⟩
  refine ⟨fun θ q h r hr ↦ ?_, ?_, h3⟩
  · have hspec : spectralRadius ℂ ((lagMatrix α b).map Complex.ofReal) < ENNReal.ofReal r :=
      (spectralRadius_le_laggedRate hα hα2).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith [h3.1])).mpr hr)
    obtain ⟨C, -, hC⟩ :=
      MathlibExt.Analysis.ODE.LinearDifferenceStability.real_norm_pow_le_at_rate _ hspec
    refine ⟨C * ‖![θ 0, q 0]‖, fun k ↦ ?_⟩
    have hnorm : ‖![θ k, q k]‖ ≤ C * ‖![θ 0, q 0]‖ * r ^ k := by
      rw [h.eq_pow_mulVec k]
      calc _ ≤ ‖lagMatrix α b ^ k‖ * ‖![θ 0, q 0]‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ C * r ^ k * ‖![θ 0, q 0]‖ := mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)
        _ = _ := by ring
    refine le_trans (max_le ?_ ?_) hnorm
    · simpa using norm_le_pi_norm ![θ k, q k] 0
    · simpa using norm_le_pi_norm ![θ k, q k] 1
  · by_cases hb : b ≤ α / 4
    · have hρ : laggedRate α b = 1 - α / 2 + √(α ^ 2 - 4 * α * b) / 2 := by
        simp [laggedRate, hb]
      have hL0 : 0 ≤ 1 - α / 2 + √(α ^ 2 - 4 * α * b) / 2 := by positivity
      refine ⟨_, _, isLaggedRun_eigen hα hb, ?_, α, hα, fun k ↦ ?_⟩
      · simp [hα.ne']
      · rw [hρ]
        refine le_trans ?_ (le_max_right _ _)
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg hL0 k) hα.le), mul_comm]
    · push Not at hb
      have hρ : laggedRate α b = √(1 - α + α * b) := by
        simp [laggedRate, not_le.mpr hb]
      have hb0 : 0 < b := by linarith
      have hp0 : 0 < 1 - α + α * b := by nlinarith
      have hrun := isLaggedRun_runFrom α b (1, 0)
      set θ : ℕ → ℝ := fun k ↦ (runFrom α b (1, 0) k).1 with hθ
      set q : ℕ → ℝ := fun k ↦ (runFrom α b (1, 0) k).2 with hq
      have hθ0 : θ 0 = 1 := by simp [hθ, runFrom]
      have hq0 : q 0 = 0 := by simp [hq, runFrom]
      have hθ1 : θ 1 = 1 := by rw [(hrun 0).1, hθ0, hq0]; ring
      -- The quadratic form of two consecutive actor values is multiplied by `1 - α + α b`.
      have hQ : ∀ k, θ (k + 1) ^ 2 - (2 - α) * θ k * θ (k + 1) + (1 - α + α * b) * θ k ^ 2 =
          (1 - α + α * b) ^ k * (α * b) := by
        intro k
        induction k with
        | zero => rw [hθ0, hθ1]; ring
        | succ k ih =>
          rw [show k + 1 + 1 = k + 2 from rfl, hrun.actor_succ_succ k]
          linear_combination (1 - α + α * b) * ih
      set K := (1 + |b|) ^ 2 + |2 - α| * (1 + |b|) + (1 - α + α * b) with hK
      have hK0 : 0 < K := by positivity
      refine ⟨θ, q, hrun, by simp [hθ0, hq0], √(α * b / K), Real.sqrt_pos.mpr (by positivity),
        fun k ↦ ?_⟩
      set M := max |θ k| |q k| with hM
      have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
      have hA : |θ k| ≤ M := le_max_left _ _
      have hB : |θ (k + 1)| ≤ (1 + |b|) * M := by
        rw [(hrun k).1]
        calc |θ k - b * q k| ≤ |θ k| + |b| * |q k| := by
              rw [← abs_mul]; exact abs_sub _ _
          _ ≤ M + |b| * M := by gcongr; exact le_max_right _ _
          _ = _ := by ring
      have hQle : (1 - α + α * b) ^ k * (α * b) ≤ K * M ^ 2 := by
        rw [← hQ k]
        have e1 : -((2 - α) * θ k * θ (k + 1)) ≤ |2 - α| * |θ k| * |θ (k + 1)| := by
          rw [← abs_mul, ← abs_mul]; exact neg_le_abs _
        have e2 : |θ (k + 1)| ^ 2 + |2 - α| * |θ k| * |θ (k + 1)| +
            (1 - α + α * b) * |θ k| ^ 2 ≤
            ((1 + |b|) * M) ^ 2 + |2 - α| * M * ((1 + |b|) * M) + (1 - α + α * b) * M ^ 2 := by
          gcongr
        rw [sq_abs, sq_abs] at e2
        rw [hK]
        nlinarith
      rw [hρ]
      refine le_of_pow_le_pow_left₀ two_ne_zero hM0 ?_
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by positivity),
        Real.sq_sqrt hp0.le, div_mul_eq_mul_div, div_le_iff₀ hK0]
      nlinarith

/-- **For $0 < \alpha \le 2$, every run of $\theta_{k+1} = \theta_k - b q_k$,
$q_{k+1} = q_k + \alpha(\theta_k - q_k)$ converges to $(0, 0)$ if and only if $0 < b < 1$.**
Let $0 < \alpha \le 2$ and $b$ be real numbers. Every pair of real sequences with
$\theta_{k+1} = \theta_k - b q_k$ and $q_{k+1} = q_k + \alpha(\theta_k - q_k)$ for every $k$ has
$\theta_k \to 0$ and $q_k \to 0$ if and only if $0 < b < 1$.

Source: derived here. Actor–critic algorithms, in which the critic follows the actor on a faster
time scale, are the subject of V. R. Konda and J. N. Tsitsiklis, *On Actor-Critic Algorithms*, SIAM
Journal on Control and Optimization 42(4), 2003, 1143–1166 (not read; unverified). -/
theorem tendsto_laggedRun_iff {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) (b : ℝ) :
    (∀ θ q : ℕ → ℝ, IsLaggedRun α b θ q → Tendsto θ atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 0)) ↔
      0 < b ∧ b < 1 := by
  obtain ⟨h1, h2, h3, -⟩ := laggedRun_rate hα hα2 b
  have hiff : laggedRate α b < 1 ↔ 0 < b ∧ b < 1 := by
    unfold laggedRate
    split_ifs with hb
    · constructor
      · intro h
        have h' : √(α ^ 2 - 4 * α * b) < α := by linarith
        rw [Real.sqrt_lt' hα] at h'
        constructor <;> nlinarith
      · rintro ⟨hb0, -⟩
        have : √(α ^ 2 - 4 * α * b) < α := (Real.sqrt_lt' hα).mpr (by nlinarith)
        linarith
    · push Not at hb
      rw [Real.sqrt_lt' one_pos]
      constructor
      · intro h
        constructor <;> nlinarith
      · rintro ⟨-, h1⟩
        nlinarith
  rw [← hiff]
  constructor
  · intro hall
    by_contra hge
    push Not at hge
    obtain ⟨θ, q, hrun, -, c, hc, hcb⟩ := h2
    obtain ⟨hθ, hq⟩ := hall θ q hrun
    have hmax : Tendsto (fun k ↦ max |θ k| |q k|) atTop (𝓝 0) := by
      simpa using hθ.abs.max hq.abs
    obtain ⟨k, hk⟩ := (hmax.eventually (gt_mem_nhds hc)).exists
    have h1k := hcb k
    have : c ≤ c * laggedRate α b ^ k := le_mul_of_one_le_right hc.le (one_le_pow₀ hge)
    linarith
  · intro hlt θ q hrun
    have hr0 : 0 ≤ (laggedRate α b + 1) / 2 := by linarith
    obtain ⟨C, hC⟩ := h1 θ q hrun ((laggedRate α b + 1) / 2) (by linarith)
    have hlim : Tendsto (fun k ↦ C * ((laggedRate α b + 1) / 2) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 (by linarith)).const_mul C
    constructor
    · refine squeeze_zero_norm (fun k ↦ ?_) hlim
      rw [Real.norm_eq_abs]
      exact (le_max_left _ _).trans (hC k)
    · refine squeeze_zero_norm (fun k ↦ ?_) hlim
      rw [Real.norm_eq_abs]
      exact (le_max_right _ _).trans (hC k)

/-- **If $0 < \alpha \le 2$ and $b \le \alpha/4$, some run of $\theta_{k+1} = \theta_k - b q_k$,
$q_{k+1} = q_k + \alpha(\theta_k - q_k)$ that does not start at $(0, 0)$ stays in $\theta_k \ge 0$,
$q_k \ge 0$; if $0 < \alpha$ and $b > \alpha/4$, every run that does not start at $(0, 0)$ has
$\theta_k < 0$ for infinitely many $k$ and $\theta_k > 0$ for infinitely many $k$.** Let
$\alpha > 0$ and $b$ be real numbers, and call a pair of real sequences a run if
$\theta_{k+1} = \theta_k - b q_k$ and $q_{k+1} = q_k + \alpha(\theta_k - q_k)$ for every $k$. Then:

1. if $\alpha \le 2$ and $b \le \alpha/4$, there is a run with $(\theta_0, q_0) \ne (0, 0)$ and
   $\theta_k \ge 0$ and $q_k \ge 0$ for every $k$;
2. if $b > \alpha/4$, every run with $(\theta_0, q_0) \ne (0, 0)$ has $\theta_k < 0$ for
   infinitely many $k$ and $\theta_k > 0$ for infinitely many $k$.

Source: derived here. Actor–critic algorithms, in which the critic follows the actor on a faster
time scale, are the subject of V. R. Konda and J. N. Tsitsiklis, *On Actor-Critic Algorithms*, SIAM
Journal on Control and Optimization 42(4), 2003, 1143–1166 (not read; unverified). -/
theorem laggedRun_sign {α b : ℝ} (hα : 0 < α) :
    (α ≤ 2 → b ≤ α / 4 → ∃ θ q : ℕ → ℝ, IsLaggedRun α b θ q ∧ (θ 0, q 0) ≠ 0 ∧
      ∀ k, 0 ≤ θ k ∧ 0 ≤ q k) ∧
    (α / 4 < b → ∀ θ q : ℕ → ℝ, IsLaggedRun α b θ q → (θ 0, q 0) ≠ 0 →
      (∃ᶠ k in atTop, θ k < 0) ∧ ∃ᶠ k in atTop, 0 < θ k) := by
  refine ⟨fun hα2 hb ↦ ?_, fun hb θ q hrun h0 ↦ ?_⟩
  · have hL0 : 0 ≤ 1 - α / 2 + √(α ^ 2 - 4 * α * b) / 2 := by
      have : 0 ≤ 1 - α / 2 := by linarith
      positivity
    refine ⟨_, _, isLaggedRun_eigen hα hb, by simp [hα.ne'], fun k ↦ ⟨?_, ?_⟩⟩
    · have : 0 ≤ 1 - α / 2 + √(α ^ 2 - 4 * α * b) / 2 - 1 + α := by
        have := Real.sqrt_nonneg (α ^ 2 - 4 * α * b)
        linarith
      positivity
    · positivity
  · have hb0 : 0 < b := by linarith
    have hsp : (2 - α) ^ 2 < 4 * (1 - α + α * b) := by nlinarith
    have h01 : θ 0 ≠ 0 ∨ θ 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      have hq0 : q 0 = 0 := by
        have := (hrun 0).1
        rw [hc.1, hc.2] at this
        have : b * q 0 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hb0.ne'
      exact h0 (by rw [hc.1, hq0]; rfl)
    refine ⟨frequently_neg_of_sq_lt hsp hrun.actor_succ_succ h01, ?_⟩
    have hneg := frequently_neg_of_sq_lt hsp (x := fun k ↦ -θ k)
      (fun k ↦ by rw [hrun.actor_succ_succ k]; ring) (by simpa using h01)
    exact hneg.mono fun k hk ↦ by linarith

end MathlibExt.Dynamics.LaggedGradientDescent
