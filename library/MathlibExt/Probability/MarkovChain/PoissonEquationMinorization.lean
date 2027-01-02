/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteMarkovChainConvergence
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Poisson equation of a finite Markov chain under a minorization condition

Let `P` be a stochastic matrix on a finite set with stationary distribution `π`, and suppose that
`δ π(y) ≤ Pʳ(x, y)` for all states `x, y`, with `r ≥ 1` and `δ > 0` (the hypothesis of
`tvDist_pow_le_of_minorization`).

## Main statements

* `poisson_solution_of_minorization`: for `f` with `π f = 0` and values in `[a, b]`, the series
  `h = ∑ₙ Pⁿ f` converges, solves the Poisson equation `h - P h = f`, has `π h = 0`, and satisfies
  `|h(x)| ≤ r (b - a) / δ` in every state.
* `sum_range_pow_mulVec_of_minorization`: for `g` with values in `[a, b]`, the expected total
  reward of the first `n` steps from `x` is `∑_{t < n} (Pᵗ g)(x) = n π g + h(x) - (Pⁿ h)(x)`, where
  `h` solves the Poisson equation for `g - π g`; hence it differs from `n π g` by at most
  `2 r (b - a) / δ`.

## Implementation notes

The term `(Pⁿ f)(x)` equals `∑_y (Pⁿ(x, y) - π(y)) (f(y) - (a + b) / 2)`, so its absolute value is
at most `d_TV(Pⁿ(x, ·), π) (b - a) ≤ (1 - δ) ^ ⌊n / r⌋ (b - a)` by
`tvDist_pow_le_of_minorization`, and `∑ₙ (1 - δ) ^ ⌊n / r⌋ = r / δ`. Main's `exists_sub_mulVec_eq`
gives the existence of a solution of the Poisson equation under a different hypothesis (a unique
stationary distribution), with no formula and no bound.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix
open MathlibExt.Probability.MarkovMixing MathlibExt.Probability.FiniteMarkovChainConvergence

namespace MathlibExt.Probability.MarkovChain.PoissonEquationMinorization

variable {S : Type*} [Fintype S] [DecidableEq S]

-- The partial sums of `n ↦ (1 - δ) ^ ⌊n / r⌋` are at most `r / δ`.
private theorem sum_range_pow_div_le {r : ℕ} (hr : 0 < r) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (N : ℕ) : ∑ n ∈ range N, (1 - δ) ^ (n / r) ≤ r / δ := by
  have h0 : 0 ≤ 1 - δ := by linarith
  have hblock : ∀ M, ∑ n ∈ range (r * M), (1 - δ) ^ (n / r) =
      r * ∑ q ∈ range M, (1 - δ) ^ q := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
        congr 1
        have hj : ∀ j ∈ range r, (1 - δ) ^ ((r * M + j) / r) = (1 - δ) ^ M := fun j hj => by
          rw [Nat.add_comm, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt (mem_range.1 hj),
            zero_add]
        rw [sum_congr rfl hj, sum_const, card_range, nsmul_eq_mul]
  have hgeo : ∀ M, ∑ q ∈ range M, (1 - δ) ^ q ≤ 1 / δ := fun M => by
    have hne : (1 - δ) ≠ 1 := fun h => by linarith
    have e : ∑ q ∈ range M, (1 - δ) ^ q = (1 - (1 - δ) ^ M) / δ := by
      rw [geom_sum_eq hne M]
      have : (1 - δ) - 1 = -δ := by ring
      rw [this, div_neg, ← neg_div, neg_sub]
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 M]) hδ0.le
  calc ∑ n ∈ range N, (1 - δ) ^ (n / r) ≤ ∑ n ∈ range (r * N), (1 - δ) ^ (n / r) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_mul_of_pos_left N hr))
          (fun _ _ _ => pow_nonneg h0 _)
    _ = r * ∑ q ∈ range N, (1 - δ) ^ q := hblock N
    _ ≤ r * (1 / δ) := mul_le_mul_of_nonneg_left (hgeo N) (Nat.cast_nonneg r)
    _ = r / δ := by ring

-- A stochastic matrix with a probability vector `π` has a state; the minorization forces `δ ≤ 1`.
private theorem nonempty_and_le_one {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {π : S → ℝ}
    (hπ1 : ∑ y, π y = 1) {r : ℕ} {δ : ℝ} (hmin : ∀ x y, δ * π y ≤ (P ^ r) x y) :
    Nonempty S ∧ δ ≤ 1 := by
  obtain ⟨y₀⟩ : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hπ1
  refine ⟨⟨y₀⟩, ?_⟩
  have h := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hmin y₀ y
  rwa [← Finset.mul_sum, hπ1, mul_one, sum_row_of_mem_rowStochastic (pow_mem hP r) y₀] at h

-- Each term of the series: `|(Pⁿ f)(x)| ≤ (1 - δ) ^ ⌊n / r⌋ (b - a)` when `π f = 0` and
-- `a ≤ f ≤ b`.
private theorem abs_pow_mulVec_le {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {π : S → ℝ}
    (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) (hstat : π ᵥ* P = π) {r : ℕ} {δ : ℝ}
    (hmin : ∀ x y, δ * π y ≤ (P ^ r) x y) {f : S → ℝ} (hf : π ⬝ᵥ f = 0) {a b : ℝ}
    (ha : ∀ y, a ≤ f y) (hb : ∀ y, f y ≤ b) (n : ℕ) (x : S) :
    |((P ^ n) *ᵥ f) x| ≤ (1 - δ) ^ (n / r) * (b - a) := by
  obtain ⟨⟨y₀⟩, -⟩ := nonempty_and_le_one hP hπ1 hmin
  have hab : 0 ≤ b - a := by linarith [ha y₀, hb y₀]
  set c := (a + b) / 2
  have hrow : ∑ y, (P ^ n) x y = 1 := sum_row_of_mem_rowStochastic (pow_mem hP n) x
  have hπf : ∑ y, π y * f y = 0 := hf
  have e : ((P ^ n) *ᵥ f) x = ∑ y, ((P ^ n) x y - π y) * (f y - c) := by
    have hy : ∀ y, ((P ^ n) x y - π y) * (f y - c) =
        (P ^ n) x y * f y - c * (P ^ n) x y - π y * f y + c * π y := fun y => by ring
    rw [sum_congr rfl fun y _ => hy y]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hrow, hπ1, hπf]
    simp only [mulVec, dotProduct]
    ring
  have htv := tvDist_pow_le_of_minorization hP hπ0 hπ1 hstat hmin n x
  simp only [tvDist] at htv
  have hfc : ∀ y, |f y - c| ≤ (b - a) / 2 := fun y =>
    abs_le.2 ⟨by simp only [c]; linarith [ha y], by simp only [c]; linarith [hb y]⟩
  calc |((P ^ n) *ᵥ f) x| = |∑ y, ((P ^ n) x y - π y) * (f y - c)| := by rw [e]
    _ ≤ ∑ y, |(P ^ n) x y - π y| * |f y - c| := by
        simpa only [abs_mul] using abs_sum_le_sum_abs (fun y => ((P ^ n) x y - π y) * (f y - c))
          univ
    _ ≤ ∑ y, |(P ^ n) x y - π y| * ((b - a) / 2) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hfc y) (abs_nonneg _)
    _ = (1 / 2 * ∑ y, |(P ^ n) x y - π y|) * (b - a) := by rw [← sum_mul]; ring
    _ ≤ (1 - δ) ^ (n / r) * (b - a) := mul_le_mul_of_nonneg_right htv hab

/-- **The Poisson equation under a minorization condition.** Let $P$ be a stochastic matrix on a
finite set of states, with a stationary distribution $\pi$ ($\pi \ge 0$, $\sum_y \pi(y) = 1$ and
$\pi P = \pi$). Suppose that for some integer $r \ge 1$ and real $\delta > 0$,
$\delta\,\pi(y) \le P^r(x, y)$ for all states $x$ and $y$. Let $f$ be a real function on the
states with $\sum_y \pi(y) f(y) = 0$ and $a \le f(y) \le b$ for every state $y$. Then the series
$h = \sum_{n \ge 0} P^n f$ converges, and

1. $h - P h = f$, so $h$ solves the Poisson equation for $f$;
2. $\sum_y \pi(y) h(y) = 0$;
3. $|h(x)| \le r (b - a) / \delta$ for every state $x$.

Source: derived here. -/
theorem poisson_solution_of_minorization {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {π : S → ℝ} (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) (hstat : π ᵥ* P = π) {r : ℕ}
    (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) (hmin : ∀ x y, δ * π y ≤ (P ^ r) x y) {f : S → ℝ}
    (hf : π ⬝ᵥ f = 0) {a b : ℝ} (ha : ∀ y, a ≤ f y) (hb : ∀ y, f y ≤ b) :
    Summable (fun n => (P ^ n) *ᵥ f) ∧
      (∑' n, (P ^ n) *ᵥ f) - P *ᵥ (∑' n, (P ^ n) *ᵥ f) = f ∧
      π ⬝ᵥ (∑' n, (P ^ n) *ᵥ f) = 0 ∧
      ∀ x, |(∑' n, (P ^ n) *ᵥ f) x| ≤ r * (b - a) / δ := by
  obtain ⟨⟨y₀⟩, hδ1⟩ := nonempty_and_le_one hP hπ1 hmin
  have hab : 0 ≤ b - a := by linarith [ha y₀, hb y₀]
  set F : ℕ → S → ℝ := fun n => (P ^ n) *ᵥ f with hFdef
  have hterm : ∀ n x, |F n x| ≤ (1 - δ) ^ (n / r) * (b - a) :=
    abs_pow_mulVec_le hP hπ0 hπ1 hstat hmin hf ha hb
  have hgnn : ∀ n, 0 ≤ (1 - δ) ^ (n / r) * (b - a) := fun n =>
    mul_nonneg (pow_nonneg (by linarith) _) hab
  have hgsum : ∀ N, ∑ n ∈ range N, (1 - δ) ^ (n / r) * (b - a) ≤ r * (b - a) / δ := fun N => by
    rw [← sum_mul]
    calc (∑ n ∈ range N, (1 - δ) ^ (n / r)) * (b - a) ≤ r / δ * (b - a) :=
          mul_le_mul_of_nonneg_right (sum_range_pow_div_le hr hδ hδ1 N) hab
      _ = r * (b - a) / δ := by ring
  have hg : Summable (fun n => (1 - δ) ^ (n / r) * (b - a)) := summable_of_sum_range_le hgnn hgsum
  have hFx : ∀ x, Summable (fun n => F n x) := fun x =>
    Summable.of_norm_bounded hg (fun n => by rw [Real.norm_eq_abs]; exact hterm n x)
  have hF : Summable F := Pi.summable.2 hFx
  have hhx : ∀ x, HasSum (fun n => F n x) ((∑' n, F n) x) := fun x => by
    rw [Pi.tsum_apply hF]
    exact (hFx x).hasSum
  have hshift : ∀ n, F (n + 1) = P *ᵥ F n := fun n => by
    simp only [hFdef, pow_succ', ← mulVec_mulVec]
  have hPh : ∀ x, (P *ᵥ ∑' n, F n) x = (∑' n, F n) x - f x := fun x => by
    have h1 : HasSum (fun n => (P *ᵥ F n) x) ((P *ᵥ ∑' n, F n) x) := by
      simp only [mulVec, dotProduct]
      exact hasSum_sum fun y _ => (hhx y).mul_left (P x y)
    have h2 : HasSum (fun n => F (n + 1) x) ((∑' n, F n) x - f x) := by
      have := (hasSum_nat_add_iff' 1).2 (hhx x)
      simpa [hFdef] using this
    simp only [hshift] at h2
    exact h1.unique h2
  refine ⟨hF, funext fun x => ?_, ?_, fun x => ?_⟩
  · rw [Pi.sub_apply, hPh x]
    ring
  · have h1 : HasSum (fun n => π ⬝ᵥ F n) (π ⬝ᵥ ∑' n, F n) := by
      simp only [dotProduct]
      exact hasSum_sum fun y _ => (hhx y).mul_left (π y)
    have h0 : ∀ n, π ⬝ᵥ F n = 0 := fun n => by
      simp only [hFdef, dotProduct_mulVec, vecMul_pow_eq_self hstat, hf]
    simp only [h0] at h1
    exact h1.unique hasSum_zero
  · have h := (hhx x).norm_le_of_bounded hg.hasSum
      (fun n => by rw [Real.norm_eq_abs]; exact hterm n x)
    rw [Real.norm_eq_abs] at h
    exact h.trans (Real.tsum_le_of_sum_range_le hgnn hgsum)

/-- **Total rewards of a finite Markov chain under a minorization condition.** Let $P$ be a
stochastic matrix on a finite set of states, with a stationary distribution $\pi$, and suppose
that for some integer $r \ge 1$ and real $\delta > 0$, $\delta\,\pi(y) \le P^r(x, y)$ for all
states $x$ and $y$. Let $g$ be a real function on the states with $a \le g(y) \le b$ for every
state $y$, let $\bar g = \sum_y \pi(y) g(y)$, and let $h = \sum_{k \ge 0} P^k (g - \bar g)$, the
solution of the Poisson equation for $g - \bar g$. Then for every $n \ge 0$ and every state $x$,
$$\sum_{t < n} (P^t g)(x) = n \bar g + h(x) - (P^n h)(x),$$
and
$$\left|\sum_{t < n} (P^t g)(x) - n \bar g\right| \le \frac{2 r (b - a)}{\delta}.$$

Source: derived here. -/
theorem sum_range_pow_mulVec_of_minorization {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {π : S → ℝ} (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) (hstat : π ᵥ* P = π) {r : ℕ}
    (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) (hmin : ∀ x y, δ * π y ≤ (P ^ r) x y) {g : S → ℝ}
    {a b : ℝ} (ha : ∀ y, a ≤ g y) (hb : ∀ y, g y ≤ b) (n : ℕ) (x : S) :
    ∑ t ∈ range n, ((P ^ t) *ᵥ g) x =
        n * (π ⬝ᵥ g) + (∑' k, (P ^ k) *ᵥ fun y => g y - π ⬝ᵥ g) x -
          ((P ^ n) *ᵥ ∑' k, (P ^ k) *ᵥ fun y => g y - π ⬝ᵥ g) x ∧
      |∑ t ∈ range n, ((P ^ t) *ᵥ g) x - n * (π ⬝ᵥ g)| ≤ 2 * r * (b - a) / δ := by
  set c := π ⬝ᵥ g with hc
  set f : S → ℝ := fun y => g y - c with hfdef
  have hf : π ⬝ᵥ f = 0 := by
    simp only [hfdef, dotProduct, mul_sub, sum_sub_distrib, ← sum_mul, hπ1, one_mul, hc]
    simp only [sub_self]
  obtain ⟨-, heq, -, hbound⟩ := poisson_solution_of_minorization hP hπ0 hπ1 hstat hr hδ hmin hf
    (a := a - c) (b := b - c) (fun y => by simp only [hfdef]; linarith [ha y])
    (fun y => by simp only [hfdef]; linarith [hb y])
  set h := ∑' k, (P ^ k) *ᵥ f with hhdef
  have hB : ∀ y, |h y| ≤ r * (b - a) / δ := fun y => by
    have := hbound y
    rwa [sub_sub_sub_cancel_right] at this
  have hrowt : ∀ t, ((P ^ t) *ᵥ g) x = ((P ^ t) *ᵥ f) x + c := fun t => by
    have hrow : ∑ y, (P ^ t) x y = 1 := sum_row_of_mem_rowStochastic (pow_mem hP t) x
    simp only [hfdef, mulVec, dotProduct, mul_sub, sum_sub_distrib, ← sum_mul, hrow, one_mul]
    ring
  have hfh : f = h - P *ᵥ h := heq.symm
  have htel : ∑ t ∈ range n, ((P ^ t) *ᵥ f) x = h x - ((P ^ n) *ᵥ h) x := by
    have hstep : ∀ t, ((P ^ t) *ᵥ f) x = ((P ^ t) *ᵥ h) x - ((P ^ (t + 1)) *ᵥ h) x := fun t => by
      rw [hfh, mulVec_sub, Pi.sub_apply, mulVec_mulVec, ← pow_succ]
    rw [sum_congr rfl fun t _ => hstep t, sum_range_sub', pow_zero, one_mulVec]
  have hident : ∑ t ∈ range n, ((P ^ t) *ᵥ g) x = n * c + h x - ((P ^ n) *ᵥ h) x := by
    rw [sum_congr rfl fun t _ => hrowt t, sum_add_distrib, htel, sum_const, card_range,
      nsmul_eq_mul]
    ring
  refine ⟨hident, ?_⟩
  have hPn : |((P ^ n) *ᵥ h) x| ≤ r * (b - a) / δ := by
    have hrow : ∑ y, (P ^ n) x y = 1 := sum_row_of_mem_rowStochastic (pow_mem hP n) x
    calc |((P ^ n) *ᵥ h) x| = |∑ y, (P ^ n) x y * h y| := by simp only [mulVec, dotProduct]
      _ ≤ ∑ y, |(P ^ n) x y * h y| := abs_sum_le_sum_abs _ _
      _ = ∑ y, (P ^ n) x y * |h y| := by
          refine sum_congr rfl fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic (pow_mem hP n))]
      _ ≤ ∑ y, (P ^ n) x y * (r * (b - a) / δ) :=
          sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hB y) (nonneg_of_mem_rowStochastic (pow_mem hP n))
      _ = r * (b - a) / δ := by rw [← sum_mul, hrow, one_mul]
  rw [hident]
  calc |n * c + h x - ((P ^ n) *ᵥ h) x - n * c| = |h x - ((P ^ n) *ᵥ h) x| := by ring_nf
    _ ≤ |h x| + |((P ^ n) *ᵥ h) x| := abs_sub _ _
    _ ≤ r * (b - a) / δ + r * (b - a) / δ := add_le_add (hB x) hPn
    _ = 2 * r * (b - a) / δ := by ring

end MathlibExt.Probability.MarkovChain.PoissonEquationMinorization
