/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Runs with growing budgets as an interruptible algorithm

An optimizer that is told its budget $n$ in advance, such as an optimistic optimization method,
recommends a point after $n$ evaluations. When the budget is not given in advance, one runs it again
and again with budgets $b_0, b_1, \dots$ and, when interrupted at time $T$, recommends the output of
the last completed run. How much does this lose against knowing $T$? With the budgets $q^k$ for an
integer $q \ge 2$, at every time $T \ge 1$ the last completed run has a budget larger than
$(q - 1)T/q^2$, the factor $q^2/(q - 1)$ is the least one for these budgets, and no sequence of
budgets $b_k \ge 1$ has a factor below $4$, the factor of doubling.

**Setting.** For natural numbers $b_0, b_1, \dots$, the budgets, run $k$ occupies the times
$S_k \le t < S_{k+1}$, where $S_n = b_0 + \dots + b_{n-1}$; run $k$ is the last completed run at the
times $S_{k+1} \le T < S_{k+2}$.

* `lastRun_geometric`: for an integer $q \ge 2$ and the budgets $b_k = q^k$, if
  $S_{k+1} \le T < S_{k+2}$ then $(q - 1)T < q^2 q^k$; at the last time $T = S_{k+2} - 1$ at which
  run $k$ is the last completed run, $(q - 1)T + q = q^2 q^k$; and for every real $K < q^2/(q - 1)$
  some run $k$ has $K q^k < S_{k+2} - 1$.
* `error_lastRun_le`: for an integer $q \ge 2$, the budgets $b_k = q^k$, reals $c \ge 0$ and
  $\alpha \ge 0$, if $S_{k+1} \le T < S_{k+2}$ then
  $c (q^k)^{-\alpha} \le c (q^2/(q - 1))^\alpha T^{-\alpha}$; and for $c > 0$, $\alpha > 0$ and
  every real $C < (q^2/(q - 1))^\alpha$, some $k$ and $T$ with $S_{k+1} \le T < S_{k+2}$ have
  $C c T^{-\alpha} < c (q^k)^{-\alpha}$.
* `exists_lastRun_gt`: for every sequence of budgets $b_k \ge 1$ and every real $K < 4$, some run
  $k$ has $K b_k < S_{k+2} - 1$.

**Reading.** If a run with budget $n$ recommends a point of error at most $c n^{-\alpha}$, with
$c \ge 0$ and $\alpha \ge 0$, then the output of the last completed run of the budgets $q^k$ has
error at most $c (q^2/(q - 1))^\alpha T^{-\alpha}$ at every time $T \ge 1$: the bound
$c T^{-\alpha}$ of a run with the budget $T$, times the factor $(q^2/(q - 1))^\alpha$, which is
$4^\alpha$ for doubling, $q = 2$; for every integer $q \ge 2$ the factor $q^2/(q - 1)$ is at least
$4$ (tests). The last theorem shows that budgets $b_k \ge 1$ cannot do better than $4$: for every
$K < 4$ some time $T$ exceeds $K$ times the budget of the last completed run.

## References

* S. J. Russell and S. Zilberstein, *Composing real-time systems*, IJCAI 1991.
* S. Zilberstein, F. Charpillet and P. Chassaing, *Optimal sequencing of contract algorithms*,
  Annals of Mathematics and Artificial Intelligence 39 (2003).
* M. Chrobak, C. Kenyon, J. Noga and N. E. Young, *Incremental medians via online bidding*,
  Algorithmica 50 (2008).
-/

@[expose] public section

namespace Cslib.MachineLearning.OptimisticOptimization.AnytimeBudgets

open Finset

/-! ### Geometric budgets -/

-- The partial sums of the geometric budgets.
private theorem geom_sum_cast (q n : ℕ) :
    ((∑ j ∈ range n, q ^ j : ℕ) : ℤ) * ((q : ℤ) - 1) = (q : ℤ) ^ n - 1 := by
  push_cast
  exact geom_sum_mul (q : ℤ) n

/-- **With the budgets $q^k$ for an integer $q \ge 2$, the budget of the last completed run is
larger than $(q - 1)/q^2$ times the elapsed time, and the factor $q^2/(q - 1)$ cannot be lowered.**
Let $q \ge 2$ be an integer and let the runs have the budgets $b_k = q^k$, so that run $k$ occupies
the times $S_k \le t < S_{k+1}$ with $S_n = 1 + q + \dots + q^{n-1}$ and is the last completed run
at the times $S_{k+1} \le T < S_{k+2}$. Then:

1. for all natural numbers $k$ and $T$ with $S_{k+1} \le T < S_{k+2}$, $(q - 1)T < q^2 q^k$;
2. for every $k$, the time $T = S_{k+2} - 1$ has $S_{k+1} \le T$ and $(q - 1)T + q = q^2 q^k$;
3. for every real $K < q^2/(q - 1)$ there is a natural number $k$ with $K q^k < S_{k+2} - 1$.

Source: in substance, the factor $4$ of doubling for interruptible algorithms built from runs with
budgets given in advance is in S. J. Russell and S. Zilberstein, *Composing real-time systems*,
IJCAI 1991, and budgets that grow geometrically are studied in S. Zilberstein, F. Charpillet and P.
Chassaing, *Optimal sequencing of contract algorithms*, Annals of Mathematics and Artificial
Intelligence 39 (2003). Written here for every integer $q \ge 2$ and integer times; the proofs are
derived here. -/
theorem lastRun_geometric {q : ℕ} (hq : 2 ≤ q) :
    (∀ k T : ℕ, ∑ j ∈ range (k + 1), q ^ j ≤ T → T < ∑ j ∈ range (k + 2), q ^ j →
      (q - 1) * T < q ^ 2 * q ^ k) ∧
    (∀ k : ℕ, ∑ j ∈ range (k + 1), q ^ j ≤ ∑ j ∈ range (k + 2), q ^ j - 1 ∧
      (q - 1) * (∑ j ∈ range (k + 2), q ^ j - 1) + q = q ^ 2 * q ^ k) ∧
    ∀ K : ℝ, K < (q : ℝ) ^ 2 / (q - 1) →
      ∃ k : ℕ, K * (q : ℝ) ^ k < ((∑ j ∈ range (k + 2), q ^ j : ℕ) : ℝ) - 1 := by
  have hq1 : (1 : ℤ) ≤ (q : ℤ) - 1 := by
    have : (2 : ℤ) ≤ q := by exact_mod_cast hq
    linarith
  -- the sum up to `k + 2` is the sum up to `k + 1` plus `q ^ (k + 1) ≥ 1`
  have hstep : ∀ k : ℕ, ∑ j ∈ range (k + 2), q ^ j = ∑ j ∈ range (k + 1), q ^ j + q ^ (k + 1) :=
    fun k => sum_range_succ _ _
  have hpos : ∀ n : ℕ, 1 ≤ q ^ n := fun n => Nat.one_le_pow _ _ (by omega)
  have hsucc : ∀ k : ℕ, 1 ≤ ∑ j ∈ range (k + 2), q ^ j := by
    intro k
    rw [hstep]
    have := hpos (k + 1)
    omega
  -- the identity at the last time at which run `k` is the last completed run
  have hid : ∀ k : ℕ, (q - 1) * (∑ j ∈ range (k + 2), q ^ j - 1) + q = q ^ 2 * q ^ k := by
    intro k
    have h := geom_sum_cast q (k + 2)
    have h1 := hsucc k
    obtain ⟨N, hN⟩ : ∃ N, ∑ j ∈ range (k + 2), q ^ j = N := ⟨_, rfl⟩
    rw [hN] at h h1 ⊢
    zify [h1, (by omega : 1 ≤ q)]
    have e : (q : ℤ) ^ (k + 2) = (q : ℤ) ^ 2 * (q : ℤ) ^ k := by ring
    linear_combination h - e
  refine ⟨fun k T _ hT => ?_, fun k => ⟨?_, hid k⟩, fun K hK => ?_⟩
  · have h := hid k
    have hT' : T ≤ ∑ j ∈ range (k + 2), q ^ j - 1 := by omega
    have hmul : (q - 1) * T ≤ (q - 1) * (∑ j ∈ range (k + 2), q ^ j - 1) :=
      Nat.mul_le_mul_left _ hT'
    omega
  · have := hpos (k + 1)
    rw [hstep]
    omega
  · have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hq1r : (0 : ℝ) < q - 1 := by linarith
    have hgap : 0 < (q : ℝ) ^ 2 - K * (q - 1) := by
      rw [lt_div_iff₀ hq1r] at hK
      linarith
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((q : ℝ) / ((q : ℝ) ^ 2 - K * (q - 1)))
      (by linarith : (1 : ℝ) < q)
    refine ⟨k, ?_⟩
    have h := hid k
    have h1 := hsucc k
    obtain ⟨N, hN⟩ : ∃ N, ∑ j ∈ range (k + 2), q ^ j = N := ⟨_, rfl⟩
    rw [hN] at h h1 ⊢
    have hcast : ((q : ℝ) - 1) * ((N : ℝ) - 1) + q = (q : ℝ) ^ 2 * (q : ℝ) ^ k := by
      have := congrArg (fun n : ℕ => (n : ℝ)) h
      push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub h1] at this
      exact this
    rw [div_lt_iff₀ hgap] at hk
    have hS : (N : ℝ) - 1 = ((q : ℝ) ^ 2 * (q : ℝ) ^ k - q) / (q - 1) := by
      field_simp
      linarith
    rw [hS, lt_div_iff₀ hq1r]
    nlinarith

/-- **With the budgets $q^k$ for an integer $q \ge 2$ and runs of error at most $c n^{-\alpha}$ for
the budget $n$, $c \ge 0$ and $\alpha \ge 0$, the last completed run at every integer time $T \ge 1$
has error at most $c (q^2/(q - 1))^\alpha T^{-\alpha}$, and for $c > 0$ and $\alpha > 0$ no smaller
uniform factor follows from the bound $c n^{-\alpha}$ alone.** Let $q \ge 2$ be an integer, let the
runs have the budgets $b_k = q^k$, so that run $k$ is the last completed run at the times
$S_{k+1} \le T < S_{k+2}$ with $S_n = 1 + q + \dots + q^{n-1}$, and let $c$ and $\alpha$ be real
numbers, $c (q^k)^{-\alpha}$ being the error bound of run $k$. Then:

1. if $c \ge 0$ and $\alpha \ge 0$, every $k$ and $T$ with $S_{k+1} \le T < S_{k+2}$ satisfy
   $c (q^k)^{-\alpha} \le c (q^2/(q - 1))^\alpha T^{-\alpha}$;
2. if $c > 0$ and $\alpha > 0$, for every real $C < (q^2/(q - 1))^\alpha$ there are $k$ and $T$ with
   $S_{k+1} \le T < S_{k+2}$ and $C c T^{-\alpha} < c (q^k)^{-\alpha}$.

Source: in substance, the factor $4$ of doubling for interruptible algorithms built from runs with
budgets given in advance is in S. J. Russell and S. Zilberstein, *Composing real-time systems*,
IJCAI 1991, and budgets that grow geometrically are studied in S. Zilberstein, F. Charpillet and P.
Chassaing, *Optimal sequencing of contract algorithms*, Annals of Mathematics and Artificial
Intelligence 39 (2003). Derived here: the consequence for error bounds $c n^{-\alpha}$, with the
factor $(q^2/(q - 1))^\alpha$, and the proofs. -/
theorem error_lastRun_le {q : ℕ} (hq : 2 ≤ q) {c α : ℝ} :
    (0 ≤ c → 0 ≤ α → ∀ k T : ℕ, ∑ j ∈ range (k + 1), q ^ j ≤ T →
      T < ∑ j ∈ range (k + 2), q ^ j →
      c * ((q : ℝ) ^ k) ^ (-α) ≤ c * ((q : ℝ) ^ 2 / (q - 1)) ^ α * (T : ℝ) ^ (-α)) ∧
    (0 < c → 0 < α → ∀ C : ℝ, C < ((q : ℝ) ^ 2 / (q - 1)) ^ α →
      ∃ k T : ℕ, ∑ j ∈ range (k + 1), q ^ j ≤ T ∧ T < ∑ j ∈ range (k + 2), q ^ j ∧
        C * c * (T : ℝ) ^ (-α) < c * ((q : ℝ) ^ k) ^ (-α)) := by
  obtain ⟨h1, h2, h3⟩ := lastRun_geometric hq
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1r : (0 : ℝ) < q - 1 := by linarith
  have hρ : 0 < (q : ℝ) ^ 2 / (q - 1) := by positivity
  refine ⟨fun hc hα k T hlo hhi => ?_, fun hc hα C hC => ?_⟩
  · have hT1 : 1 ≤ T := by
      have : 1 ≤ ∑ j ∈ range (k + 1), q ^ j := by
        rw [sum_range_succ']
        simp
      omega
    have hTr : (0 : ℝ) < T := by exact_mod_cast hT1
    have hlt : ((q : ℝ) - 1) * T < (q : ℝ) ^ 2 * (q : ℝ) ^ k := by
      have := h1 k T hlo hhi
      have hcast : (((q - 1) * T : ℕ) : ℝ) < ((q ^ 2 * q ^ k : ℕ) : ℝ) := by exact_mod_cast this
      push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hcast
      exact hcast
    -- the budget of the last completed run is at least `(q - 1) T / q ^ 2`
    have hy : 0 < ((q : ℝ) - 1) * T / (q : ℝ) ^ 2 := by positivity
    have hle : ((q : ℝ) - 1) * T / (q : ℝ) ^ 2 ≤ (q : ℝ) ^ k := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hpow := Real.rpow_le_rpow_of_nonpos hy hle (by linarith : -α ≤ 0)
    have heq : (((q : ℝ) - 1) * T / (q : ℝ) ^ 2) ^ (-α) =
        ((q : ℝ) ^ 2 / (q - 1)) ^ α * (T : ℝ) ^ (-α) := by
      rw [show ((q : ℝ) - 1) * T / (q : ℝ) ^ 2 = ((q : ℝ) ^ 2 / (q - 1))⁻¹ * T by
        field_simp]
      rw [Real.mul_rpow (by positivity) hTr.le, Real.inv_rpow hρ.le, Real.rpow_neg hρ.le, inv_inv]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpow.trans_eq heq) hc
  · by_cases hC0 : C ≤ 0
    · refine ⟨0, 1, by simp, ?_, ?_⟩
      · simp [sum_range_succ]
        omega
      · have hpos : 0 < c * ((q : ℝ) ^ 0) ^ (-α) := by simp [hc]
        have hle : C * c * ((1 : ℕ) : ℝ) ^ (-α) ≤ 0 := by
          simp only [Nat.cast_one, Real.one_rpow, mul_one]
          exact mul_nonpos_of_nonpos_of_nonneg hC0 hc.le
        linarith
    · push Not at hC0
      set K := C ^ (1 / α) with hK
      have hKpos : 0 < K := Real.rpow_pos_of_pos hC0 _
      have hKlt : K < (q : ℝ) ^ 2 / (q - 1) := by
        have h := Real.rpow_lt_rpow hC0.le hC (by positivity : 0 < 1 / α)
        rwa [← Real.rpow_mul hρ.le, mul_one_div_cancel hα.ne', Real.rpow_one] at h
      obtain ⟨k, hk⟩ := h3 K hKlt
      obtain ⟨hlo, -⟩ := h2 k
      have hS1 := (h2 k).1
      set T := ∑ j ∈ range (k + 2), q ^ j - 1 with hT
      have hge : 1 ≤ ∑ j ∈ range (k + 2), q ^ j := by
        rw [sum_range_succ']
        simp
      have hTcast : (T : ℝ) = ((∑ j ∈ range (k + 2), q ^ j : ℕ) : ℝ) - 1 := by
        rw [hT, Nat.cast_sub hge, Nat.cast_one]
      refine ⟨k, T, hS1, by omega, ?_⟩
      have hqk : (0 : ℝ) < (q : ℝ) ^ k := by positivity
      have hTpos : (0 : ℝ) < T := by
        rw [hTcast]
        nlinarith
      have hk' : K * (q : ℝ) ^ k < T := by rwa [hTcast]
      -- raise `K q^k < T` to the power `α`
      have hpow := Real.rpow_lt_rpow (by positivity) hk' hα
      rw [Real.mul_rpow hKpos.le hqk.le, hK, ← Real.rpow_mul hC0.le, one_div_mul_cancel hα.ne',
        Real.rpow_one] at hpow
      rw [Real.rpow_neg hTpos.le, Real.rpow_neg hqk.le]
      have hqa : 0 < ((q : ℝ) ^ k) ^ α := Real.rpow_pos_of_pos hqk _
      have hTa : 0 < (T : ℝ) ^ α := Real.rpow_pos_of_pos hTpos _
      have key : C / (T : ℝ) ^ α < (((q : ℝ) ^ k) ^ α)⁻¹ := by
        rw [div_lt_iff₀ hTa, inv_mul_eq_div, lt_div_iff₀ hqa]
        exact hpow
      calc C * c * ((T : ℝ) ^ α)⁻¹ = c * (C / (T : ℝ) ^ α) := by ring
        _ < c * (((q : ℝ) ^ k) ^ α)⁻¹ := mul_lt_mul_of_pos_left key hc

/-! ### No budgets beat the factor 4 -/

-- One step of the ratio iteration falls by a fixed amount: `K - K / r ≤ r - δ` on `[1, K + 1]`.
private theorem ratio_step {K r : ℝ} (hK0 : 0 < K) (hK4 : K < 4) (hr1 : 1 ≤ r) (hrK : r ≤ K + 1) :
    K - K / r ≤ r - K * (4 - K) / (4 * (K + 1)) := by
  have hr0 : 0 < r := by linarith
  have hδ0 : 0 ≤ K * (4 - K) / (4 * (K + 1)) := by
    apply div_nonneg <;> nlinarith
  have hδr : K * (4 - K) / (4 * (K + 1)) * r ≤ K * (4 - K) / 4 := by
    calc K * (4 - K) / (4 * (K + 1)) * r ≤ K * (4 - K) / (4 * (K + 1)) * (K + 1) :=
          mul_le_mul_of_nonneg_left hrK hδ0
      _ = K * (4 - K) / 4 := by field_simp
  have e : r - K * (4 - K) / (4 * (K + 1)) - (K - K / r) =
      ((r - K / 2) ^ 2 + (K * (4 - K) / 4 - K * (4 - K) / (4 * (K + 1)) * r)) / r := by
    field_simp
    ring
  have hnn : 0 ≤ ((r - K / 2) ^ 2 + (K * (4 - K) / 4 - K * (4 - K) / (4 * (K + 1)) * r)) / r :=
    div_nonneg (by nlinarith [sq_nonneg (r - K / 2)]) hr0.le
  linarith

/-- **For every sequence of budgets $b_k \ge 1$ and every $K < 4$, some time exceeds $K$ times the
budget of the last completed run.** Let $b_0, b_1, \dots$ be natural numbers with $b_k \ge 1$, the
budgets of runs made one after another, so that run $k$ occupies the times $S_k \le t < S_{k+1}$
with $S_n = b_0 + \dots + b_{n-1}$ and $T = S_{k+2} - 1$ is the last time at which run $k$ is the
last completed run. Then for every real $K < 4$ there is a natural number $k$ with
$K b_k < S_{k+2} - 1$.

Source: in substance, the optimality of the factor $4$ among sequences of runs is in S. Zilberstein,
F. Charpillet and P. Chassaing, *Optimal sequencing of contract algorithms*, Annals of Mathematics
and Artificial Intelligence 39 (2003), and the same inequality is that of online bidding in
M. Chrobak, C. Kenyon, J. Noga and N. E. Young, *Incremental medians via online bidding*,
Algorithmica 50 (2008); written here for integer budgets; the proof is derived here. -/
theorem exists_lastRun_gt {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k) {K : ℝ} (hK : K < 4) :
    ∃ k : ℕ, K * b k < ((∑ j ∈ range (k + 2), b j : ℕ) : ℝ) - 1 := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, ∀ n, S n = ((∑ j ∈ range n, b j : ℕ) : ℝ) := ⟨_, fun _ => rfl⟩
  have hb' : ∀ n, (1 : ℝ) ≤ b n := fun n => by exact_mod_cast hb n
  have hsucc : ∀ n, S (n + 1) = S n + b n := by
    intro n
    rw [hS, hS, sum_range_succ]
    push_cast
    ring
  have hge : ∀ n : ℕ, (n : ℝ) ≤ S n := by
    intro n
    induction n with
    | zero => simp [hS]
    | succ n ih =>
      rw [hsucc]
      push_cast
      linarith [hb' n]
  by_contra hcon
  push Not at hcon
  have hall : ∀ k, S (k + 2) - 1 ≤ K * b k := fun k => by rw [hS]; exact hcon k
  -- a nonpositive `K` is impossible already for the first run
  rcases le_or_gt K 0 with hK0 | hK0
  · have h := hall 0
    have h2 : S 2 = S 0 + b 0 + b 1 := by rw [hsucc, hsucc]
    have hS0 : S 0 = 0 := by simp [hS]
    nlinarith [hb' 0, hb' 1]
  -- the ratios `r k = S (k + 2) / S (k + 1)` lie in `[1, K + 1]`
  have hpos : ∀ n : ℕ, (n : ℝ) + 1 ≤ S (n + 1) := fun n => by
    have := hge (n + 1)
    push_cast at this
    exact this
  have hSpos : ∀ n, 0 < S (n + 1) := fun n => by
    have := hpos n
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  set r : ℕ → ℝ := fun k => S (k + 2) / S (k + 1) with hr
  have hr1 : ∀ k, 1 ≤ r k := by
    intro k
    simp only [hr]
    rw [le_div_iff₀ (hSpos k), one_mul, show k + 2 = k + 1 + 1 by ring, hsucc (k + 1)]
    linarith [hb' (k + 1)]
  have hrK : ∀ k, r k ≤ K + 1 := by
    intro k
    simp only [hr]
    rw [div_le_iff₀ (hSpos k)]
    have h := hall k
    have hbk : (b k : ℝ) ≤ S (k + 1) := by
      rw [hsucc]
      have : (k : ℝ) ≤ S k := hge k
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have h1 : (1 : ℝ) ≤ S (k + 1) := by
      have := hpos k
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    nlinarith
  -- each ratio is below the previous one by `δ`, up to `1 / (k + 2)`
  set δ := K * (4 - K) / (4 * (K + 1)) with hδ
  have hδpos : 0 < δ := by
    rw [hδ]
    apply div_pos <;> nlinarith
  have hdec : ∀ k, r (k + 1) ≤ r k - δ + 1 / ((k : ℝ) + 2) := by
    intro k
    have hx := hSpos k
    have hy := hSpos (k + 1)
    have h := hall (k + 1)
    have hbk : (b (k + 1) : ℝ) = S (k + 2) - S (k + 1) := by
      rw [show k + 2 = k + 1 + 1 by ring, hsucc (k + 1)]
      ring
    rw [hbk] at h
    have hstep := ratio_step hK0 hK (hr1 k) (hrK k)
    have hK' : K / r k = K * S (k + 1) / S (k + 2) := by
      simp only [hr]
      field_simp
    have hyk : (k : ℝ) + 2 ≤ S (k + 2) := by
      have := hpos (k + 1)
      push_cast at this
      linarith
    have hinv : 1 / S (k + 2) ≤ 1 / ((k : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) hyk
    have hr' : r (k + 1) ≤ K - K * S (k + 1) / S (k + 2) + 1 / S (k + 2) := by
      simp only [hr]
      rw [show k + 1 + 2 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring]
      rw [div_le_iff₀ hy]
      have e : (K - K * S (k + 1) / S (k + 2) + 1 / S (k + 2)) * S (k + 2) =
          K * S (k + 2) - K * S (k + 1) + 1 := by
        field_simp
      rw [e]
      linarith
    rw [← hK'] at hr'
    linarith
  -- after `N ≥ 2 / δ` the ratios fall by `δ / 2` at each step, which is impossible
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / δ)
  have hNδ : 2 ≤ δ * N := by
    rw [div_le_iff₀ hδpos] at hN
    linarith
  have hfall : ∀ m : ℕ, r (N + m) ≤ r N - m * (δ / 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hdec (N + m)
      have hsmall : 1 / (((N + m : ℕ) : ℝ) + 2) ≤ δ / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        push_cast
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      rw [show N + (m + 1) = N + m + 1 by ring]
      push_cast
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * K / δ)
  have h := hfall m
  have hm' : K < m * (δ / 2) := by
    rw [div_lt_iff₀ hδpos] at hm
    linarith
  linarith [hr1 (N + m), hrK N]


end Cslib.MachineLearning.OptimisticOptimization.AnytimeBudgets
