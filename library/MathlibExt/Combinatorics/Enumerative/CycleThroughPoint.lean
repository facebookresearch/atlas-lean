/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The cycle through a given point of a random permutation has a uniform length

A permutation of $n \ge 1$ points splits them into cycles. Draw the permutation uniformly from the
$n!$ permutations and fix a point $x$. How long is the cycle through $x$? Every length
$k = 1, \dots, n$ is equally likely, with probability $1/n$, so that the mean length is $(n + 1)/2$:
a point lies in a long cycle as often as in a short one. Counting over all points, for each length
$k \le n$ the expected number of points that lie in a cycle of length $k$ is $1$. The length of the
cycle of $\sigma$ through $x$ is the least $j \ge 1$ with $\sigma^j(x) = x$.

* `card_minimalPeriod_eq_div`: for a permutation drawn uniformly from the $n!$ permutations of
  $n \ge 1$ points and any point $x$, the cycle through $x$ has length $k$ with probability $1/n$,
  for every $1 \le k \le n$.
* `sum_minimalPeriod_div`: for $n \ge 1$, the mean length of the cycle through $x$ is $(n + 1)/2$.
* `sum_card_minimalPeriod_eq_div`: for $1 \le k \le n$, the expected number of points that lie in a
  cycle of length $k$ is $1$.

**Reading.** Of the $6$ permutations of $3$ points, $2$ fix a given point, $2$ put it in a cycle of
length $2$ and $2$ in a cycle of length $3$. For $10$ points the mean length of the cycle through a
given point is $11/2$ (tests).

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Volume I, third edition,
  Wiley, 1968, Chapter X, Section 6.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.CycleThroughPoint

open Equiv Finset Function

-- The cycle through a point of a permutation of a finite set has a positive length.
private lemma minimalPeriod_pos {n : ℕ} (σ : Perm (Fin n)) (x : Fin n) :
    0 < minimalPeriod σ x := by
  have hord := (isOfFinOrder_of_finite σ).orderOf_pos
  refine IsPeriodicPt.minimalPeriod_pos hord ?_
  change (σ ^ orderOf σ : Perm (Fin n)) x = x
  rw [pow_orderOf_eq_one]
  rfl

-- Conjugation moves the cycles: the cycle of `τ σ τ⁻¹` through `τ y` has the length of the cycle
-- of `σ` through `y`.
private lemma minimalPeriod_conj {n : ℕ} (σ τ : Perm (Fin n)) (y : Fin n) :
    minimalPeriod (τ * σ * τ⁻¹ : Perm (Fin n)) (τ y) = minimalPeriod σ y := by
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro j
  have hit : ∀ m : ℕ, (⇑(τ * σ * τ⁻¹ : Perm (Fin n)))^[m] (τ y) = τ (σ^[m] y) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      simp
  unfold IsPeriodicPt IsFixedPt
  rw [hit]
  exact τ.injective.eq_iff

-- The length of the cycle through `0` of the permutation built from `p` and `e`.
private lemma minimalPeriod_decomposeFin {m : ℕ} (p : Fin (m + 1)) (e : Perm (Fin m)) :
    minimalPeriod (Perm.decomposeFin.symm (p, e)) 0 =
      if h : p = 0 then 1 else minimalPeriod e (p.pred h) + 1 := by
  set σ := Perm.decomposeFin.symm (p, e)
  split_ifs with hp
  · subst hp
    rw [minimalPeriod_eq_one_iff_isFixedPt]
    exact Perm.decomposeFin_symm_apply_zero 0 e
  · set q := p.pred hp
    have hpq : p = q.succ := (Fin.succ_pred p hp).symm
    set M := minimalPeriod e q
    have hM := minimalPeriod_pos e q
    -- the orbit of `0` runs through the orbit of `q` under `e`, shifted by one
    have hiter : ∀ j, j < M → σ^[j + 1] 0 = (e^[j] q).succ := by
      intro j
      induction j with
      | zero =>
        intro _
        simp [σ, Perm.decomposeFin_symm_apply_zero, hpq]
      | succ j ih =>
        intro hj
        rw [Function.iterate_succ_apply', ih (by omega), Perm.decomposeFin_symm_apply_succ,
          ← Function.iterate_succ_apply' e]
        have hne : e^[j + 1] q ≠ q :=
          not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega : j + 1 ≠ 0) hj
        rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)]
        rw [hpq]
        exact fun h => hne (Fin.succ_injective _ h)
    have hlast : σ^[M + 1] 0 = 0 := by
      obtain ⟨j, hj⟩ : ∃ j, M = j + 1 := ⟨M - 1, by omega⟩
      have hper : e^[j + 1] q = q := by
        rw [← hj]
        exact iterate_minimalPeriod
      rw [hj, Function.iterate_succ_apply', hiter j (by omega), Perm.decomposeFin_symm_apply_succ,
        ← Function.iterate_succ_apply' e, hper, ← hpq, swap_apply_right]
    apply le_antisymm
    · exact IsPeriodicPt.minimalPeriod_le (by omega) hlast
    · by_contra hlt
      rw [not_le] at hlt
      have hpos := minimalPeriod_pos σ 0
      obtain ⟨j, hj⟩ : ∃ j, minimalPeriod σ 0 = j + 1 := ⟨minimalPeriod σ 0 - 1, by omega⟩
      have h0 := iterate_minimalPeriod (f := σ) (x := 0)
      rw [hj, hiter j (by omega)] at h0
      exact Fin.succ_ne_zero _ h0

-- The count at the point `0`, from the counts at every point for one point less.
private lemma card_minimalPeriod_eq : ∀ (n : ℕ) (x : Fin n) (k : ℕ), 1 ≤ k → k ≤ n →
    #{σ : Perm (Fin n) | minimalPeriod σ x = k} = (n - 1).factorial := by
  intro n
  induction n with
  | zero => intro x; exact x.elim0
  | succ m ih =>
    intro x k hk hkn
    -- move the point to `0` by conjugation
    have hx : #{σ : Perm (Fin (m + 1)) | minimalPeriod σ x = k} =
        #{σ : Perm (Fin (m + 1)) | minimalPeriod σ 0 = k} := by
      refine card_nbij' (fun σ => swap 0 x * σ * (swap 0 x)⁻¹)
        (fun σ => swap 0 x * σ * (swap 0 x)⁻¹) ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
        have := minimalPeriod_conj σ (swap 0 x) x
        rw [swap_apply_right] at this
        rw [this, hσ]
      · intro σ hσ
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
        have := minimalPeriod_conj σ (swap 0 x) 0
        rw [swap_apply_left] at this
        rw [this, hσ]
      · intro σ _
        simp [mul_assoc]
      · intro σ _
        simp [mul_assoc]
    rw [hx, ← card_map Perm.decomposeFin.toEmbedding]
    have hset : (filter (fun σ : Perm (Fin (m + 1)) => minimalPeriod σ 0 = k) univ).map
        Perm.decomposeFin.toEmbedding =
        univ.filter (fun pe : Fin (m + 1) × Perm (Fin m) =>
          (if h : pe.1 = 0 then 1 else minimalPeriod pe.2 (pe.1.pred h) + 1) = k) := by
      ext ⟨p, e⟩
      simp only [mem_map_equiv, mem_filter, mem_univ, true_and]
      rw [← minimalPeriod_decomposeFin]
    rw [hset, card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp only [dite_true, Fin.succ_ne_zero, dite_false, Fin.pred_succ]
    have hrest : ∀ q : Fin m, ∑ e : Perm (Fin m),
        (if minimalPeriod e q + 1 = k then 1 else 0) =
        if 2 ≤ k then (m - 1).factorial else 0 := by
      intro q
      rw [← card_filter]
      split_ifs with h2
      · rw [← ih q (k - 1) (by omega) (by omega)]
        congr 1
        ext e
        simp only [mem_filter, mem_univ, true_and]
        omega
      · rw [card_eq_zero, filter_eq_empty_iff]
        intro e _
        have := minimalPeriod_pos e q
        omega
    simp_rw [hrest]
    simp only [sum_const, card_univ, Fintype.card_fin, Fintype.card_perm, smul_eq_mul]
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · obtain rfl : k = 1 := by omega
      simp
    · rw [ite_eq_right (by omega : ¬ 1 = k), ite_eq_left h2, mul_zero, zero_add,
        Nat.add_sub_cancel]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.factorial_succ]

/-- **For a permutation drawn uniformly from the $n!$ permutations of $n \ge 1$ points and any point
$x$, the cycle through $x$ has length $k$ with probability $1/n$, for every $1 \le k \le n$.** Let
$\sigma$ be uniform among the $n!$ permutations of $\{0, \dots, n - 1\}$ and let $x$ be a point.
Then for every $k$ with $1 \le k \le n$, the least $j \ge 1$ with $\sigma^j(x) = x$ equals $k$ with
probability $1/n$; the hypotheses force $n \ge 1$.

Source: in substance, W. Feller, *An Introduction to Probability Theory and Its Applications*,
Volume I, third edition, Wiley, 1968, Chapter X, Section 6. Derived here: the statement in this
form. -/
theorem card_minimalPeriod_eq_div {n : ℕ} (x : Fin n) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (#{σ : Perm (Fin n) | minimalPeriod σ x = k} : ℝ) / n.factorial = 1 / n := by
  rw [card_minimalPeriod_eq n x k hk hkn]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

-- The length of the cycle through a point lies between `1` and `n`.
private lemma minimalPeriod_mem_Icc {n : ℕ} (σ : Perm (Fin n)) (x : Fin n) :
    minimalPeriod σ x ∈ Icc 1 n := by
  have h1 := minimalPeriod_pos σ x
  have h2 := minimalPeriod_le_card (f := σ) (x := x)
  rw [Fintype.card_fin] at h2
  exact mem_Icc.2 ⟨h1, h2⟩

-- The sum `1 + 2 + ⋯ + n`.
private lemma sum_Icc_cast (n : ℕ) : ∑ k ∈ Icc 1 n, (k : ℝ) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- **For a permutation drawn uniformly from the $n!$ permutations of $n \ge 1$ points and any point
$x$, the mean length of the cycle through $x$ is $(n + 1)/2$.** Let $n \ge 1$, let $\sigma$ be
uniform among the $n!$ permutations of $\{0, \dots, n - 1\}$ and let $x$ be a point. Then the least
$j \ge 1$ with $\sigma^j(x) = x$ has the mean $(n + 1)/2$.

Source: derived here. -/
theorem sum_minimalPeriod_div {n : ℕ} (hn : 1 ≤ n) (x : Fin n) :
    (∑ σ : Perm (Fin n), (minimalPeriod σ x : ℝ)) / n.factorial = (n + 1) / 2 := by
  have hfib : ∑ σ : Perm (Fin n), (minimalPeriod σ x : ℝ) =
      ∑ k ∈ Icc 1 n, (k : ℝ) * #{σ : Perm (Fin n) | minimalPeriod σ x = k} := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := Icc 1 n)
      (g := fun σ : Perm (Fin n) => minimalPeriod σ x)
      (fun σ _ => minimalPeriod_mem_Icc σ x)]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2], sum_const, nsmul_eq_mul,
      mul_comm]
  have hcount : ∀ k ∈ Icc 1 n, (k : ℝ) * #{σ : Perm (Fin n) | minimalPeriod σ x = k} =
      k * (n - 1).factorial := by
    intro k hk
    rw [mem_Icc] at hk
    rw [card_minimalPeriod_eq n x k hk.1 hk.2]
  rw [hfib, sum_congr rfl hcount, ← sum_mul]
  rw [sum_Icc_cast n]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- **For a permutation drawn uniformly from the $n!$ permutations of $n \ge 1$ points and every
length $1 \le k \le n$, the expected number of points that lie in a cycle of length $k$ is $1$.**
Let $\sigma$ be uniform among the $n!$ permutations of $\{0, \dots, n - 1\}$ and let
$1 \le k \le n$. Then the number of points $y$ whose cycle has length $k$, the points $y$ for which
the least $j \ge 1$ with $\sigma^j(y) = y$ is $k$, has the mean $1$; the hypotheses force $n \ge 1$.

Source: in substance, W. Feller, *An Introduction to Probability Theory and Its Applications*,
Volume I, third edition, Wiley, 1968, Chapter X, Section 6. Derived here: the statement in this
form. -/
theorem sum_card_minimalPeriod_eq_div {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∑ σ : Perm (Fin n), (#{y | minimalPeriod σ y = k} : ℝ)) / n.factorial = 1 := by
  have hswap : ∑ σ : Perm (Fin n), (#{y | minimalPeriod σ y = k} : ℝ) =
      ∑ y : Fin n, (#{σ : Perm (Fin n) | minimalPeriod σ y = k} : ℝ) := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact sum_comm
  rw [hswap]
  simp_rw [card_minimalPeriod_eq n _ k hk hkn]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

end MathlibExt.Combinatorics.Enumerative.CycleThroughPoint
