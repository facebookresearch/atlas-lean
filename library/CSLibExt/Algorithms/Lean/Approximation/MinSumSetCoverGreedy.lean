/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.MinSumSetCover.FirstCover
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Greedy ordering of checks by remaining rejected weight and cost

An answer must pass several checks, and one stops at the first check that rejects it. In which
order should the checks be run when they overlap, that is, when several checks reject the same
answers?

A finite set $U$ of answers carries weights $w(x) \ge 0$; the check $j$ has the cost $d_j \in
\mathbb N$ and rejects the answers of the set $F_j$. The cost of an order $j_1, \dots, j_n$ of the
checks is $$C = \sum_{x \in U} w(x)\, T(x),$$ where $T(x) = d_{j_1} + \dots + d_{j_k}$ if $j_k$ is
the first check of the order that rejects $x$, and $T(x) = d_{j_1} + \dots + d_{j_n}$ if no check
rejects $x$; for weights of sum $1$ it is the expected cost. At each step let $b_i$ be the weight
still present that check $i$ rejects. An order is *greedy* if the chosen check $j$ satisfies $b_i
d_j\le b_j d_i$ for every remaining occurrence $i$. For positive costs this maximizes rejected
weight per unit cost.

* `IsGreedy`: the greedy orders, by a condition without division.
* `prefixCost_le_of_isGreedy`: the cost of a greedy order, minus the cost of the answers that no
  check rejects, is at most $4$ times the same difference for every order of the same checks; so a
  greedy order costs at most $4$ times every order.
* `prefixCost_copies`: ordering by total rejected weight can be arbitrarily worse. With $n\ge1$
  copies rejecting just the first of two answers of weights $3/5$ and $2/5$, and one check rejecting
  just the second, all of cost $1$, this order costs $1+2n/5$ while the best costs $7/5$.
* `prefixCost_fiveChecks`: a greedy order is not always the best: in an example with the answers
  $0, \dots, 4$ and the checks $0, \dots, 3$, all of cost $1$, the only greedy order costs $19$ and
  another order $18$.

**Reading.** Each check should be measured on the answers that pass the earlier ones, not on all of
them; the order then never costs more than $4$ times the best one, however the checks overlap.
Nothing is claimed on whether $4$ can be improved, on checks that can be run in parallel, or on
checks that err.

## References

* U. Feige, L. Lovász and P. Tetali, *Approximating min sum set cover*, Algorithmica 40(4) (2004),
  219–234 (not read; unverified).
* K. Munagala, S. Babu, R. Motwani and J. Widom, *The Pipelined Set Cover Problem*, ICDT 2005 (not
  read; unverified).
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MinSumSetCoverGreedy

open Cslib.Algorithms.Lean.MinSumSetCover

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

/-- **Greedy order of checks.** Let $U$ be a finite set of answers with real weights $w$, and let
each check $j$ have the cost $d_j \in \mathbb N$ and reject the answers of the finite set $F_j$. An
order $j_1, \dots, j_n$ of checks is greedy if for every $1\le k\le n$ and every
$i\in\{j_k,\dots,j_n\}$, $$w(F_i \cap R_k)\, d_{j_k} \le w(F_{j_k} \cap R_k)\, d_i,$$ where $R_k$
consists of the answers in $U$ not rejected before step $k$ and $w(A)=\sum_{x\in A}w(x)$. For
positive costs this maximizes $w(F_i\cap R_k)/d_i$ over the suffix starting at $k$, including
repeated occurrences.

Source: the greedy rule of U. Feige, L. Lovász and P. Tetali, *Approximating min sum set cover*,
Algorithmica 40(4) (2004), 219–234 (not read; unverified) for checks of cost $1$, and of K.
Munagala, S. Babu, R. Motwani and J. Widom, *The Pipelined Set Cover Problem*, ICDT 2005 (not read;
unverified) for costs; here as a condition without division. -/
def IsGreedy (F : ι → Finset α) (U : Finset α) (w : α → ℝ) (d : ι → ℕ) (g : List ι) : Prop :=
  ∀ pre j post, g = pre ++ j :: post → ∀ i ∈ j :: post,
    (residual F U w pre.toFinset - residual F U w (insert i pre.toFinset)) * d j ≤
      (residual F U w pre.toFinset - residual F U w (insert j pre.toFinset)) * d i

-- The weight a check removes from the remaining answers.
private theorem residual_sub_insert (F : ι → Finset α) (U : Finset α) (w : α → ℝ) (S : Finset ι)
    (i : ι) : residual F U w S - residual F U w (insert i S) =
      ∑ x ∈ (U.filter fun x ↦ ∀ i' ∈ S, x ∉ F i').filter (· ∈ F i), w x := by
  have h : (U.filter fun x ↦ ∀ i' ∈ insert i S, x ∉ F i') =
      (U.filter fun x ↦ ∀ i' ∈ S, x ∉ F i').filter (· ∉ F i) := by
    rw [filter_filter]
    exact filter_congr fun x _ ↦ by simp [and_comm]
  rw [residual, residual, h, ← sum_filter_add_sum_filter_not
    (U.filter fun x ↦ ∀ i' ∈ S, x ∉ F i') (· ∈ F i)]
  ring

omit [DecidableEq ι] in
-- Residuals are nonnegative for nonnegative weights.
private theorem residual_nonneg (F : ι → Finset α) {U : Finset α} {w : α → ℝ}
    (hw : ∀ x ∈ U, 0 ≤ w x) (S : Finset ι) : 0 ≤ residual F U w S :=
  sum_nonneg fun x hx ↦ hw x (mem_filter.mp hx).1

omit [DecidableEq ι] in
-- Residuals decrease when more checks are run.
private theorem residual_anti (F : ι → Finset α) {U : Finset α} {w : α → ℝ}
    (hw : ∀ x ∈ U, 0 ≤ w x) {S S' : Finset ι} (h : S ⊆ S') :
    residual F U w S' ≤ residual F U w S := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun x hx _ ↦ hw x (mem_filter.mp hx).1
  intro x hx
  simp only [mem_filter] at hx ⊢
  exact ⟨hx.1, fun i hi ↦ hx.2 i (h hi)⟩

omit [DecidableEq ι] in
-- The time of an answer is at most the total cost.
private theorem elapsed_le_sum (F : ι → Finset α) (d : ι → ℕ) (x : α) (l : List ι) :
    elapsed F d x l ≤ (l.map d).sum := by
  induction l with
  | nil => simp [elapsed]
  | cons j l ih =>
    simp only [elapsed, List.map_cons, List.sum_cons]
    split_ifs <;> omega

omit [DecidableEq ι] in
-- An answer that no check rejects takes the total cost.
private theorem elapsed_eq_sum (F : ι → Finset α) (d : ι → ℕ) (x : α) (l : List ι)
    (h : ∀ i ∈ l, x ∉ F i) : elapsed F d x l = (l.map d).sum := by
  induction l with
  | nil => simp [elapsed]
  | cons j l ih =>
    simp only [elapsed, List.map_cons, List.sum_cons, h j (List.mem_cons_self ..),
      ite_false, ih fun i hi ↦ h i (List.mem_cons_of_mem _ hi)]

omit [DecidableEq ι] in
-- An answer rejected by the time `t` is rejected by a check of a prefix of cost at most `t`.
private theorem exists_take_of_elapsed_le (F : ι → Finset α) (d : ι → ℕ) (x : α) (l : List ι)
    (t : ℕ) (hx : ∃ i ∈ l, x ∈ F i) (ht : elapsed F d x l ≤ t) :
    ∃ m, (∃ i ∈ l.take m, x ∈ F i) ∧ ((l.take m).map d).sum ≤ t := by
  induction l generalizing t with
  | nil => simp at hx
  | cons j l ih =>
    by_cases hj : x ∈ F j
    · refine ⟨1, ⟨j, by simp, hj⟩, ?_⟩
      simp only [elapsed, hj, ite_true] at ht
      simpa using ht
    · simp only [elapsed, hj, ite_false] at ht
      obtain ⟨i, hi, hxi⟩ := hx
      have hil : i ∈ l := by
        rcases List.mem_cons.mp hi with rfl | h
        · exact absurd hxi hj
        · exact h
      obtain ⟨m, ⟨i', hi', hxi'⟩, hm⟩ := ih (t - d j) ⟨i, hil, hxi⟩ (by omega)
      refine ⟨m + 1, ⟨i', by simp [hi'], hxi'⟩, ?_⟩
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      omega

omit [DecidableEq ι] in
-- The union bound for the answers rejected by some check of a list.
private theorem sum_filter_exists_le (F : ι → Finset α) {s : Finset α} {w : α → ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (Q : List ι) :
    ∑ x ∈ s.filter (fun x ↦ ∃ i ∈ Q, x ∈ F i), w x ≤
      (Q.map fun i ↦ ∑ x ∈ s.filter (· ∈ F i), w x).sum := by
  induction Q with
  | nil => simp
  | cons a Q ih =>
    have h : s.filter (fun x ↦ ∃ i ∈ a :: Q, x ∈ F i) =
        s.filter (· ∈ F a) ∪ s.filter (fun x ↦ ∃ i ∈ Q, x ∈ F i) := by
      rw [← filter_or]
      exact filter_congr fun x _ ↦ by simp
    rw [h, List.map_cons, List.sum_cons]
    have hinter : 0 ≤ ∑ x ∈ s.filter (· ∈ F a) ∩ s.filter (fun x ↦ ∃ i ∈ Q, x ∈ F i), w x :=
      sum_nonneg fun x hx ↦ hw x (mem_filter.mp (mem_inter.mp hx).1).1
    have := sum_union_inter (s₁ := s.filter (· ∈ F a))
      (s₂ := s.filter (fun x ↦ ∃ i ∈ Q, x ∈ F i)) (f := w)
    linarith

-- Setting aside the answers that no check rejects.
private theorem prefixCost_eq_filter_add (F : ι → Finset α) (U : Finset α) (w : α → ℝ)
    (d : ι → ℕ) {l σ : List ι} (hl : l.Perm σ) :
    prefixCost F U w d l = prefixCost F (U.filter fun x ↦ ∃ i ∈ σ, x ∈ F i) w d l +
      ((σ.map d).sum : ℝ) * residual F U w σ.toFinset := by
  rw [prefixCost, prefixCost, ← sum_filter_add_sum_filter_not U (fun x ↦ ∃ i ∈ σ, x ∈ F i)]
  congr 1
  rw [residual, mul_sum]
  have hset : (U.filter fun x ↦ ∀ i ∈ σ.toFinset, x ∉ F i) =
      U.filter fun x ↦ ¬ ∃ i ∈ σ, x ∈ F i :=
    filter_congr fun x _ ↦ by simp
  rw [hset]
  refine sum_congr rfl fun x hx ↦ ?_
  have hnot : ∀ i ∈ l, x ∉ F i := fun i hi hxi ↦
    (mem_filter.mp hx).2 ⟨i, hl.subset hi, hxi⟩
  rw [elapsed_eq_sum F d x l hnot, nsmul_eq_mul, (hl.map d).sum_eq]

-- A greedy order stays greedy when the answers that no check rejects are set aside.
private theorem isGreedy_filter (F : ι → Finset α) (U : Finset α) (w : α → ℝ) (d : ι → ℕ)
    {g σ : List ι} (hg : g.Perm σ) (hgr : IsGreedy F U w d g) :
    IsGreedy F (U.filter fun x ↦ ∃ i ∈ σ, x ∈ F i) w d g := by
  intro pre j post hdec i hi
  have key : ∀ k ∈ g, residual F (U.filter fun x ↦ ∃ i ∈ σ, x ∈ F i) w pre.toFinset -
      residual F (U.filter fun x ↦ ∃ i ∈ σ, x ∈ F i) w (insert k pre.toFinset) =
        residual F U w pre.toFinset - residual F U w (insert k pre.toFinset) := by
    intro k hk
    rw [residual_sub_insert, residual_sub_insert]
    simp only [filter_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [mem_filter]
    constructor
    · intro h
      tauto
    · intro h
      have hxk : x ∈ F k := by tauto
      have : ∃ i ∈ σ, x ∈ F i := ⟨k, hg.subset hk, hxk⟩
      tauto
  have hjg : j ∈ g := by
    rw [hdec]
    simp
  have hig : i ∈ g := by
    rw [hdec]
    exact List.mem_append_right _ hi
  rw [key i hig, key j hjg]
  exact hgr pre j post hdec i hi

omit [DecidableEq ι] [DecidableEq α] in
-- Termwise comparison of two sums over a list.
private theorem list_sum_map_le {l : List ι} {f f' : ι → ℝ} (h : ∀ i ∈ l, f i ≤ f' i) :
    (l.map f).sum ≤ (l.map f').sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih fun i hi ↦ h i (List.mem_cons_of_mem _ hi))

-- The factor `4` when every answer is rejected by some check.
private theorem prefixCost_le_core (F : ι → Finset α) (U : Finset α) (w : α → ℝ)
    (d : ι → ℕ) {g σ : List ι} (hw : ∀ x ∈ U, 0 ≤ w x) (hcov : ∀ x ∈ U, ∃ i ∈ σ, x ∈ F i)
    (hg : g.Perm σ) (hgr : IsGreedy F U w d g) :
    prefixCost F U w d g ≤ 4 * prefixCost F U w d σ := by
  classical
  set n := g.length with hn
  -- The weight left before step `k`, the weight rejected at step `k`, its cost and its price.
  set R : ℕ → ℝ := fun k ↦ residual F U w (g.take k).toFinset with hR
  set X : ℕ → ℝ := fun k ↦ R k - R (k + 1) with hX
  set c : ℕ → ℝ := fun k ↦ if h : k < n then (d g[k] : ℝ) else 0 with hc
  set p : ℕ → ℝ := fun k ↦ c k * R k / X k with hp
  set rej : ℕ → ι → ℝ := fun k i ↦ R k - residual F U w (insert i (g.take k).toFinset)
    with hrej
  have hRnn : ∀ k, 0 ≤ R k := fun k ↦ residual_nonneg F hw _
  have htake : ∀ k, (hk : k < n) → (g.take (k + 1)).toFinset = insert g[k] (g.take k).toFinset := by
    intro k hk
    ext i
    simp only [List.mem_toFinset, mem_insert, List.take_add_one, List.getElem?_eq_getElem hk,
      Option.toList_some, List.mem_append, List.mem_singleton]
    tauto
  have hXnn : ∀ k, 0 ≤ X k := by
    intro k
    refine sub_nonneg.mpr (residual_anti F hw ?_)
    intro i hi
    simp only [List.mem_toFinset] at hi ⊢
    exact (List.take_prefix_take_left (Nat.le_succ k)).subset hi
  have hcnn : ∀ k, 0 ≤ c k := by
    intro k
    simp only [hc]
    split_ifs <;> positivity
  have hpnn : ∀ k, 0 ≤ p k := fun k ↦ div_nonneg (mul_nonneg (hcnn k) (hRnn k)) (hXnn k)
  have hdec : ∀ k, (hk : k < n) → g = g.take k ++ g[k] :: g.drop (k + 1) := by
    intro k hk
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  -- The greedy choice at step `k`.
  have hgreedy : ∀ k, (hk : k < n) → ∀ i ∈ g.drop k, rej k i * c k ≤ X k * d i := by
    intro k hk i hi
    have h := hgr (g.take k) g[k] (g.drop (k + 1)) (hdec k hk) i
      (by rwa [← List.drop_eq_getElem_cons hk])
    simp only [hrej, hX, hc, hk, ↓reduceDIte, hR, htake k hk]
    exact h
  have hrej_eq : ∀ k i, rej k i =
      ∑ x ∈ (U.filter fun x ↦ ∀ i' ∈ (g.take k).toFinset, x ∉ F i').filter (· ∈ F i), w x :=
    fun k i ↦ residual_sub_insert F U w _ i
  have hrej_nn : ∀ k i, 0 ≤ rej k i := by
    intro k i
    rw [hrej_eq]
    exact sum_nonneg fun x hx ↦ hw x (mem_filter.mp (mem_filter.mp hx).1).1
  have hrej_zero : ∀ k i, i ∈ g.take k → rej k i = 0 := by
    intro k i hi
    rw [hrej_eq]
    refine sum_eq_zero fun x hx ↦ ?_
    simp only [mem_filter] at hx
    exact absurd hx.2 (hx.1.2 i (List.mem_toFinset.mpr hi))
  have hmem_drop : ∀ k i, i ∈ σ → i ∉ g.take k → i ∈ g.drop k := by
    intro k i hi hi'
    have hig : i ∈ g := hg.symm.subset hi
    rw [← List.take_append_drop k g] at hig
    rcases List.mem_append.mp hig with h | h
    · exact absurd h hi'
    · exact h
  -- Each step charges its cost times the weight left, which is the weight rejected times the
  -- price.
  have hcR : ∀ k, k < n → c k * R k = X k * p k := by
    intro k hk
    by_cases hX0 : X k = 0
    · rw [hX0, zero_mul]
      by_cases hc0 : c k = 0
      · rw [hc0, zero_mul]
      by_contra hR0
      have hR0' : R k ≠ 0 := fun h ↦ hR0 (by rw [h, mul_zero])
      obtain ⟨x, hx, hwx⟩ := exists_ne_zero_of_sum_ne_zero hR0'
      have hxU : x ∈ U := (mem_filter.mp hx).1
      obtain ⟨i, hiσ, hxi⟩ := hcov x hxU
      have hid := hmem_drop k i hiσ fun h ↦ (mem_filter.mp hx).2 i (List.mem_toFinset.mpr h) hxi
      have h1 := hgreedy k hk i hid
      rw [hX0, zero_mul] at h1
      have h2 : w x ≤ rej k i := by
        rw [hrej_eq]
        exact single_le_sum (fun y hy ↦ hw y (mem_filter.mp (mem_filter.mp hy).1).1)
          (mem_filter.mpr ⟨hx, hxi⟩)
      have hcpos : 0 < c k := lt_of_le_of_ne (hcnn k) (Ne.symm hc0)
      have hwpos : 0 < w x := lt_of_le_of_ne (hw x hxU) (Ne.symm hwx)
      nlinarith
    · simp only [hp]
      field_simp
  -- The greedy cost as a sum over the steps.
  have hcost : prefixCost F U w d g = ∑ k ∈ range n, c k * R k := by
    have h : ∀ k ≤ n, prefixCost F U w d (g.take k) = ∑ m ∈ range k, c m * R m := by
      intro k
      induction k with
      | zero => intro _; simp [prefixCost, elapsed]
      | succ k ih =>
        intro hk
        have hk' : k < n := by omega
        rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some, prefix_snoc,
          ih hk'.le, sum_range_succ, nsmul_eq_mul]
        simp only [hc, hk', ↓reduceDIte, hR]
    rw [← h n le_rfl, hn, List.take_length]
  -- The times of the answers in the order `σ`.
  set T : α → ℕ := fun x ↦ elapsed F d x σ with hT
  set W : ℕ → ℝ := fun t ↦ ∑ x ∈ U.filter (fun x ↦ t < T x), w x with hW
  have hWnn : ∀ t, 0 ≤ W t := fun t ↦ sum_nonneg fun x hx ↦ hw x (mem_filter.mp hx).1
  -- The steps of price above `2 t` reject at most twice the weight of time above `t`.
  have hlayer : ∀ t : ℕ, ∑ k ∈ (range n).filter (fun k ↦ 2 * (t : ℝ) < p k), X k ≤ 2 * W t := by
    intro t
    by_cases hne : ((range n).filter (fun k ↦ 2 * (t : ℝ) < p k)).Nonempty
    · set k₀ := ((range n).filter (fun k ↦ 2 * (t : ℝ) < p k)).min' hne with hk₀
      have hk₀mem := min'_mem _ hne
      rw [← hk₀, mem_filter, mem_range] at hk₀mem
      obtain ⟨hk₀n, hpk⟩ := hk₀mem
      have h1 : ∑ k ∈ (range n).filter (fun k ↦ 2 * (t : ℝ) < p k), X k ≤
          ∑ k ∈ Ico k₀ n, X k := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ ↦ hXnn k
        intro k hk
        have hle : k₀ ≤ k := min'_le _ _ hk
        rw [mem_filter, mem_range] at hk
        exact mem_Ico.mpr ⟨hle, hk.1⟩
      have h2 : ∑ k ∈ Ico k₀ n, X k = R k₀ - R n := by
        rw [sum_Ico_eq_sum_range]
        have := sum_range_sub' (fun i ↦ R (k₀ + i)) (n - k₀)
        simp only [hX, add_assoc] at this ⊢
        rw [this, add_zero, Nat.add_sub_cancel' hk₀n.le]
      have ht0 : (0 : ℝ) ≤ 2 * t := by positivity
      have hXpos : 0 < X k₀ := by
        rcases eq_or_lt_of_le (hXnn k₀) with h | h
        · simp only [hp, ← h, div_zero] at hpk
          linarith
        · exact h
      have hcpos : 0 < c k₀ := by
        rcases eq_or_lt_of_le (hcnn k₀) with h | h
        · simp only [hp, ← h, zero_mul, zero_div] at hpk
          linarith
        · exact h
      -- The longest prefix of `σ` of cost at most `t`.
      set m₀ := Nat.findGreatest (fun m ↦ ((σ.take m).map d).sum ≤ t) σ.length with hm₀
      have hQcost : ((σ.take m₀).map d).sum ≤ t :=
        Nat.findGreatest_spec (m := 0) (P := fun m ↦ ((σ.take m).map d).sum ≤ t) (Nat.zero_le _)
          (by simp)
      have hQ : ∀ x ∈ U, T x ≤ t → ∃ i ∈ σ.take m₀, x ∈ F i := by
        intro x hx hTx
        obtain ⟨m, ⟨i, hi, hxi⟩, hm⟩ := exists_take_of_elapsed_le F d x σ t (hcov x hx) hTx
        have htk : σ.take (min m σ.length) = σ.take m := by
          rw [← List.take_take, List.take_length]
        have hle : min m σ.length ≤ m₀ :=
          Nat.le_findGreatest (P := fun m ↦ ((σ.take m).map d).sum ≤ t) (min_le_right _ _)
            (by rw [htk]; exact hm)
        refine ⟨i, ?_, hxi⟩
        rw [← htk] at hi
        exact (List.take_prefix_take_left hle).subset hi
      set Rem := U.filter fun x ↦ ∀ i' ∈ (g.take k₀).toFinset, x ∉ F i' with hRem
      have hRk : R k₀ = ∑ x ∈ Rem, w x := rfl
      have hwRem : ∀ x ∈ Rem, 0 ≤ w x := fun x hx ↦ hw x (mem_filter.mp hx).1
      have hA : ∑ x ∈ Rem.filter (fun x ↦ T x ≤ t), w x ≤ X k₀ / c k₀ * t := by
        calc ∑ x ∈ Rem.filter (fun x ↦ T x ≤ t), w x
            ≤ ∑ x ∈ Rem.filter (fun x ↦ ∃ i ∈ σ.take m₀, x ∈ F i), w x := by
              refine sum_le_sum_of_subset_of_nonneg ?_ fun x hx _ ↦ hwRem x (mem_filter.mp hx).1
              intro x hx
              rw [mem_filter] at hx ⊢
              exact ⟨hx.1, hQ x (mem_filter.mp hx.1).1 hx.2⟩
          _ ≤ ((σ.take m₀).map fun i ↦ ∑ x ∈ Rem.filter (· ∈ F i), w x).sum :=
              sum_filter_exists_le F hwRem _
          _ ≤ ((σ.take m₀).map fun i ↦ X k₀ / c k₀ * d i).sum := by
              refine list_sum_map_le fun i hi ↦ ?_
              have hiσ : i ∈ σ := (List.take_subset _ _) hi
              have hre : ∑ x ∈ Rem.filter (· ∈ F i), w x = rej k₀ i := (hrej_eq k₀ i).symm
              rw [hre]
              by_cases hit : i ∈ g.take k₀
              · rw [hrej_zero k₀ i hit]
                positivity
              · have h := hgreedy k₀ hk₀n i (hmem_drop k₀ i hiσ hit)
                rw [div_mul_eq_mul_div, le_div_iff₀ hcpos]
                linarith
          _ = X k₀ / c k₀ * ((σ.take m₀).map d).sum := by
              rw [List.sum_map_mul_left, Nat.cast_list_sum, List.map_map]
              rfl
          _ ≤ X k₀ / c k₀ * t := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact_mod_cast hQcost
      have hB : ∑ x ∈ Rem.filter (fun x ↦ ¬ T x ≤ t), w x ≤ W t := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun x hx _ ↦ hw x (mem_filter.mp hx).1
        intro x hx
        rw [mem_filter] at hx ⊢
        exact ⟨(mem_filter.mp hx.1).1, by omega⟩
      have hsplit := sum_filter_add_sum_filter_not Rem (fun x ↦ T x ≤ t) w
      have hhalf : X k₀ / c k₀ * t ≤ R k₀ / 2 := by
        have h := hpk
        simp only [hp] at h
        rw [lt_div_iff₀ hXpos] at h
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hcpos two_pos]
        nlinarith
      have hkey : R k₀ ≤ 2 * W t := by linarith
      have hRn := hRnn n
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
      linarith [hWnn t]
  -- Integrate the layer bound over `t`.
  set M := (σ.map d).sum + ∑ k ∈ range n, ⌈p k⌉₊ with hM
  have hcount : ∀ k ∈ range n,
      p k ≤ 2 * (((range M).filter (fun t : ℕ ↦ 2 * (t : ℝ) < p k)).card : ℝ) := by
    intro k hk
    have hceil : ⌈p k / 2⌉₊ ≤ M := by
      have h1 : ⌈p k / 2⌉₊ ≤ ⌈p k⌉₊ := Nat.ceil_mono (half_le_self (hpnn k))
      have h2 : ⌈p k⌉₊ ≤ ∑ k ∈ range n, ⌈p k⌉₊ :=
        single_le_sum (f := fun k ↦ ⌈p k⌉₊) (fun _ _ ↦ Nat.zero_le _) hk
      omega
    have hsub : range ⌈p k / 2⌉₊ ⊆ (range M).filter (fun t : ℕ ↦ 2 * (t : ℝ) < p k) := by
      intro t ht
      rw [mem_range] at ht
      rw [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      have := Nat.lt_ceil.mp ht
      linarith
    have hc1 := card_le_card hsub
    rw [card_range] at hc1
    have hc2 : p k / 2 ≤ (⌈p k / 2⌉₊ : ℝ) := Nat.le_ceil _
    have hc3 : (⌈p k / 2⌉₊ : ℝ) ≤ ((range M).filter (fun t : ℕ ↦ 2 * (t : ℝ) < p k)).card := by
      exact_mod_cast hc1
    linarith
  have hswap : ∑ k ∈ range n, X k *
      (((range M).filter (fun t : ℕ ↦ 2 * (t : ℝ) < p k)).card : ℝ) =
      ∑ t ∈ range M, ∑ k ∈ (range n).filter (fun k ↦ 2 * (t : ℝ) < p k), X k := by
    have hcard : ∀ k, (((range M).filter (fun t : ℕ ↦ 2 * (t : ℝ) < p k)).card : ℝ) =
        ∑ t ∈ range M, if 2 * (t : ℝ) < p k then (1 : ℝ) else 0 := by
      intro k
      rw [card_filter]
      push_cast
      rfl
    simp only [hcard, mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [sum_filter]
  have hTle : ∀ x, T x ≤ M := fun x ↦ (elapsed_le_sum F d x σ).trans (Nat.le_add_right _ _)
  have hTsum : ∑ t ∈ range M, W t = ∑ x ∈ U, (T x : ℝ) * w x := by
    simp only [hW, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 2
    have : (range M).filter (fun t ↦ t < T x) = range (T x) := by
      ext t
      simp only [mem_filter, mem_range]
      have := hTle x
      omega
    rw [this, card_range]
  calc prefixCost F U w d g = ∑ k ∈ range n, X k * p k := by
        rw [hcost]
        exact sum_congr rfl fun k hk ↦ hcR k (mem_range.mp hk)
    _ ≤ ∑ k ∈ range n, X k *
        (2 * (((range M).filter (fun t : ℕ ↦ 2 * (t : ℝ) < p k)).card : ℝ)) :=
        sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hcount k hk) (hXnn k)
    _ = 2 * ∑ t ∈ range M, ∑ k ∈ (range n).filter (fun k ↦ 2 * (t : ℝ) < p k), X k := by
        rw [← hswap, mul_sum]
        exact sum_congr rfl fun k _ ↦ by ring
    _ ≤ 2 * ∑ t ∈ range M, 2 * W t := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ ↦ hlayer t) (by norm_num)
    _ = 4 * ∑ x ∈ U, (T x : ℝ) * w x := by
        rw [← mul_sum, hTsum]
        ring
    _ = 4 * prefixCost F U w d σ := by
        simp only [prefixCost, nsmul_eq_mul, hT]

/-- **For nonnegative answer weights and nonnegative integer check costs, a greedy order costs at
most four times any rearrangement, also when the common cost of never-rejected answers is removed
from each cost before comparison.** Let $U$ be a finite set of answers with weights $w(x) \ge 0$,
let each check $j$ have the cost $d_j \in \mathbb N$ and reject the answers of the finite set $F_j$,
let $\sigma$ be a finite sequence of checks with total cost $D$, and let $S$ be the set of the
answers of $U$ that no check of $\sigma$ rejects. The cost of an order of these checks is $C =
\sum_{x \in U} w(x)\,T(x)$, with $T(x)$ the total cost of the checks run up to and including the
first one that rejects $x$, and $T(x) = D$ for $x \in S$. Write $w(S)=\sum_{x\in S}w(x)$. At each
step let $b_i$ be the total weight of answers still present that check $i$ rejects. For every
rearrangement $g$ of $\sigma$ that is greedy, meaning that each chosen $j$ satisfies $b_i d_j\le b_j
d_i$ for every remaining occurrence $i$:

1. $C(g) - w(S)\,D \le 4\,\bigl(C(\sigma) - w(S)\,D\bigr)$;
2. $C(g) \le 4\,C(\sigma)$.

Source: the factor $4$ for greedy min-sum set cover is due to U. Feige, L. Lovász and P. Tetali,
*Approximating min sum set cover*, Algorithmica 40(4) (2004), 219–234 (not read; unverified), for
unit costs, and K. Munagala, S. Babu, R. Motwani and J. Widom, *The Pipelined Set Cover Problem*,
ICDT 2005 (not read; unverified), for costs. Item 1 applies the factor to answers rejected by some
check; item 2 adds back the common cost. The formulation allows zero costs and repeated checks. -/
theorem prefixCost_le_of_isGreedy (F : ι → Finset α) (U : Finset α) (w : α → ℝ)
    (d : ι → ℕ) {g σ : List ι} (hw : ∀ x ∈ U, 0 ≤ w x) (hg : g.Perm σ)
    (hgr : IsGreedy F U w d g) :
    prefixCost F U w d g - ((σ.map d).sum : ℝ) * residual F U w σ.toFinset ≤
      4 * (prefixCost F U w d σ - ((σ.map d).sum : ℝ) * residual F U w σ.toFinset) ∧
    prefixCost F U w d g ≤ 4 * prefixCost F U w d σ := by
  have hcore := prefixCost_le_core F (U.filter fun x ↦ ∃ i ∈ σ, x ∈ F i) w d
    (fun x hx ↦ hw x (mem_filter.mp hx).1) (fun x hx ↦ (mem_filter.mp hx).2) hg
    (isGreedy_filter F U w d hg hgr)
  have e1 := prefixCost_eq_filter_add F U w d hg
  have e2 := prefixCost_eq_filter_add F U w d (List.Perm.refl σ)
  have hS : 0 ≤ ((σ.map d).sum : ℝ) * residual F U w σ.toFinset :=
    mul_nonneg (Nat.cast_nonneg _) (residual_nonneg F hw _)
  refine ⟨?_, ?_⟩
  · rw [e1, e2]
    linarith
  · rw [e1, e2]
    linarith

-- The greedy condition after a prefix `pre` already run.
private def GreedyAfter (F : ι → Finset α) (U : Finset α) (w : α → ℝ) (d : ι → ℕ)
    (pre l : List ι) : Prop :=
  ∀ pre' j post, l = pre' ++ j :: post → ∀ i ∈ j :: post,
    (residual F U w (pre ++ pre').toFinset - residual F U w (insert i (pre ++ pre').toFinset)) *
        d j ≤
      (residual F U w (pre ++ pre').toFinset - residual F U w (insert j (pre ++ pre').toFinset)) *
        d i

-- A greedy order is greedy after the empty prefix.
private theorem isGreedy_iff_greedyAfter (F : ι → Finset α) (U : Finset α) (w : α → ℝ)
    (d : ι → ℕ) (g : List ι) : IsGreedy F U w d g ↔ GreedyAfter F U w d [] g := by
  simp only [IsGreedy, GreedyAfter, List.nil_append]

-- The greedy condition on a list that starts with `j`.
private theorem greedyAfter_cons (F : ι → Finset α) (U : Finset α) (w : α → ℝ) (d : ι → ℕ)
    (pre : List ι) (j : ι) (post : List ι) :
    GreedyAfter F U w d pre (j :: post) ↔
      (∀ i ∈ j :: post,
        (residual F U w pre.toFinset - residual F U w (insert i pre.toFinset)) * d j ≤
          (residual F U w pre.toFinset - residual F U w (insert j pre.toFinset)) * d i) ∧
      GreedyAfter F U w d (pre ++ [j]) post := by
  constructor
  · intro h
    refine ⟨fun i hi ↦ by simpa using h [] j post rfl i hi, ?_⟩
    intro pre' j' post' hpost i hi
    have := h (j :: pre') j' post' (by rw [hpost]; rfl) i hi
    simpa [List.append_assoc] using this
  · rintro ⟨h1, h2⟩ pre' j' post' hdec i hi
    rcases pre' with _ | ⟨a, pre''⟩
    · simp only [List.nil_append, List.cons.injEq] at hdec
      obtain ⟨rfl, rfl⟩ := hdec
      simpa using h1 i hi
    · simp only [List.cons_append, List.cons.injEq] at hdec
      obtain ⟨rfl, hpost⟩ := hdec
      have := h2 pre'' j' post' hpost i hi
      simpa [List.append_assoc] using this

-- Nothing is required on the empty list.
private theorem greedyAfter_nil (F : ι → Finset α) (U : Finset α) (w : α → ℝ) (d : ι → ℕ)
    (pre : List ι) : GreedyAfter F U w d pre [] := by
  intro pre' j post h
  simp at h

-- Once no weight is left, every order of the remaining checks is greedy.
private theorem greedyAfter_of_residual_eq_zero (F : ι → Finset α) {U : Finset α} {w : α → ℝ}
    (d : ι → ℕ) (hw : ∀ x ∈ U, 0 ≤ w x) {pre : List ι}
    (h0 : residual F U w pre.toFinset = 0) (l : List ι) : GreedyAfter F U w d pre l := by
  intro pre' j post _ i _
  have hz : ∀ S : Finset ι, pre.toFinset ⊆ S → residual F U w S = 0 := fun S hS ↦
    le_antisymm (h0 ▸ residual_anti F hw hS) (residual_nonneg F hw S)
  have hsub : pre.toFinset ⊆ (pre ++ pre').toFinset := by
    intro k hk
    simp only [List.mem_toFinset, List.mem_append] at hk ⊢
    exact Or.inl hk
  rw [hz _ hsub, hz _ (hsub.trans (subset_insert _ _)), hz _ (hsub.trans (subset_insert _ _))]
  simp

omit [DecidableEq ι] in
-- The time of an answer after a block of checks that do not reject it.
private theorem elapsed_append (F : ι → Finset α) (d : ι → ℕ) (x : α) (l l' : List ι)
    (h : ∀ i ∈ l, x ∉ F i) : elapsed F d x (l ++ l') = (l.map d).sum + elapsed F d x l' := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.cons_append, elapsed, h j (List.mem_cons_self ..), ite_false,
      ih fun i hi ↦ h i (List.mem_cons_of_mem _ hi), List.map_cons, List.sum_cons, add_assoc]

/-- **Checks of the example with copies.** On the two answers true and false, the check $0$ rejects
the answer false and every check $j \ge 1$ rejects the answer true.

Source: introduced here. -/
def copyChecks (j : ℕ) : Finset Bool := if j = 0 then {false} else {true}

/-- **Weights of the example with copies.** On the two answers true and false, the weight of true is
$3/5$ and that of false is $2/5$.

Source: introduced here. -/
noncomputable def copyWeights (b : Bool) : ℝ := if b then 3 / 5 else 2 / 5

-- The weight left by a set of checks in the first example.
private theorem residual_copy (S : Finset ℕ) : residual copyChecks univ copyWeights S =
    (if ∀ i ∈ S, i = 0 then 3 / 5 else 0) + (if ∀ i ∈ S, i ≠ 0 then 2 / 5 else 0) := by
  have ht : ∀ i, true ∉ copyChecks i ↔ i = 0 := by
    intro i
    by_cases h : i = 0 <;> simp [copyChecks, h]
  have hf : ∀ i, false ∉ copyChecks i ↔ i ≠ 0 := by
    intro i
    by_cases h : i = 0 <;> simp [copyChecks, h]
  rw [residual, sum_filter, Fintype.sum_bool]
  simp only [ht, hf, copyWeights, ite_true, Bool.false_eq_true, ite_false]

-- The cost of an order in the first example.
private theorem prefixCost_copy (l : List ℕ) :
    prefixCost copyChecks univ copyWeights (fun _ ↦ 1) l =
      elapsed copyChecks (fun _ ↦ 1) true l * (3 / 5) +
        elapsed copyChecks (fun _ ↦ 1) false l * (2 / 5) := by
  simp [prefixCost, copyWeights, nsmul_eq_mul]

omit [DecidableEq ι] in
-- With unit costs, a nonempty order takes time at least `1`.
private theorem one_le_elapsed (F : ι → Finset α) (x : α) {l : List ι} (hl : l ≠ []) :
    1 ≤ elapsed F (fun _ ↦ 1) x l := by
  rcases l with _ | ⟨j, l⟩
  · exact absurd rfl hl
  · simp only [elapsed]
    omega

-- The weight a check rejects among all the answers in the first example.
private theorem rate_copy (j : ℕ) :
    residual copyChecks univ copyWeights ∅ - residual copyChecks univ copyWeights {j} =
      if j = 0 then 2 / 5 else 3 / 5 := by
  rw [residual_copy, residual_copy]
  by_cases h : j = 0 <;> simp [h]

/-- **Ordering checks by the weight they reject among all the answers can cost arbitrarily more
than the best order.** Let $n \ge 1$, let the answers be $a$ of weight $3/5$ and $b$ of weight
$2/5$, and let the checks $1, \dots, n$ reject $a$ and the check $0$ reject $b$, all of cost $1$.
The cost of an order is $\frac35\,T(a) + \frac25\,T(b)$, with $T(x)$ the number of checks run up to
and including the first one that rejects $x$. Then:

1. in the order $1, \dots, n, 0$ the weights rejected among all the answers are nonincreasing;
2. this order costs $1 + 2n/5$;
3. the order $1, 0, 2, \dots, n$ is a greedy order of the same checks and costs $7/5$;
4. every order of these checks costs at least $7/5$.

Source: derived here. -/
theorem prefixCost_copies {n : ℕ} (hn : 1 ≤ n) :
    ((List.range' 1 n ++ [0]).Pairwise fun i j ↦
      residual copyChecks univ copyWeights ∅ - residual copyChecks univ copyWeights {j} ≤
        residual copyChecks univ copyWeights ∅ - residual copyChecks univ copyWeights {i}) ∧
    prefixCost copyChecks univ copyWeights (fun _ ↦ 1) (List.range' 1 n ++ [0]) = 1 + 2 * n / 5 ∧
    ((1 :: 0 :: List.range' 2 (n - 1)).Perm (List.range' 1 n ++ [0]) ∧
      IsGreedy copyChecks univ copyWeights (fun _ ↦ 1) (1 :: 0 :: List.range' 2 (n - 1)) ∧
      prefixCost copyChecks univ copyWeights (fun _ ↦ 1) (1 :: 0 :: List.range' 2 (n - 1)) =
        7 / 5) ∧
    ∀ l : List ℕ, l.Perm (List.range' 1 n ++ [0]) →
      7 / 5 ≤ prefixCost copyChecks univ copyWeights (fun _ ↦ 1) l := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsplit : List.range' 1 (m + 1) = 1 :: List.range' 2 m := List.range'_succ
  have hm : m + 1 - 1 = m := by omega
  rw [hm]
  have hnz : ∀ i ∈ List.range' 1 (m + 1), i ≠ 0 := by
    intro i hi
    have := List.mem_range'_1.mp hi
    omega
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- The weights rejected among all the answers do not increase.
    refine List.pairwise_append.mpr ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · refine (List.nodup_range' (s := 1) (n := m + 1)).imp_of_mem fun ha _ _ ↦ ?_
      rw [rate_copy, rate_copy, ite_eq_right (hnz _ ha)]
      split_ifs <;> norm_num
    · intro a ha b _
      rw [rate_copy, rate_copy, ite_eq_right (hnz _ ha)]
      split_ifs <;> norm_num
  · -- The cost of the order by the weights rejected among all the answers.
    rw [prefixCost_copy, hsplit, List.cons_append]
    have h1 : elapsed copyChecks (fun _ ↦ 1) true (1 :: (List.range' 2 m ++ [0])) = 1 := by
      simp [elapsed, copyChecks]
    have h2 : elapsed copyChecks (fun _ ↦ 1) false (1 :: (List.range' 2 m ++ [0])) =
        m + 2 := by
      rw [← List.cons_append, ← hsplit, elapsed_append _ _ _ _ _ fun i hi ↦ by
        simp [copyChecks, hnz i hi]]
      simp [elapsed, copyChecks, List.map_const']
    rw [h1, h2]
    push_cast
    ring
  · -- The greedy order is a rearrangement of the same checks.
    rw [hsplit, List.cons_append]
    exact List.Perm.cons _ (List.perm_append_singleton _ _).symm
  · -- The order `1, 0, 2, …, n` is greedy.
    rw [isGreedy_iff_greedyAfter, greedyAfter_cons, greedyAfter_cons]
    refine ⟨fun i _ ↦ ?_, fun i _ ↦ ?_, greedyAfter_of_residual_eq_zero _ _
      (fun _ _ ↦ by unfold copyWeights; split_ifs <;> norm_num) ?_ _⟩
    · simp only [List.toFinset_nil, insert_empty_eq, Nat.cast_one, mul_one]
      rw [rate_copy, rate_copy, ite_eq_right one_ne_zero]
      split_ifs <;> norm_num
    · simp only [List.nil_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Nat.cast_one, mul_one, residual_copy]
      by_cases hi : i = 0
      · simp [hi]
      · simp [hi]
        norm_num
    · rw [residual_copy]
      simp
  · -- The greedy order costs `7/5`.
    rw [prefixCost_copy]
    simp [elapsed, copyChecks]
    norm_num
  · -- Every order costs at least `7/5`.
    intro l hl
    have hmem : ∀ i, i ∈ l ↔ i = 0 ∨ i ∈ List.range' 1 (m + 1) := by
      intro i
      rw [hl.mem_iff]
      simp [or_comm]
    rw [prefixCost_copy]
    rcases l with _ | ⟨j, rest⟩
    · simpa using (hmem 0).mpr (Or.inl rfl)
    by_cases hj : j = 0
    · subst hj
      have h1 : 1 ∈ rest := by
        have := (hmem 1).mpr (Or.inr (List.mem_range'_1.mpr ⟨le_rfl, by omega⟩))
        simpa using this
      have hrest : rest ≠ [] := List.ne_nil_of_mem h1
      have he := one_le_elapsed copyChecks true hrest
      have heT : elapsed copyChecks (fun _ ↦ 1) true (0 :: rest) =
          1 + elapsed copyChecks (fun _ ↦ 1) true rest := by
        simp [elapsed, copyChecks]
      have heF : elapsed copyChecks (fun _ ↦ 1) false (0 :: rest) = 1 := by
        simp [elapsed, copyChecks]
      rw [heT, heF]
      have : (1 : ℝ) ≤ elapsed copyChecks (fun _ ↦ 1) true rest := by exact_mod_cast he
      push_cast
      nlinarith
    · have h0 : 0 ∈ rest := by
        have := (hmem 0).mpr (Or.inl rfl)
        rcases List.mem_cons.mp this with h | h
        · exact absurd h.symm hj
        · exact h
      have hrest : rest ≠ [] := List.ne_nil_of_mem h0
      have he := one_le_elapsed copyChecks false hrest
      have heT : elapsed copyChecks (fun _ ↦ 1) true (j :: rest) = 1 := by
        simp [elapsed, copyChecks, hj]
      have heF : elapsed copyChecks (fun _ ↦ 1) false (j :: rest) =
          1 + elapsed copyChecks (fun _ ↦ 1) false rest := by
        simp [elapsed, copyChecks, hj]
      rw [heT, heF]
      have : (1 : ℝ) ≤ elapsed copyChecks (fun _ ↦ 1) false rest := by exact_mod_cast he
      push_cast
      nlinarith

/-- **Checks of the example with five answers.** On the answers $0, \dots, 4$, the checks $0, 1, 2,
3$ reject the sets $\{1, 3, 4\}$, $\{3\}$, $\{0, 2\}$ and $\{0, 1, 3\}$.

Source: introduced here. -/
def fiveChecks : Fin 4 → Finset (Fin 5) := ![{1, 3, 4}, {3}, {0, 2}, {0, 1, 3}]

/-- **Weights of the example with five answers.** The answers $0, 1, 2, 3, 4$ have the weights $3,
1, 3, 3, 2$.

Source: introduced here. -/
noncomputable def fiveWeights : Fin 5 → ℝ := ![3, 1, 3, 3, 2]

/-- **A greedy order of checks is not always the best.** Let the answers $0, 1, 2, 3, 4$ have the
weights $3, 1, 3, 3, 2$, and let the checks $0, 1, 2, 3$ have cost $1$ and reject the sets
$\{1, 3, 4\}$, $\{3\}$, $\{0, 2\}$ and $\{0, 1, 3\}$. The cost of an order is $\sum_x w(x)\,T(x)$,
with $T(x)$ the number of checks run up to and including the first one that rejects $x$. An order
is greedy if every check rejects the largest weight among the answers that passed the earlier
checks. Then:

1. the order $3, 2, 0, 1$ is greedy, and it is the only greedy order of these checks;
2. it costs $19$;
3. the order $0, 2, 1, 3$ costs $18$.

Source: nonoptimality of greedy is known for unit costs: U. Feige, L. Lovász and P. Tetali,
*Approximating min sum set cover*, Algorithmica 40(4) (2004), 219–234 (not read; unverified).
Derived here: the unique greedy order and both costs for these five answers. -/
theorem prefixCost_fiveChecks :
    (IsGreedy fiveChecks univ fiveWeights (fun _ ↦ 1) [3, 2, 0, 1] ∧
      ∀ g : List (Fin 4), g.Perm [0, 1, 2, 3] →
        IsGreedy fiveChecks univ fiveWeights (fun _ ↦ 1) g → g = [3, 2, 0, 1]) ∧
    prefixCost fiveChecks univ fiveWeights (fun _ ↦ 1) [3, 2, 0, 1] = 19 ∧
    prefixCost fiveChecks univ fiveWeights (fun _ ↦ 1) [0, 2, 1, 3] = 18 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [isGreedy_iff_greedyAfter]
    simp only [greedyAfter_cons, greedyAfter_nil, List.forall_mem_cons, and_true]
    norm_num [residual, Fin.sum_univ_five, sum_filter, fiveChecks, fiveWeights]
  · intro g hperm hgr
    have hlen : g.length = 4 := hperm.length_eq
    match g, hlen, hperm, hgr with
    | [a, b, c, e], _, hperm, hgr =>
      rw [isGreedy_iff_greedyAfter, greedyAfter_cons, greedyAfter_cons, greedyAfter_cons] at hgr
      obtain ⟨h1, h2, h3, -⟩ := hgr
      have hm : ∀ i : Fin 4, i ∈ [a, b, c, e] := fun i ↦ hperm.symm.subset (by fin_cases i <;> simp)
      -- The first check must be `3`.
      have ha : a = 3 := by
        have h := h1 3 (hm 3)
        fin_cases a <;> first
          | rfl
          | norm_num [residual, Fin.sum_univ_five, sum_filter, fiveChecks, fiveWeights] at h
      subst ha
      -- The second check must be `2`.
      have hb : b = 2 := by
        have hmem : (2 : Fin 4) ∈ b :: [c, e] := by
          have := hm 2
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at this ⊢
          rcases this with h | h
          · exact absurd h (by decide)
          · exact h
        have h := h2 2 hmem
        fin_cases b <;> first
          | rfl
          | norm_num [residual, Fin.sum_univ_five, sum_filter, fiveChecks, fiveWeights] at h
      subst hb
      -- The third check must be `0`.
      have hc : c = 0 := by
        have hmem : (0 : Fin 4) ∈ c :: [e] := by
          have := hm 0
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at this ⊢
          rcases this with h | h | h
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact h
        have h := h3 0 hmem
        fin_cases c <;> first
          | rfl
          | norm_num [residual, Fin.sum_univ_five, sum_filter, fiveChecks, fiveWeights] at h
      subst hc
      have he := hm 1
      fin_cases e <;> simp_all
  · simp [prefixCost, Fin.sum_univ_five, elapsed, fiveChecks, fiveWeights]
    norm_num
  · simp [prefixCost, Fin.sum_univ_five, elapsed, fiveChecks, fiveWeights]
    norm_num

end Cslib.Algorithms.Lean.MinSumSetCoverGreedy
