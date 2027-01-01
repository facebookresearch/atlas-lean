/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.LimitedDiscrepancySearch
import CSLibExt.Algorithms.Lean.Online.ListUpdate
import MathlibExt.Data.List.PairwiseIdxOf
import MathlibExt.Data.Nat.BitEncodingLaws
import MathlibExt.Probability.IndianBuffet
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-!
# How many leaves depth-first and improved limited discrepancy search visit up to a given leaf

A heuristic prefers one child at every inner node of the complete binary tree of depth $d$, and a
leaf is the word $w \in \{0, 1\}^d$ of its choices, with $w_j = 1$ (a discrepancy) when the path to
it takes the child the heuristic does not prefer at the level $j$. For every $d$, including $d = 0$
with its single leaf, and every leaf $w$, depth-first search with the preferred child first visits
exactly $1 + \sum_j w_j 2^{d-1-j}$ leaves up to and including $w$: the binary number with the
digits $w_0 w_1 \dots w_{d-1}$, plus one. Improved limited discrepancy search visits the leaves with
$0, 1, \dots, d$ discrepancies in turn, each group in depth-first order with the preferred child
first; for every leaf $w$ with $k$ discrepancies it visits at least $\sum_{j<k} \binom{d}{j} + 1$
and at most $\sum_{j \le k} \binom{d}{j}$ leaves up to and including $w$ (an empty sum is $0$).
For every $k \le d$ the upper bound is attained at the leaf with discrepancies at the first $k$
levels, and the lower bound at the leaf with discrepancies at the last $k$ levels.

* `idxOf_dfsOrder`: for every depth $d$ and leaf $w$, depth-first search visits exactly
  $1 + \sum_j w_j 2^{d-1-j}$ leaves up to and including $w$.
* `idxOf_ildsOrder_bounds`: for every depth $d$ and leaf $w$ with $k$ discrepancies, improved
  limited discrepancy search visits at least $\sum_{j<k} \binom{d}{j} + 1$ and at most
  $\sum_{j \le k} \binom{d}{j}$ leaves up to and including $w$.
* `idxOf_ildsOrder_attained`: for $k \le d$, improved limited discrepancy search, each group in
  depth-first order with the preferred child first, visits exactly $\sum_{j \le k} \binom{d}{j}$
  leaves up to and including the leaf with discrepancies at the first $k$ levels, and exactly
  $\sum_{j<k} \binom{d}{j} + 1$ up to and including the leaf with discrepancies at the last $k$
  levels.

The orders are `dfsOrder` and `ildsOrder` of the module on limited discrepancy search, and the
number of discrepancies of a leaf is its `discrepancies`.

**Reading.** At depth $30$, depth-first search visits $805306369$ leaves up to the leaf with
discrepancies at the first two levels, and improved limited discrepancy search $466$; up to the
leaf with discrepancies at the last two levels, they visit $4$ and $32$ leaves (tests).

## References

* W. D. Harvey and M. L. Ginsberg, *Limited Discrepancy Search*, Proceedings of the
  14th International Joint Conference on Artificial Intelligence (IJCAI 1995).
* R. E. Korf, *Improved Limited Discrepancy Search*, Proceedings of the
  13th National Conference on Artificial Intelligence (AAAI 1996).
-/

@[expose] public section

open Finset Cslib.Scheduling.SingleMachine

namespace Cslib.Planning.LimitedDiscrepancy

/-! ### Places in depth-first order -/

-- The empty word is the binary number 0.
private theorem ofBitsBE_nil : Nat.ofBitsBE [] = 0 := rfl

-- The binary number of a leaf from its first digit and the others.
private theorem ofBitsBE_ofFn_cons {d : ℕ} (x : Bool) (t : Fin d → Bool) :
    Nat.ofBitsBE (List.ofFn (Fin.cons x t : Fin (d + 1) → Bool)) =
      (if x then 2 ^ d else 0) + Nat.ofBitsBE (List.ofFn t) := by
  rw [List.ofFn_succ, Fin.cons_zero, Nat.ofBitsBE_cons, List.length_ofFn]
  simp only [Fin.cons_succ]
  cases x <;> simp

-- The binary number of a leaf as a sum of powers of two, the root level most significant.
private theorem ofBitsBE_ofFn_eq_sum : ∀ {d : ℕ} (w : Fin d → Bool),
    Nat.ofBitsBE (List.ofFn w) = ∑ j : Fin d, if w j then 2 ^ (d - 1 - j) else 0
  | 0, w => by simp [ofBitsBE_nil]
  | d + 1, w => by
    obtain ⟨x, t, rfl⟩ : ∃ x t, w = (Fin.cons x t : Fin (d + 1) → Bool) :=
      ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    rw [ofBitsBE_ofFn_cons, ofBitsBE_ofFn_eq_sum t, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [show d + 1 - 1 - ((j : ℕ) + 1) = d - 1 - j by omega]

-- The number of discrepancies of a leaf from its first digit and the others.
private theorem discrepancies_cons {d : ℕ} (x : Bool) (t : Fin d → Bool) :
    discrepancies (Fin.cons x t : Fin (d + 1) → Bool) = (if x then 1 else 0) + discrepancies t := by
  simp only [discrepancies, BooleanCube.hammingWeight]
  rw [Fin.card_filter_univ_succ']
  simp

-- An injective relabelling of the leaves keeps their places.
private theorem idxOf_map_cons {d : ℕ} {f : (Fin d → Bool) → Fin (d + 1) → Bool}
    (hf : Function.Injective f) (L : List (Fin d → Bool)) (a : Fin d → Bool) :
    (L.map f).idxOf (f a) = L.idxOf a := by
  induction L with
  | nil => simp
  | cons b L ih =>
    by_cases h : b = a
    · subst h
      simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (hf.ne h), List.idxOf_cons_ne _ h, ih]

-- The place of a leaf in the depth-first order is its binary number.
private theorem idxOf_dfsOrder_eq : ∀ {d : ℕ} (w : Fin d → Bool),
    (dfsOrder d).idxOf w = Nat.ofBitsBE (List.ofFn w)
  | 0, w => by
    have h := List.idxOf_lt_length_of_mem ((expectedLeaves_dfsOrder 0 0).1.2 w)
    rw [(Complexity.SeededDecisionSimulation.seeds_spec 0).2.2, pow_zero] at h
    rw [List.ofFn_zero, ofBitsBE_nil]
    omega
  | d + 1, w => by
    obtain ⟨x, t, rfl⟩ : ∃ x t, w = (Fin.cons x t : Fin (d + 1) → Bool) :=
      ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    have hmem : t ∈ dfsOrder d := (expectedLeaves_dfsOrder 0 d).1.2 t
    rw [show dfsOrder (d + 1) = (dfsOrder d).map (Fin.cons false) ++
      (dfsOrder d).map (Fin.cons true) from rfl, ofBitsBE_ofFn_cons, ← idxOf_dfsOrder_eq t]
    cases x with
    | false =>
      rw [List.idxOf_append_of_mem (List.mem_map_of_mem hmem),
        idxOf_map_cons (Fin.cons_right_injective (α := fun _ => Bool) false)]
      simp
    | true =>
      have hnot : (Fin.cons true t : Fin (d + 1) → Bool) ∉ (dfsOrder d).map (Fin.cons false) := by
        intro h
        obtain ⟨v, -, hv⟩ := List.mem_map.1 h
        have := congrFun hv 0
        simp at this
      rw [List.idxOf_append_of_notMem hnot, List.length_map,
        (Complexity.SeededDecisionSimulation.seeds_spec d).2.2,
        idxOf_map_cons (Fin.cons_right_injective (α := fun _ => Bool) true)]
      simp

/-- **For every depth $d$ and every leaf $w$, depth-first search with the preferred child first
visits exactly $1 + \sum_j w_j 2^{d-1-j}$ leaves up to and including $w$: the binary number with the
digits $w$, plus one.** Let $d$ be a natural number and $w \in \{0, 1\}^d$ a leaf of the complete
binary tree of depth $d$, with $w_j = 1$ when the path to it takes the child that the heuristic does
not prefer at the level $j$. Then depth-first search with the preferred child first visits exactly
$1 + \sum_{j<d} w_j 2^{d-1-j}$ leaves up to and including $w$.

Source: derived here. -/
theorem idxOf_dfsOrder {d : ℕ} (w : Fin d → Bool) :
    (dfsOrder d).idxOf w + 1 = 1 + ∑ j : Fin d, if w j then 2 ^ (d - 1 - j) else 0 := by
  rw [idxOf_dfsOrder_eq, ofBitsBE_ofFn_eq_sum, add_comm]


/-! ### Places in improved limited discrepancy search -/

-- The depth-first order lists the leaves by increasing binary number.
private theorem pairwise_dfsOrder (d : ℕ) :
    (dfsOrder d).Pairwise fun v v' => Nat.ofBitsBE (List.ofFn v) < Nat.ofBitsBE (List.ofFn v') := by
  have hs := (expectedLeaves_dfsOrder 0 d).1
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [← idxOf_dfsOrder_eq, ← idxOf_dfsOrder_eq, hs.1.idxOf_getElem, hs.1.idxOf_getElem]
  exact hij

-- Two leaves with the same binary number are equal.
private theorem ofBitsBE_ofFn_injective {d : ℕ} :
    Function.Injective fun w : Fin d → Bool => Nat.ofBitsBE (List.ofFn w) := by
  intro v v' h
  simp only at h
  rw [← idxOf_dfsOrder_eq, ← idxOf_dfsOrder_eq] at h
  exact (List.idxOf_inj ((expectedLeaves_dfsOrder 0 d).1.2 v)).1 h

-- The group of the leaves with `k` discrepancies holds all of them.
private theorem toFinset_group (d k : ℕ) :
    ((dfsOrder d).filter fun b => decide (discrepancies b = k)).toFinset =
      ({v | discrepancies v = k} : Finset (Fin d → Bool)) := by
  ext v
  simp [(expectedLeaves_dfsOrder 0 d).1.2 v]

-- The group of the leaves with `k` discrepancies has `C(d, k)` entries.
private theorem length_group (d k : ℕ) :
    ((dfsOrder d).filter fun b => decide (discrepancies b = k)).length = d.choose k := by
  rw [← List.toFinset_card_of_nodup ((expectedLeaves_dfsOrder 0 d).1.1.filter _), toFinset_group]
  exact MathlibExt.Probability.IndianBuffet.card_filter_onesCount_eq k

-- The groups of the leaves with fewer than `k` discrepancies have `∑_{j<k} C(d, j)` entries.
private theorem length_flatMap_groups (d : ℕ) : ∀ k : ℕ,
    ((List.range k).flatMap fun j =>
      (dfsOrder d).filter fun b => decide (discrepancies b = j)).length = ∑ j ∈ range k, d.choose j
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_groups d k,
      sum_range_succ]
    simp [length_group]

-- The place of a leaf in improved limited discrepancy search: the leaves with fewer discrepancies,
-- then those with as many and a smaller binary number.
private theorem idxOf_ildsOrder_eq {d : ℕ} (w : Fin d → Bool) :
    (ildsOrder d).idxOf w = ∑ j ∈ range (discrepancies w), d.choose j +
      #{v : Fin d → Bool | discrepancies v = discrepancies w ∧
        Nat.ofBitsBE (List.ofFn v) < Nat.ofBitsBE (List.ofFn w)} := by
  set k := discrepancies w with hk
  have hkd : k ≤ d := (card_filter_le _ _).trans (by simp)
  set G : ℕ → List (Fin d → Bool) := fun j =>
    (dfsOrder d).filter fun b => decide (discrepancies b = j)
  have hsplit : ildsOrder d = (List.range k).flatMap G ++ (G k ++
      ((List.range (d - k)).map (k + 1 + ·)).flatMap G) := by
    rw [ildsOrder, show d + 1 = k + (d - k + 1) by omega, List.range_add, List.flatMap_append,
      List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.map_map]
    congr 3
    congr 1
    funext j
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    omega
  have hwG : w ∈ G k := List.mem_filter.2 ⟨(expectedLeaves_dfsOrder 0 d).1.2 w, by simp [hk]⟩
  have hwA : w ∉ (List.range k).flatMap G := by
    intro h
    obtain ⟨j, hj, hwj⟩ := List.mem_flatMap.1 h
    have := (List.mem_filter.1 hwj).2
    simp only [decide_eq_true_eq] at this
    simp only [List.mem_range] at hj
    omega
  rw [hsplit, List.idxOf_append_of_notMem hwA, List.idxOf_append_of_mem hwG, length_flatMap_groups]
  congr 1
  rw [← Cslib.Algorithms.Lean.Online.ListUpdate.card_before
    ((expectedLeaves_dfsOrder 0 d).1.1.filter _) hwG, toFinset_group]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and]
  refine and_congr_right fun hv => ?_
  have hvG : v ∈ G k := List.mem_filter.2 ⟨(expectedLeaves_dfsOrder 0 d).1.2 v, by simp [hv]⟩
  exact List.Pairwise.idxOf_lt_iff ((pairwise_dfsOrder d).filter _) hvG hwG

/-- **For every depth $d$ and every leaf $w$ with $k$ discrepancies, improved limited discrepancy
search visits at least $\sum_{j<k} \binom{d}{j} + 1$ and at most $\sum_{j \le k} \binom{d}{j}$
leaves up to and including $w$.** Let $d$ be a natural number and $w \in \{0, 1\}^d$ a leaf of the
complete binary tree of depth $d$ whose path takes the child that the heuristic does not prefer at
exactly $k$ levels. Improved limited discrepancy search visits the leaves with $0, 1, \dots, d$
discrepancies in turn, each group in depth-first order with the preferred child first. Then it
visits at least
$\sum_{j<k} \binom{d}{j} + 1$ and at most $\sum_{j \le k} \binom{d}{j}$ leaves up to and including
$w$; for $k = 0$ the lower bound is $1$.

Source: derived here. Discrepancies and limited discrepancy search are those of W. D. Harvey and
M. L. Ginsberg, *Limited Discrepancy Search*, Proceedings of the 14th International Joint Conference
on Artificial Intelligence (IJCAI 1995); the passes by increasing number of discrepancies are those
of R. E. Korf, *Improved Limited Discrepancy Search*, Proceedings of the 13th National Conference on
Artificial Intelligence (AAAI 1996). -/
theorem idxOf_ildsOrder_bounds {d : ℕ} (w : Fin d → Bool) :
    ∑ j ∈ range (discrepancies w), d.choose j + 1 ≤ (ildsOrder d).idxOf w + 1 ∧
      (ildsOrder d).idxOf w + 1 ≤ ∑ j ∈ range (discrepancies w + 1), d.choose j := by
  rw [idxOf_ildsOrder_eq, sum_range_succ]
  refine ⟨by omega, ?_⟩
  have hsub : ({v | discrepancies v = discrepancies w ∧
      Nat.ofBitsBE (List.ofFn v) < Nat.ofBitsBE (List.ofFn w)} : Finset (Fin d → Bool)) ⊆
      ({v | discrepancies v = discrepancies w} : Finset _).erase w := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    exact mem_erase.2 ⟨fun h => by rw [h] at hv; exact lt_irrefl _ hv.2, by simpa using hv.1⟩
  have hcard := card_le_card hsub
  rw [card_erase_of_mem (by simp)] at hcard
  have hC : #({v | discrepancies v = discrepancies w} : Finset (Fin d → Bool)) =
      d.choose (discrepancies w) :=
    MathlibExt.Probability.IndianBuffet.card_filter_onesCount_eq _
  have hpos : 1 ≤ d.choose (discrepancies w) :=
    Nat.choose_pos ((card_filter_le _ _).trans (by simp))
  omega

/-! ### The extreme leaves of a group -/

-- A leaf with `k` discrepancies has a binary number at least `2 ^ k - 1`.
private theorem two_pow_le_ofBitsBE_ofFn : ∀ {d : ℕ} (v : Fin d → Bool),
    2 ^ discrepancies v ≤ Nat.ofBitsBE (List.ofFn v) + 1
  | 0, v => by simp [ofBitsBE_nil, discrepancies, BooleanCube.hammingWeight]
  | d + 1, v => by
    obtain ⟨x, t, rfl⟩ : ∃ x t, v = (Fin.cons x t : Fin (d + 1) → Bool) :=
      ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    have ih := two_pow_le_ofBitsBE_ofFn t
    have hle : 2 ^ discrepancies t ≤ 2 ^ d :=
      Nat.pow_le_pow_right (by norm_num) ((card_filter_le _ _).trans (by simp))
    rw [discrepancies_cons, ofBitsBE_ofFn_cons]
    cases x <;> simp [pow_add] <;> omega

-- A leaf with `k` discrepancies has a binary number at most `2 ^ d - 2 ^ (d - k)`.
private theorem ofBitsBE_ofFn_add_two_pow_le : ∀ {d : ℕ} (v : Fin d → Bool),
    Nat.ofBitsBE (List.ofFn v) + 2 ^ (d - discrepancies v) ≤ 2 ^ d
  | 0, v => by simp [ofBitsBE_nil]
  | d + 1, v => by
    obtain ⟨x, t, rfl⟩ : ∃ x t, v = (Fin.cons x t : Fin (d + 1) → Bool) :=
      ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    have ih := ofBitsBE_ofFn_add_two_pow_le t
    have hm : discrepancies t ≤ d := (card_filter_le _ _).trans (by simp)
    have hle : 2 ^ (d - discrepancies t) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [discrepancies_cons, ofBitsBE_ofFn_cons]
    cases x
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [show d + 1 - discrepancies t = d - discrepancies t + 1 by omega, pow_succ, pow_succ]
      omega
    · simp only [↓reduceIte]
      rw [show d + 1 - (1 + discrepancies t) = d - discrepancies t by omega, pow_succ]
      omega

-- The leaf that goes against the heuristic at the last `k` levels: `k` discrepancies and the
-- binary number `2 ^ k - 1`.
private theorem lastLevels_spec : ∀ {d k : ℕ}, k ≤ d →
    discrepancies (fun j : Fin d => decide (d - k ≤ (j : ℕ))) = k ∧
      Nat.ofBitsBE (List.ofFn fun j : Fin d => decide (d - k ≤ (j : ℕ))) + 1 = 2 ^ k
  | 0, k, hk => by
    obtain rfl : k = 0 := by omega
    simp [ofBitsBE_nil, discrepancies, BooleanCube.hammingWeight]
  | d + 1, k, hk => by
    rcases Nat.lt_or_ge k (d + 1) with hkd | hkd
    · have h : (fun j : Fin (d + 1) => decide (d + 1 - k ≤ (j : ℕ))) =
          Fin.cons false (fun j : Fin d => decide (d - k ≤ (j : ℕ))) := by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp
          omega
        · simp only [Fin.cons_succ, Fin.val_succ, decide_eq_decide]
          omega
      obtain ⟨h1, h2⟩ := lastLevels_spec (d := d) (k := k) (by omega)
      rw [h, discrepancies_cons, ofBitsBE_ofFn_cons]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ⟨h1, h2⟩
    · obtain rfl : k = d + 1 := by omega
      have h : (fun j : Fin (d + 1) => decide (d + 1 - (d + 1) ≤ (j : ℕ))) =
          Fin.cons true (fun j : Fin d => decide (d - d ≤ (j : ℕ))) := by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j <;> simp
      obtain ⟨h1, h2⟩ := lastLevels_spec (d := d) (k := d) le_rfl
      rw [h, discrepancies_cons, ofBitsBE_ofFn_cons]
      simp only [↓reduceIte, h1]
      refine ⟨by omega, ?_⟩
      rw [pow_succ]
      omega

-- The leaf that goes against the heuristic at the first `k` levels: `k` discrepancies and the
-- binary number `2 ^ d - 2 ^ (d - k)`.
private theorem firstLevels_spec : ∀ {d k : ℕ}, k ≤ d →
    discrepancies (fun j : Fin d => decide ((j : ℕ) < k)) = k ∧
      Nat.ofBitsBE (List.ofFn fun j : Fin d => decide ((j : ℕ) < k)) + 2 ^ (d - k) = 2 ^ d
  | 0, k, hk => by
    obtain rfl : k = 0 := by omega
    simp [ofBitsBE_nil, discrepancies, BooleanCube.hammingWeight]
  | d + 1, 0, _ => by
    have h : (fun j : Fin (d + 1) => decide ((j : ℕ) < 0)) =
        Fin.cons false (fun j : Fin d => decide ((j : ℕ) < 0)) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    obtain ⟨h1, h2⟩ := firstLevels_spec (d := d) (k := 0) (Nat.zero_le _)
    rw [h, discrepancies_cons, ofBitsBE_ofFn_cons]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    refine ⟨h1, ?_⟩
    rw [Nat.sub_zero] at h2 ⊢
    rw [pow_succ]
    omega
  | d + 1, k + 1, hk => by
    have h : (fun j : Fin (d + 1) => decide ((j : ℕ) < k + 1)) =
        Fin.cons true (fun j : Fin d => decide ((j : ℕ) < k)) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp only [Fin.cons_succ, Fin.val_succ, decide_eq_decide]
        omega
    obtain ⟨h1, h2⟩ := firstLevels_spec (d := d) (k := k) (by omega)
    rw [h, discrepancies_cons, ofBitsBE_ofFn_cons]
    simp only [↓reduceIte, h1]
    refine ⟨by omega, ?_⟩
    rw [show d + 1 - (k + 1) = d - k by omega, pow_succ]
    omega

/-- **For $k \le d$, improved limited discrepancy search, each group in depth-first order with the
preferred child first, visits exactly $\sum_{j \le k} \binom{d}{j}$ leaves up to and including the
leaf with discrepancies at the first $k$ levels, and exactly $\sum_{j<k} \binom{d}{j} + 1$ up to
and including the leaf with discrepancies at the last $k$ levels.** Let $k \le d$ be natural
numbers, let $w$ be the leaf of the complete binary tree of depth $d$ with $w_j = 1$ exactly for
$j < k$, and $w'$ the leaf with $w'_j = 1$ exactly for $j \ge d - k$. Then improved limited
discrepancy search, which visits the leaves with $0, 1, \dots, d$ discrepancies in turn, each group
in depth-first order with the preferred child first, visits exactly $\sum_{j \le k} \binom{d}{j}$
leaves up to and including $w$, and exactly $\sum_{j<k} \binom{d}{j} + 1$ up to and including
$w'$: both bounds for the leaves with $k$ discrepancies are attained.

Source: derived here. Discrepancies and limited discrepancy search are those of W. D. Harvey and
M. L. Ginsberg, *Limited Discrepancy Search*, Proceedings of the 14th International Joint Conference
on Artificial Intelligence (IJCAI 1995); the passes by increasing number of discrepancies are those
of R. E. Korf, *Improved Limited Discrepancy Search*, Proceedings of the 13th National Conference on
Artificial Intelligence (AAAI 1996). -/
theorem idxOf_ildsOrder_attained {d k : ℕ} (hk : k ≤ d) :
    (ildsOrder d).idxOf (fun j : Fin d => decide ((j : ℕ) < k)) + 1 =
        ∑ j ∈ range (k + 1), d.choose j ∧
      (ildsOrder d).idxOf (fun j : Fin d => decide (d - k ≤ (j : ℕ))) + 1 =
        ∑ j ∈ range k, d.choose j + 1 := by
  obtain ⟨hf1, hf2⟩ := firstLevels_spec hk
  obtain ⟨hl1, hl2⟩ := lastLevels_spec hk
  have hC : #({v | discrepancies v = k} : Finset (Fin d → Bool)) = d.choose k :=
    MathlibExt.Probability.IndianBuffet.card_filter_onesCount_eq _
  have hpos : 1 ≤ d.choose k := Nat.choose_pos hk
  refine ⟨?_, ?_⟩
  · rw [idxOf_ildsOrder_eq, hf1, sum_range_succ]
    set t : Fin d → Bool := fun j => decide ((j : ℕ) < k)
    have heq : ({v | discrepancies v = k ∧
        Nat.ofBitsBE (List.ofFn v) < Nat.ofBitsBE (List.ofFn t)} : Finset (Fin d → Bool)) =
        ({v | discrepancies v = k} : Finset _).erase t := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => by rw [h] at h2; exact lt_irrefl _ h2, h1⟩
      · rintro ⟨hne, h1⟩
        refine ⟨h1, lt_of_le_of_ne ?_ fun h => hne (ofBitsBE_ofFn_injective h)⟩
        have := ofBitsBE_ofFn_add_two_pow_le v
        rw [h1] at this
        omega
    rw [heq, card_erase_of_mem (by simp [hf1]), hC]
    omega
  · rw [idxOf_ildsOrder_eq, hl1]
    set b : Fin d → Bool := fun j => decide (d - k ≤ (j : ℕ))
    have hempty : ({v | discrepancies v = k ∧
        Nat.ofBitsBE (List.ofFn v) < Nat.ofBitsBE (List.ofFn b)} : Finset (Fin d → Bool)) =
        ∅ := by
      ext v
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro h1
      have := two_pow_le_ofBitsBE_ofFn v
      rw [h1] at this
      omega
    rw [hempty, card_empty]

end Cslib.Planning.LimitedDiscrepancy
