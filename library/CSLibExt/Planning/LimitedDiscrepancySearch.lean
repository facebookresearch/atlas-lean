/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.SingleMachine.SmithRule
public import MathlibExt.Analysis.Fourier.BooleanCubeSymmetrization
public import CSLibExt.Complexity.BooleanFunctions.OSSS
public import MathlibExt.Complexity.SeededDecisionSimulation
import MathlibExt.Probability.IndianBuffet
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limited discrepancy search against depth-first search

A heuristic chooses at every level and is sometimes wrong. Depth-first search reconsiders the
deepest choices first, although an error at the root is as likely: what does it cost?

**Setting.** The tree is the complete binary tree of depth $d$. At every node a heuristic
prefers one child, and a leaf is the word $b \in \{0, 1\}^d$ of its choices, with $b_i = 1$ (a
discrepancy) when the path to it takes the child that is not preferred at level $i$. The goal is
one leaf: the heuristic errs independently at each level of the path to the goal with the same
probability $p \in [0, 1]$, so that $b$ is the goal with probability
$\prod_{i < d} (p\, b_i + (1 - p)(1 - b_i))$. A search order is a list of all leaves, each once, and
its cost is the number of leaves visited up to the goal, the goal included.

* `discrepancies`, `goalProb`, `dfsOrder`, `ildsOrder`, `expectedLeaves`: discrepancies, the law
  of the goal, the orders of depth-first search and of improved limited discrepancy search, and
  the mean cost of an order.
* `expectedLeaves_dfsOrder`: depth-first search with the preferred child first visits
  $1 + p(2^d - 1)$ leaves on average (as an identity, for every real $p$).
* `isSchedule_ildsOrder`: improved limited discrepancy search visits the leaves with
  $0, 1, \dots, d$ discrepancies in turn, each once.
* `expectedLeaves_of_pairwise`: every order that never visits a leaf before one with fewer
  discrepancies visits $\sum_k \binom{d}{k} p^k (1 - p)^{d-k} \bigl(\sum_{j < k} \binom{d}{j} +
  (\binom{d}{k} + 1)/2\bigr)$ leaves on average (as an identity, for every real $p$).
* `expectedLeaves_le_of_pairwise`: for $0 \le p \le 1/2$, such an order has the least mean cost
  among all orders of the leaves, and this cost is at most $(1 + 2\sqrt{p(1 - p)})^d$.

**Reading.** An error probability $p$ costs depth-first search $p(2^d - 1)$ leaves on average beyond
the goal leaf. For $0 \le p \le 1/2$, visiting the leaves with fewer discrepancies first is Smith's
rule for jobs of unit length with the probabilities of the leaves as weights, and its mean cost is
at most $(1 + 2\sqrt{p(1 - p)})^d$.

## References

* W. D. Harvey and M. L. Ginsberg, *Limited Discrepancy Search*, Proceedings of the
  14th International Joint Conference on Artificial Intelligence (IJCAI 1995).
* R. E. Korf, *Improved Limited Discrepancy Search*, Proceedings of the
  13th National Conference on Artificial Intelligence (AAAI 1996).
* W. E. Smith, *Various Optimizers for Single-Stage Production*, Naval Research Logistics
  Quarterly 3 (1956).
* N. Shakhlevich, *Scheduling: Models and Algorithms*, School of Computing, University of Leeds,
  2004/2005, Handout 2.
-/

@[expose] public section

open Finset Cslib.Scheduling.SingleMachine

namespace Cslib.Planning.LimitedDiscrepancy

/-- **Discrepancies of a leaf.** For $d \in \mathbb{N}$ and a leaf $b \in \{0, 1\}^d$ of the
complete binary tree of depth $d$, written as the word of its choices, with $b_i = 1$ when the
path to the leaf takes the child that a heuristic does not prefer at level $i$, the number
$\#\{i : b_i = 1\}$ of discrepancies of the path.

Source: the discrepancies of W. D. Harvey and M. L. Ginsberg, *Limited Discrepancy Search*,
Proceedings of the 14th International Joint Conference on Artificial Intelligence (IJCAI 1995);
written here as the Hamming weight of the word, its number of true coordinates. -/
abbrev discrepancies {d : ℕ} (b : Fin d → Bool) : ℕ := BooleanCube.hammingWeight b

/-- **Law of the goal.** For $p \in \mathbb{R}$, $d \in \mathbb{N}$ and a leaf $b \in \{0, 1\}^d$,
the number $\prod_{i < d} (p\, b_i + (1 - p)(1 - b_i))$. For $0 \le p \le 1$ it is the probability
that $b$ is the goal leaf when the heuristic errs independently at each level of the path to the
goal with probability $p$.

Source: introduced here as notation, as a product of Bernoulli weights. The comparison of search
orders under a heuristic that errs with a fixed probability at each level is the subject of W. D.
Harvey and M. L. Ginsberg, *Limited Discrepancy Search*, Proceedings of the 14th International Joint
Conference on Artificial Intelligence (IJCAI 1995). -/
noncomputable abbrev goalProb (p : ℝ) {d : ℕ} (b : Fin d → Bool) : ℝ :=
  StatMech.OSSS.weight (StatMech.OSSS.bernoulliWeight p) b

/-- **Order of depth-first search.** For $d \in \mathbb{N}$, the list of the leaves of the
complete binary tree of depth $d$ in the order of depth-first search with the preferred child
first: the leaves below the preferred child of the root, in this order, then those below the
other child.

Source: introduced here as notation for depth-first search; it is the list of all binary words of
length $d$ in which the words that begin with $0$ come before those that begin with $1$,
recursively. -/
abbrev dfsOrder (d : ℕ) : List (Fin d → Bool) := Complexity.SeededDecisionSimulation.seeds d

/-- **Order of improved limited discrepancy search.** For $d \in \mathbb{N}$, the list of the
leaves of the complete binary tree of depth $d$ with $0$ discrepancies, then of those with $1$
discrepancy, and so on up to $d$, each group in the order of depth-first search.

Source: the order of R. E. Korf, *Improved Limited Discrepancy Search*, Proceedings of the 13th
National Conference on Artificial Intelligence (AAAI 1996), which visits the leaves with
$0, 1, \dots, d$ discrepancies in turn, each once; written here with each group in depth-first
order. -/
def ildsOrder (d : ℕ) : List (Fin d → Bool) :=
  (List.range (d + 1)).flatMap fun k => (dfsOrder d).filter fun b => discrepancies b = k

/-- **Mean number of leaves visited.** For $p \in \mathbb{R}$, $d \in \mathbb{N}$ and a list
$\sigma$ of leaves $b \in \{0, 1\}^d$, the sum $\sum_b P_p(b)\, C_\sigma(b)$ over all leaves, where
$P_p(b) = \prod_{i < d} (p\, b_i + (1 - p)(1 - b_i))$ and $C_\sigma(b)$ is the number of entries of
$\sigma$ up to and including the first occurrence of $b$ (the length of $\sigma$ if $b$ does not
occur). For a list of all leaves, each once, and $0 \le p \le 1$, it is the mean number of leaves
that the search in the order $\sigma$ visits up to the goal, the goal included.

Source: introduced here as notation. -/
noncomputable def expectedLeaves (p : ℝ) {d : ℕ} (σ : List (Fin d → Bool)) : ℝ :=
  totalWeightedCompletionTime (fun _ => (1 : ℝ)) (goalProb p) σ

/-! ### Leaves and their probabilities -/

-- The probability of a leaf as a product over the levels.
private theorem goalProb_def (p : ℝ) {d : ℕ} (b : Fin d → Bool) :
    goalProb p b = ∏ i, if b i then p else 1 - p := rfl

-- The probabilities of the leaves sum to one.
private theorem sum_goalProb (p : ℝ) (d : ℕ) : ∑ b : Fin d → Bool, goalProb p b = 1 := by
  simp only [goalProb_def]
  rw [← Fintype.prod_sum (fun (_ : Fin d) (x : Bool) => if x then p else 1 - p)]
  simp

-- The probability of a leaf depends only on its number of discrepancies.
private theorem goalProb_eq (p : ℝ) {d : ℕ} (b : Fin d → Bool) :
    goalProb p b = p ^ discrepancies b * (1 - p) ^ (d - discrepancies b) := by
  rw [goalProb_def, prod_ite, prod_const, prod_const, discrepancies, BooleanCube.hammingWeight]
  congr 2
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) (fun i => b i = true)
  rw [card_univ, Fintype.card_fin] at h
  omega

-- The leaves of the depth-first order of one more level.
private theorem goalProb_cons (p : ℝ) {d : ℕ} (x : Bool) (b : Fin d → Bool) :
    goalProb p (Fin.cons x b : Fin (d + 1) → Bool) = (if x then p else 1 - p) * goalProb p b := by
  simp only [goalProb_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-! ### Completion times with unit processing times -/

-- With unit processing times, a job completes at its place in the list.
private theorem completionTime_one {J : Type*} [DecidableEq J] {σ : List J} {b : J}
    (hb : b ∈ σ) : completionTime (fun _ => (1 : ℝ)) σ b = σ.idxOf b + 1 := by
  have hlt := List.idxOf_lt_length_of_mem hb
  simp only [completionTime, List.map_const', List.sum_replicate, List.length_take, nsmul_eq_mul,
    mul_one]
  rw [min_eq_left (by omega)]
  push_cast
  ring

-- Completion times are kept by an injective relabelling of the jobs.
private theorem completionTime_map_one {J K : Type*} [DecidableEq J] [DecidableEq K] {f : J → K}
    (hf : Function.Injective f) (σ : List J) (b : J) :
    completionTime (fun _ => (1 : ℝ)) (σ.map f) (f b) = completionTime (fun _ => (1 : ℝ)) σ b := by
  induction σ with
  | nil => simp
  | cons a l ih =>
    by_cases h : b = a
    · subst h
      simp only [List.map_cons, completionTime_cons_self]
    · rw [List.map_cons, completionTime_cons_of_ne _ _ (hf.ne h), completionTime_cons_of_ne _ _ h,
        ih]

/-! ### Depth-first search -/

-- The depth-first order of one more level: the leaves below the preferred child, then the others.
private theorem dfsOrder_succ (d : ℕ) :
    dfsOrder (d + 1) = (dfsOrder d).map (Fin.cons false) ++ (dfsOrder d).map (Fin.cons true) := rfl

-- The depth-first order has `2 ^ d` leaves.
private theorem length_dfsOrder (d : ℕ) : (dfsOrder d).length = 2 ^ d :=
  (Complexity.SeededDecisionSimulation.seeds_spec d).2.2

-- The depth-first order is a schedule of the leaves.
private theorem isSchedule_dfsOrder (d : ℕ) : IsSchedule (dfsOrder d) :=
  ⟨(Complexity.SeededDecisionSimulation.seeds_spec d).1,
    (Complexity.SeededDecisionSimulation.seeds_spec d).2.1⟩

/-- **For an error probability $0 \le p \le 1$, depth-first search visits $1 + p(2^d - 1)$ leaves on
average; the identity holds for every real $p$.** For $d \in \mathbb{N}$ and every real $p$, let
$P_p(b) = \prod_{i < d} (p\, b_i + (1 - p)(1 - b_i))$ for $b \in \{0, 1\}^d$, where $b_i = 1$ marks
a discrepancy at level $i$, and let $C(b)$ be the place of the leaf $b$ in the order of depth-first
search with the preferred child first. This order lists every leaf exactly once, and
$$\sum_b P_p(b)\, C(b) = 1 + p\,(2^d - 1).$$

Source: derived here. -/
theorem expectedLeaves_dfsOrder (p : ℝ) (d : ℕ) :
    IsSchedule (dfsOrder d) ∧ expectedLeaves p (dfsOrder d) = 1 + p * (2 ^ d - 1) := by
  refine ⟨isSchedule_dfsOrder d, ?_⟩
  induction d with
  | zero =>
    have h : ∀ b : Fin 0 → Bool, b = Fin.elim0 := fun b => funext fun i => i.elim0
    simp only [expectedLeaves, totalWeightedCompletionTime,
      Complexity.SeededDecisionSimulation.seeds, goalProb_def, univ_eq_empty, prod_empty, one_mul,
      Fintype.sum_unique, h, completionTime_cons_self]
    norm_num
  | succ d ih =>
    have hct : ∀ (x : Bool) (b : Fin d → Bool),
        completionTime (fun _ => (1 : ℝ)) (dfsOrder (d + 1)) (Fin.cons x b) =
          (if x then (2 : ℝ) ^ d else 0) + completionTime (fun _ => (1 : ℝ)) (dfsOrder d) b := by
      intro x b
      rw [dfsOrder_succ]
      cases x
      · rw [completionTime_append_of_mem _ _ (List.mem_map_of_mem ((isSchedule_dfsOrder d).2 b)),
          completionTime_map_one (Fin.cons_right_injective _)]
        simp
      · have hnot : (Fin.cons true b : Fin (d + 1) → Bool) ∉ (dfsOrder d).map (Fin.cons false) := by
          intro h
          obtain ⟨u, -, hu⟩ := List.mem_map.1 h
          have := congrFun hu 0
          simp at this
        rw [completionTime_append_of_notMem _ _ hnot,
          completionTime_map_one (Fin.cons_right_injective _)]
        rw [List.map_map]
        have h1 : ∀ l : List (Fin d → Bool),
            (l.map ((fun _ => (1 : ℝ)) ∘ Fin.cons (α := fun _ => Bool) false)).sum = l.length := by
          intro l
          induction l with
          | nil => simp
          | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons,
              Function.comp_apply]; push_cast; ring
        rw [h1, length_dfsOrder]
        simp
    simp only [expectedLeaves, totalWeightedCompletionTime] at ih ⊢
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp]
    simp only [Fin.consEquiv_apply, Fintype.sum_prod_type, Fintype.sum_bool, goalProb_cons, hct,
      ↓reduceIte]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, mul_add, ← sum_add_distrib]
    have e : ∀ b : Fin d → Bool, p * goalProb p b * 2 ^ d +
        p * goalProb p b * completionTime (fun _ => (1 : ℝ)) (dfsOrder d) b +
        (1 - p) * goalProb p b * completionTime (fun _ => (1 : ℝ)) (dfsOrder d) b =
        p * 2 ^ d * goalProb p b +
          goalProb p b * completionTime (fun _ => (1 : ℝ)) (dfsOrder d) b := fun b => by ring
    simp only [e, sum_add_distrib, ← mul_sum, sum_goalProb, ih]
    ring

/-! ### Limited discrepancy search -/

/-- **Improved limited discrepancy search visits every leaf once, never before a leaf with fewer
discrepancies.** For $d \in \mathbb{N}$, the list of the leaves of the complete binary tree of
depth $d$ with $0, 1, \dots, d$ discrepancies in turn, each group in depth-first order, contains
every leaf exactly once, and a leaf comes before a leaf with fewer discrepancies nowhere in it.

Source: the defining property of the order of R. E. Korf, *Improved Limited Discrepancy Search*,
Proceedings of the 13th National Conference on Artificial Intelligence (AAAI 1996); derived here for
this list, with its proof. -/
theorem isSchedule_ildsOrder (d : ℕ) :
    IsSchedule (ildsOrder d) ∧
      (ildsOrder d).Pairwise fun b b' => discrepancies b ≤ discrepancies b' := by
  have hD := isSchedule_dfsOrder d
  refine ⟨⟨?_, fun b => ?_⟩, ?_⟩
  · rw [ildsOrder, List.nodup_flatMap]
    refine ⟨fun k _ => hD.1.filter _, ?_⟩
    refine (List.nodup_range).pairwise_of_forall_ne fun k _ k' _ hkk' => ?_
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro b hb hb'
    simp only [List.mem_filter, decide_eq_true_eq] at hb hb'
    exact hkk' (hb.2.symm.trans hb'.2)
  · rw [ildsOrder, List.mem_flatMap]
    refine ⟨discrepancies b, List.mem_range.2 ?_, List.mem_filter.2 ⟨hD.2 b, by simp⟩⟩
    have : discrepancies b ≤ d := by
      rw [discrepancies, BooleanCube.hammingWeight]
      exact (card_filter_le _ _).trans (by simp)
    omega
  · rw [ildsOrder, List.pairwise_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_of_forall (R := fun _ _ => True)
        (fun _ _ => trivial))
      intro b b' hb hb' _
      simp only [List.mem_filter, decide_eq_true_eq] at hb hb'
      rw [hb.2, hb'.2]
    · refine (List.pairwise_lt_range).imp_of_mem ?_
      intro k k' _ _ hkk' b hb b' hb'
      simp only [List.mem_filter, decide_eq_true_eq] at hb hb'
      rw [hb.2, hb'.2]
      exact hkk'.le

/-! ### Counting leaves by discrepancies -/

-- There are `C(d, k)` leaves with `k` discrepancies.
private theorem card_discrepancies_eq (d k : ℕ) :
    #{b : Fin d → Bool | discrepancies b = k} = d.choose k :=
  MathlibExt.Probability.IndianBuffet.card_filter_onesCount_eq k

-- There are `∑_{j < k} C(d, j)` leaves with fewer than `k` discrepancies.
private theorem card_discrepancies_lt (d k : ℕ) :
    #{b : Fin d → Bool | discrepancies b < k} = ∑ j ∈ range k, d.choose j := by
  rw [card_eq_sum_card_fiberwise (f := discrepancies) (t := range k)
    (fun b hb => by simpa using hb)]
  refine sum_congr rfl fun j hj => ?_
  rw [← card_discrepancies_eq]
  congr 1
  ext b
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨h ▸ mem_range.1 hj, h⟩

/-! ### Places in a schedule -/

section Places

variable {d : ℕ} {σ : List (Fin d → Bool)}

-- A schedule has one place for each of the `2 ^ d` leaves.
private theorem length_of_isSchedule (hσ : IsSchedule σ) : σ.length = 2 ^ d := by
  rw [← List.toFinset_card_of_nodup hσ.1]
  have : σ.toFinset = univ := eq_univ_of_forall fun b => List.mem_toFinset.2 (hσ.2 b)
  rw [this, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

-- The leaves with a place before `r` are `min (2 ^ d) r` in number.
private theorem card_idxOf_lt (hσ : IsSchedule σ) (r : ℕ) :
    #{b : Fin d → Bool | σ.idxOf b < r} = min σ.length r := by
  have hinj : Function.Injective fun b => σ.idxOf b := fun b b' h =>
    (List.idxOf_inj (hσ.2 b)).1 h
  have himage : (univ : Finset (Fin d → Bool)).image (fun b => σ.idxOf b) = range σ.length := by
    refine eq_of_subset_of_card_le (fun i hi => ?_) ?_
    · obtain ⟨b, -, rfl⟩ := mem_image.1 hi
      exact mem_range.2 (List.idxOf_lt_length_of_mem (hσ.2 b))
    · rw [card_image_of_injective _ hinj, card_range, card_univ, length_of_isSchedule hσ]
      simp
  have := congrArg card (congrArg (Finset.filter (· < r)) himage)
  rw [filter_image, card_image_of_injective _ hinj] at this
  rw [this]
  have : (range σ.length).filter (· < r) = range (min σ.length r) := by
    ext i
    simp only [mem_filter, mem_range, lt_min_iff]
  rw [this, card_range]

-- In a discrepancy order, a leaf placed before another has at most as many discrepancies.
private theorem discrepancies_le_of_idxOf_lt
    (hd : σ.Pairwise fun b b' => discrepancies b ≤ discrepancies b') {b b' : Fin d → Bool}
    (hb : b ∈ σ) (hb' : b' ∈ σ) (h : σ.idxOf b < σ.idxOf b') :
    discrepancies b ≤ discrepancies b' := by
  have hi := List.idxOf_lt_length_of_mem hb
  have hj := List.idxOf_lt_length_of_mem hb'
  have := List.pairwise_iff_getElem.1 hd _ _ hi hj h
  rwa [List.getElem_idxOf hi, List.getElem_idxOf hj] at this

-- In a discrepancy order the leaves with `k` discrepancies have the places
-- `N, …, N + C(d, k) - 1`, where `N` counts the leaves with fewer discrepancies.
private theorem image_idxOf (hσ : IsSchedule σ)
    (hd : σ.Pairwise fun b b' => discrepancies b ≤ discrepancies b') (k : ℕ) :
    ({b | discrepancies b = k} : Finset (Fin d → Bool)).image (fun b => σ.idxOf b) =
      Ico (∑ j ∈ range k, d.choose j) (∑ j ∈ range k, d.choose j + d.choose k) := by
  have hinj : Function.Injective fun b => σ.idxOf b := fun b b' h =>
    (List.idxOf_inj (hσ.2 b)).1 h
  have hlen := length_of_isSchedule hσ
  refine eq_of_subset_of_card_le (fun i hi => ?_) ?_
  · obtain ⟨b, hb, rfl⟩ := mem_image.1 hi
    simp only [mem_filter, mem_univ, true_and] at hb
    have hbσ := hσ.2 b
    have hlt := List.idxOf_lt_length_of_mem hbσ
    rw [mem_Ico]
    constructor
    · -- the leaves with fewer discrepancies come before `b`
      rw [← card_discrepancies_lt]
      calc #{b' : Fin d → Bool | discrepancies b' < k}
          ≤ #{b' : Fin d → Bool | σ.idxOf b' < σ.idxOf b} := by
            refine card_le_card fun b' hb' => ?_
            simp only [mem_filter, mem_univ, true_and] at hb' ⊢
            by_contra hle
            push Not at hle
            rcases hle.lt_or_eq with hlt' | heq
            · have := discrepancies_le_of_idxOf_lt hd hbσ (hσ.2 b') hlt'
              omega
            · have := (List.idxOf_inj (hσ.2 b)).1 heq
              subst this
              omega
        _ = σ.idxOf b := by rw [card_idxOf_lt hσ, min_eq_right hlt.le]
    · -- `b` comes before the leaves with more discrepancies
      have h1 : σ.idxOf b + 1 ≤ ∑ j ∈ range (k + 1), d.choose j := by
        rw [← card_discrepancies_lt]
        calc σ.idxOf b + 1 = #{b' : Fin d → Bool | σ.idxOf b' < σ.idxOf b + 1} := by
              rw [card_idxOf_lt hσ, min_eq_right (by omega)]
          _ ≤ #{b' : Fin d → Bool | discrepancies b' < k + 1} := by
              refine card_le_card fun b' hb' => ?_
              simp only [mem_filter, mem_univ, true_and] at hb' ⊢
              rcases (Nat.lt_succ_iff.1 hb').lt_or_eq with hlt' | heq
              · have := discrepancies_le_of_idxOf_lt hd (hσ.2 b') hbσ hlt'
                omega
              · have := (List.idxOf_inj (hσ.2 b')).1 heq
                subst this
                omega
      rw [sum_range_succ] at h1
      omega
  · rw [card_image_of_injective _ hinj, card_discrepancies_eq, Nat.card_Ico]
    omega

end Places

-- The sum of the places `N + 1, …, N + C`.
private theorem sum_Ico_add_one (N C : ℕ) :
    ∑ r ∈ Ico N (N + C), ((r : ℝ) + 1) = C * N + C * (C + 1) / 2 := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  induction C with
  | zero => simp
  | succ C ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- **For an error probability $0 \le p \le 1$, an order by discrepancies visits
$\sum_k \binom{d}{k} p^k (1 - p)^{d-k} (\sum_{j < k} \binom{d}{j} + (\binom{d}{k} + 1)/2)$ leaves on
average; the identity holds for every real $p$.** For $d \in \mathbb{N}$ and every real $p$, let
$P_p(b) = \prod_{i < d} (p\, b_i + (1 - p)(1 - b_i))$ for $b \in \{0, 1\}^d$, where $b_i = 1$ marks
a discrepancy at level $i$. Let $\sigma$ be a list that contains every leaf exactly once and in
which no leaf comes before a leaf with fewer discrepancies, and $C_\sigma(b)$ the place of $b$ in
$\sigma$. Then
$$\sum_b P_p(b)\, C_\sigma(b) = \sum_{k=0}^{d} \binom{d}{k} p^k (1 - p)^{d-k}
\Bigl(\sum_{j < k} \binom{d}{j} + \frac{\binom{d}{k} + 1}{2}\Bigr).$$

Source: derived here. -/
theorem expectedLeaves_of_pairwise (p : ℝ) {d : ℕ} {σ : List (Fin d → Bool)}
    (hσ : IsSchedule σ) (hd : σ.Pairwise fun b b' => discrepancies b ≤ discrepancies b') :
    expectedLeaves p σ = ∑ k ∈ range (d + 1), (d.choose k : ℝ) * p ^ k * (1 - p) ^ (d - k) *
      ((∑ j ∈ range k, (d.choose j : ℝ)) + ((d.choose k : ℝ) + 1) / 2) := by
  have hinj : Function.Injective fun b => σ.idxOf b := fun b b' h =>
    (List.idxOf_inj (hσ.2 b)).1 h
  simp only [expectedLeaves, totalWeightedCompletionTime]
  rw [← sum_fiberwise_of_maps_to (g := discrepancies) (t := range (d + 1))
    (fun b _ => mem_range.2 (Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))))]
  refine sum_congr rfl fun k _ => ?_
  have e : ∀ b ∈ ({b | discrepancies b = k} : Finset (Fin d → Bool)),
      goalProb p b * completionTime (fun _ => (1 : ℝ)) σ b =
        p ^ k * (1 - p) ^ (d - k) * ((σ.idxOf b : ℝ) + 1) := by
    intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    rw [goalProb_eq, hb, completionTime_one (hσ.2 b)]
  rw [sum_congr rfl e, ← mul_sum]
  have h2 := sum_image (f := fun r : ℕ => (r : ℝ) + 1)
    (s := ({b | discrepancies b = k} : Finset (Fin d → Bool))) (fun b _ b' _ h => hinj h)
  rw [image_idxOf hσ hd k, sum_Ico_add_one] at h2
  rw [← h2]
  push_cast
  ring

-- A leaf has at most `d` discrepancies.
private theorem discrepancies_le {d : ℕ} (b : Fin d → Bool) : discrepancies b ≤ d :=
  (card_filter_le _ _).trans (by simp)

-- For `0 ≤ p ≤ 1/2`, a leaf with more discrepancies is at most as likely.
private theorem goalProb_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) {d : ℕ}
    {b b' : Fin d → Bool} (h : discrepancies b ≤ discrepancies b') :
    goalProb p b' ≤ goalProb p b := by
  rw [goalProb_eq, goalProb_eq]
  have hc' := discrepancies_le b'
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
  have hq : p ≤ 1 - p := by linarith
  have hq0 : 0 ≤ 1 - p := by linarith
  rw [hm, show d - discrepancies b = d - (discrepancies b + m) + m by omega, pow_add, pow_add]
  have h1 : p ^ m ≤ (1 - p) ^ m := pow_le_pow_left₀ hp0 hq m
  have h2 : 0 ≤ p ^ discrepancies b := pow_nonneg hp0 _
  have h3 : 0 ≤ (1 - p) ^ (d - (discrepancies b + m)) := pow_nonneg hq0 _
  calc p ^ discrepancies b * p ^ m * (1 - p) ^ (d - (discrepancies b + m))
      ≤ p ^ discrepancies b * (1 - p) ^ m * (1 - p) ^ (d - (discrepancies b + m)) := by
        gcongr
    _ = p ^ discrepancies b * ((1 - p) ^ (d - (discrepancies b + m)) * (1 - p) ^ m) := by ring

/-- **For $0 \le p \le 1/2$, an order by discrepancies has the least mean cost among all orders of
the leaves, at most $(1 + 2\sqrt{p(1 - p)})^d$.** For $d \in \mathbb{N}$ and $0 \le p \le 1/2$,
let $P_p(b) = \prod_{i < d} (p\, b_i + (1 - p)(1 - b_i))$ for $b \in \{0, 1\}^d$, where $b_i = 1$
marks a discrepancy at level $i$, and $C_\sigma(b)$ the place of $b$ in a list $\sigma$ of
leaves. Let $\sigma$ be a list that contains every leaf exactly once and in which no leaf comes
before a leaf with fewer discrepancies. Then:

1. $\sum_b P_p(b)\, C_\sigma(b) \le \sum_b P_p(b)\, C_\tau(b)$ for every list $\tau$ that contains
   every leaf exactly once;
2. $\sum_b P_p(b)\, C_\sigma(b) \le (1 + 2\sqrt{p(1 - p)})^d$.

Source: item 1 is a case of Smith's rule, for jobs of unit length with the probabilities of the
leaves as weights: W. E. Smith, *Various Optimizers for Single-Stage Production*, Naval Research
Logistics Quarterly 3 (1956); N. Shakhlevich, *Scheduling: Models and Algorithms*, School of
Computing, University of Leeds, 2004/2005, Handout 2, Theorem 1. Derived here: item 2, with its
proof. -/
theorem expectedLeaves_le_of_pairwise {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) {d : ℕ}
    {σ : List (Fin d → Bool)} (hσ : IsSchedule σ)
    (hd : σ.Pairwise fun b b' => discrepancies b ≤ discrepancies b') :
    (∀ τ : List (Fin d → Bool), IsSchedule τ → expectedLeaves p σ ≤ expectedLeaves p τ) ∧
      expectedLeaves p σ ≤ (1 + 2 * Real.sqrt (p * (1 - p))) ^ d := by
  refine ⟨fun τ hτ => totalWeightedCompletionTime_le_of_pairwise hσ hτ
    (hd.imp fun h => by simpa using goalProb_le hp0 hp h), ?_⟩
  have hq0 : 0 ≤ 1 - p := by linarith
  set a := Real.sqrt p with ha
  set c := Real.sqrt (1 - p) with hc
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hac : a ≤ c := Real.sqrt_le_sqrt (by linarith)
  have ha2 : a ^ 2 = p := Real.sq_sqrt hp0
  have hc2 : c ^ 2 = 1 - p := Real.sq_sqrt hq0
  have hpow : ∀ k j, j ≤ k → k ≤ d →
      p ^ k * (1 - p) ^ (d - k) ≤ a ^ (k + j) * c ^ ((d - k) + (d - j)) := by
    intro k j hjk hkd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
    have e1 : p ^ (j + m) = a ^ (j + m + j) * a ^ m := by
      rw [← ha2, ← pow_mul, ← pow_add]
      congr 1
      ring
    have e2 : (1 - p) ^ (d - (j + m)) = c ^ (2 * (d - (j + m))) := by
      rw [← hc2, ← pow_mul]
    have e3 : c ^ ((d - (j + m)) + (d - j)) = c ^ (2 * (d - (j + m))) * c ^ m := by
      rw [← pow_add]
      congr 1
      omega
    rw [e1, e2, e3]
    have h1 : a ^ m ≤ c ^ m := pow_le_pow_left₀ ha0 hac m
    have h2 : 0 ≤ a ^ (j + m + j) * c ^ (2 * (d - (j + m))) := by positivity
    calc a ^ (j + m + j) * a ^ m * c ^ (2 * (d - (j + m)))
        = a ^ (j + m + j) * c ^ (2 * (d - (j + m))) * a ^ m := by ring
      _ ≤ a ^ (j + m + j) * c ^ (2 * (d - (j + m))) * c ^ m :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = a ^ (j + m + j) * (c ^ (2 * (d - (j + m))) * c ^ m) := by ring
  rw [expectedLeaves_of_pairwise p hσ hd]
  calc ∑ k ∈ range (d + 1), (d.choose k : ℝ) * p ^ k * (1 - p) ^ (d - k) *
        ((∑ j ∈ range k, (d.choose j : ℝ)) + ((d.choose k : ℝ) + 1) / 2)
      ≤ ∑ k ∈ range (d + 1), ∑ j ∈ range (d + 1), (d.choose k : ℝ) * (d.choose j : ℝ) *
          (a ^ (k + j) * c ^ ((d - k) + (d - j))) := by
        refine sum_le_sum fun k hk => ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hk)
        have hC : (1 : ℝ) ≤ d.choose k := by exact_mod_cast Nat.choose_pos hkd
        have hw : 0 ≤ (d.choose k : ℝ) * p ^ k * (1 - p) ^ (d - k) := by positivity
        calc (d.choose k : ℝ) * p ^ k * (1 - p) ^ (d - k) *
              ((∑ j ∈ range k, (d.choose j : ℝ)) + ((d.choose k : ℝ) + 1) / 2)
            ≤ (d.choose k : ℝ) * p ^ k * (1 - p) ^ (d - k) *
                ∑ j ∈ range (k + 1), (d.choose j : ℝ) := by
              rw [sum_range_succ]
              gcongr
              linarith
          _ = ∑ j ∈ range (k + 1), (d.choose k : ℝ) * (d.choose j : ℝ) *
                (p ^ k * (1 - p) ^ (d - k)) := by
              rw [mul_sum]
              exact sum_congr rfl fun j _ => by ring
          _ ≤ ∑ j ∈ range (k + 1), (d.choose k : ℝ) * (d.choose j : ℝ) *
                (a ^ (k + j) * c ^ ((d - k) + (d - j))) := by
              refine sum_le_sum fun j hj => ?_
              have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
              have := hpow k j hjk hkd
              have : 0 ≤ (d.choose k : ℝ) * (d.choose j : ℝ) := by positivity
              gcongr
          _ ≤ ∑ j ∈ range (d + 1), (d.choose k : ℝ) * (d.choose j : ℝ) *
                (a ^ (k + j) * c ^ ((d - k) + (d - j))) := by
              refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
                fun j _ _ => by positivity
    _ = ((a + c) ^ d) ^ 2 := by
        rw [add_pow, sq, sum_mul_sum]
        refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
    _ = (1 + 2 * Real.sqrt (p * (1 - p))) ^ d := by
        rw [← pow_mul, mul_comm, pow_mul]
        congr 1
        rw [Real.sqrt_mul hp0, ← ha, ← hc]
        nlinarith [ha2, hc2]

end Cslib.Planning.LimitedDiscrepancy
