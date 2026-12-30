/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.AStarTreeSearch
public import CSLibExt.Bioinformatics.Rearrangement.SortingByReversals
public import MathlibExt.Computability.PancakeFlipping
public import Mathlib.Data.FinEnum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The gap heuristic for sorting pancakes

A stack of $n$ pancakes of sizes $1, \dots, n$ is sorted by flips: a flip of length $r$ reverses the
top $r$ pancakes. How few flips does a stack need? A gap is a place where two adjacent pancakes, or
the bottom pancake and the plate, differ in size by more than one. A flip removes or creates at most
one gap, and the number of gaps is a lower bound on the number of flips: A\* search with it as
heuristic finds a shortest sequence of flips. The bound is not exact: the stack $(1, 3, 2)$ has $2$
gaps and needs $3$ flips. And every stack of $n \ge 2$ pancakes can be sorted with at most $2n - 3$
flips.

**Setting.** A stack is a list $(x_1, \dots, x_n)$ of natural numbers, top first; it is sorted when
it is $(1, \dots, n)$. The flip of length $r$ turns it into
$(x_r, \dots, x_1, x_{r+1}, \dots, x_n)$. The gaps of the stack are the indices $i \le n$ with
$|x_{i+1} - x_i| \ne 1$, where $x_{n+1} = n + 1$ stands for the plate.

* `gaps`: the number of gaps of a stack.
* `pancakeProblem`: sorting a stack by flips as a deterministic search problem with unit costs.
* `instFinEnumAction`: the flips at a stack, listed.
* `gaps_le_optimalCost`: for every list, a flip of any length changes the number of gaps by at most
  one, the sorted stack has no gap, and the number of gaps is at most the least number of flips that
  sorts it; for every stack that is a permutation of $1, \dots, n$, A\* tree search with the number
  of gaps as heuristic returns a shortest sequence of flips after enough removals from its frontier.
* `optimalCost_le_two_mul_sub_three`: for every stack that is a permutation of $1, \dots, n$, some
  sequence of at most $2n - 3$ flips sorts it, with $2n - 3$ read as $0$ for $n \le 1$.
* `gaps_one_three_two`: the stack $(1, 3, 2)$ has $2$ gaps and needs $3$ flips.

**Reading.** For the stack $(1, 3, 2)$ the number of gaps, $2$, is below the least number of flips,
$3$, so the heuristic is not exact; and $3 = 2n - 3$ for $n = 3$, so this stack also needs as many
flips as the upper bound allows.

## References

* M. Helmert, *Landmark heuristics for the pancake problem*, Proceedings of the Third Annual
  Symposium on Combinatorial Search (SoCS), 2010.
* H. Dweighter, Problem E2569, American Mathematical Monthly 82 (1975).
* W. H. Gates and C. H. Papadimitriou, *Bounds for sorting by prefix reversal*, Discrete
  Mathematics 27 (1979).
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Cslib.Planning.PancakeGaps

open Cslib.Planning.DeterministicSearch
open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open MetaMathlibExt.Complexity.NPComplete

/-- **The number of gaps of a stack of pancakes.** For a stack $(x_1, \dots, x_n)$ of natural
numbers, top first, the number of indices $i \le n$ with $|x_{i+1} - x_i| \ne 1$, where
$x_{n+1} = n + 1$ stands for the plate.

Source: the gap heuristic of M. Helmert, *Landmark heuristics for the pancake problem*, Proceedings
of the Third Annual Symposium on Combinatorial Search (SoCS), 2010. -/
def gaps (s : List ℕ) : ℕ := gapCount (s.map Int.ofNat ++ [Int.ofNat (s.length + 1)])

/-- **Sorting pancakes by flips as a search problem.** For a start stack $s_0$, the deterministic
search problem whose states are the stacks, lists of natural numbers top first, whose actions at a
stack of $n$ pancakes are the flips of lengths $1, \dots, n$, the flip of length $r$ reversing the
top $r$ pancakes, whose goal is the sorted stack $(1, \dots, n)$, and whose flips cost $1$ each.

Source: introduced here as notation. -/
def pancakeProblem (s₀ : List ℕ) : Problem (List ℕ) where
  initial := s₀
  Action s := Fin s.length
  step s r := PancakeFlipping.flip (r.val + 1) s
  goal s := s = List.range' 1 s.length
  goalDecidable := inferInstance
  stepCost _ _ := 1

/-- **The flips at a stack, listed.** For a start stack $s_0$ and a stack $s$ of $n$ pancakes, the
finite enumeration of the flips of lengths $1, \dots, n$, inherited from $\{0, \dots, n - 1\}$.

Source: introduced here as notation. -/
instance instFinEnumAction (s₀ s : List ℕ) : FinEnum ((pancakeProblem s₀).Action s) :=
  inferInstanceAs (FinEnum (Fin s.length))

/-! ### The gaps and one flip -/

-- A flip keeps the number of pancakes.
private theorem length_flip (r : ℕ) (s : List ℕ) :
    (PancakeFlipping.flip r s).length = s.length := by
  simp only [PancakeFlipping.flip, List.length_append, List.length_reverse, List.length_take,
    List.length_drop]
  omega

-- Reversing a prefix changes the number of gaps by at most one.
private theorem gapCount_reverse_append (A C : List ℤ) (hC : C ≠ []) :
    gapCount (A ++ C) ≤ gapCount (A.reverse ++ C) + 1 ∧
      gapCount (A.reverse ++ C) ≤ gapCount (A ++ C) + 1 := by
  rcases eq_or_ne A [] with rfl | hA
  · simp
  · have hAr : A.reverse ≠ [] := by simpa using hA
    rw [gapCount_append A C hA hC, gapCount_append A.reverse C hAr hC, gapCount_reverse]
    have h1 := isGap_le_one (A.getLast hA) (C.head hC)
    have h2 := isGap_le_one (A.reverse.getLast hAr) (C.head hC)
    omega

-- A flip changes the number of gaps by at most one.
private theorem gaps_flip (r : ℕ) (s : List ℕ) :
    gaps s ≤ gaps (PancakeFlipping.flip r s) + 1 ∧
      gaps (PancakeFlipping.flip r s) ≤ gaps s + 1 := by
  have hm : s.map Int.ofNat = (s.take r).map Int.ofNat ++ (s.drop r).map Int.ofNat := by
    rw [← List.map_append, List.take_append_drop]
  have hm' : (PancakeFlipping.flip r s).map Int.ofNat =
      ((s.take r).map Int.ofNat).reverse ++ (s.drop r).map Int.ofNat := by
    simp [PancakeFlipping.flip, List.map_reverse]
  have key := gapCount_reverse_append ((s.take r).map Int.ofNat)
    ((s.drop r).map Int.ofNat ++ [Int.ofNat (s.length + 1)]) (by simp)
  simp only [gaps, length_flip, hm, hm', List.append_assoc]
  exact key

-- The sorted stack has no gap.
private theorem gaps_sorted (n : ℕ) : gaps (List.range' 1 n) = 0 := by
  have h := ubreaks_target n
  have hI : List.Icc 1 n = List.range' 1 n := by simp [List.Icc]
  unfold ubreaks at h
  rw [hI] at h
  change gapCount (0 :: ((List.range' 1 n).map Int.ofNat ++ [Int.ofNat (n + 1)])) = 0 at h
  rw [gapCount_cons_of_ne _ _ (by simp)] at h
  unfold gaps
  rw [List.length_range']
  omega

-- Along a plan that ends at the sorted stack, the gaps are at most the cost.
private theorem gaps_le_cost (s₀ : List ℕ) :
    ∀ {s : List ℕ} (p : (pancakeProblem s₀).Plan s), (pancakeProblem s₀).goal p.endState →
      (gaps s : ℝ≥0) ≤ p.cost
  | s, .nil _, hg => by
    have hs : s = List.range' 1 s.length := hg
    have h0 : gaps s = 0 := by
      rw [hs]
      exact gaps_sorted _
    simp [h0]
  | s, .cons a tail, hg => by
    have ih : (gaps (PancakeFlipping.flip (a.val + 1) s) : ℝ≥0) ≤ tail.cost :=
      gaps_le_cost s₀ tail hg
    have h := (gaps_flip (a.val + 1) s).1
    have h' : (gaps s : ℝ≥0) ≤ (gaps (PancakeFlipping.flip (a.val + 1) s) : ℝ≥0) + 1 := by
      exact_mod_cast h
    change (gaps s : ℝ≥0) ≤ 1 + tail.cost
    calc (gaps s : ℝ≥0) ≤ (gaps (PancakeFlipping.flip (a.val + 1) s) : ℝ≥0) + 1 := h'
      _ ≤ tail.cost + 1 := by gcongr
      _ = 1 + tail.cost := add_comm _ _

/-! ### Sorting with few flips -/

-- A list of flips gives a plan with as many unit steps.
private theorem exists_plan (s₀ : List ℕ) :
    ∀ (rs s : List ℕ), (∀ r ∈ rs, 1 ≤ r ∧ r ≤ s.length) →
      ∃ p : (pancakeProblem s₀).Plan s,
        p.endState = rs.foldl (fun x r => PancakeFlipping.flip r x) s ∧ p.cost = rs.length
  | [], s, _ => ⟨.nil s, rfl, by simp [Problem.Plan.cost]⟩
  | r :: rs, s, h => by
    obtain ⟨h1, h2⟩ := h r (by simp)
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    obtain ⟨q, hq, hc⟩ := exists_plan s₀ rs (PancakeFlipping.flip (r' + 1) s)
      fun x hx => by
        rw [length_flip]
        exact h x (by simp [hx])
    refine ⟨.cons (⟨r', by omega⟩ : Fin s.length) q, ?_, ?_⟩
    · simp only [Problem.Plan.endState, List.foldl_cons]
      exact hq
    change 1 + q.cost = _
    rw [hc, List.length_cons]
    push_cast
    ring

-- A flip within a prefix leaves the rest of the stack in place.
private theorem flip_append {r : ℕ} {u : List ℕ} (hr : r ≤ u.length) (v : List ℕ) :
    PancakeFlipping.flip r (u ++ v) = PancakeFlipping.flip r u ++ v := by
  simp only [PancakeFlipping.flip, List.take_append_of_le_length hr,
    List.drop_append_of_le_length hr, List.append_assoc]

-- Flips within a prefix leave the rest of the stack in place.
private theorem foldl_flip_append (v : List ℕ) :
    ∀ (rs u : List ℕ), (∀ r ∈ rs, r ≤ u.length) →
      rs.foldl (fun x r => PancakeFlipping.flip r x) (u ++ v) =
        rs.foldl (fun x r => PancakeFlipping.flip r x) u ++ v
  | [], _, _ => rfl
  | r :: rs, u, h => by
    simp only [List.foldl_cons]
    rw [flip_append (h r (by simp)) v]
    exact foldl_flip_append v rs _ fun x hx => by
      rw [length_flip]
      exact h x (by simp [hx])

-- The flip down to a pancake brings it to the top.
private theorem flip_to_top (a c : List ℕ) (x : ℕ) :
    PancakeFlipping.flip (a.length + 1) (a ++ x :: c) = x :: (a.reverse ++ c) := by
  simp [PancakeFlipping.flip, List.take_append, List.drop_append,
    List.take_of_length_le (Nat.le_succ a.length), List.drop_of_length_le (Nat.le_succ a.length)]

-- The flip of a whole prefix reverses it.
private theorem flip_length_append (u v : List ℕ) :
    PancakeFlipping.flip u.length (u ++ v) = u.reverse ++ v := by
  simp [PancakeFlipping.flip]

-- Every permutation of `1, …, k` on top of any stack is sorted with at most `2k - 3` flips
-- within the top `k`.
private theorem exists_sort :
    ∀ (k : ℕ) (u v : List ℕ), u.Perm (List.range' 1 k) →
      ∃ rs : List ℕ, (∀ r ∈ rs, 1 ≤ r ∧ r ≤ k) ∧ rs.length ≤ 2 * k - 3 ∧
        rs.foldl (fun x r => PancakeFlipping.flip r x) (u ++ v) = List.range' 1 k ++ v
  | 0, u, v, hu => ⟨[], by simp, by simp, by simp [List.perm_nil.1 hu]⟩
  | k + 1, u, v, hu => by
    have hmem : k + 1 ∈ u := hu.symm.subset (by
      simp only [List.mem_range']
      exact ⟨k, by omega, by omega⟩)
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hmem
    have hrange : List.range' 1 (k + 1) = List.range' 1 k ++ [k + 1] := by
      rw [List.range'_concat]
      congr 2
      omega
    have hab : (a ++ b).Perm (List.range' 1 k) := by
      have h1 : (a ++ (k + 1) :: b).Perm (a ++ b ++ [k + 1]) :=
        List.perm_middle.trans (List.perm_append_singleton _ _).symm
      exact (List.perm_append_right_iff [k + 1]).1 (h1.symm.trans (hrange ▸ hu))
    have hlen : a.length + b.length = k := by
      rw [← List.length_append, hab.length_eq, List.length_range']
    have hsuffix : List.range' 1 k ++ (k + 1) :: v = List.range' 1 (k + 1) ++ v := by
      rw [hrange, List.append_assoc, List.singleton_append]
    by_cases hb : b = []
    · subst hb
      obtain ⟨rs, hr, hl, hf⟩ := exists_sort k a ((k + 1) :: v) (by simpa using hab)
      refine ⟨rs, fun r hr' => ⟨(hr r hr').1, by have := (hr r hr').2; omega⟩, by omega, ?_⟩
      rw [List.append_assoc, List.singleton_append, hf, hsuffix]
    · by_cases ha : a = []
      · subst ha
        have hb' : b.length = k := by simpa using hlen
        have hk : 1 ≤ k := by
          rcases b with _ | ⟨y, b⟩
          · exact absurd rfl hb
          · simp at hb'
            omega
        obtain ⟨rs, hr, hl, hf⟩ := exists_sort k b.reverse ((k + 1) :: v)
          ((List.reverse_perm b).trans (by simpa using hab))
        refine ⟨(k + 1) :: rs, ?_, by simp; omega, ?_⟩
        · intro r hr'
          rcases List.mem_cons.1 hr' with rfl | hr'
          · omega
          · exact ⟨(hr r hr').1, by have := (hr r hr').2; omega⟩
        · have hflip : PancakeFlipping.flip (k + 1) (([] ++ (k + 1) :: b) ++ v) =
              b.reverse ++ (k + 1) :: v := by
            have h := flip_length_append ((k + 1) :: b) v
            simp only [List.length_cons, hb'] at h
            simpa using h
          simp only [List.foldl_cons, hflip, hf, hsuffix]
      · have hk : 2 ≤ k := by
          have ha' : a.length ≠ 0 := by simpa using ha
          have hb' : b.length ≠ 0 := by simpa using hb
          omega
        obtain ⟨rs, hr, hl, hf⟩ := exists_sort k (a.reverse ++ b).reverse ((k + 1) :: v)
          ((List.reverse_perm _).trans
            (((List.reverse_perm a).append_right b).trans hab))
        refine ⟨(a.length + 1) :: (k + 1) :: rs, ?_, by simp; omega, ?_⟩
        · intro r hr'
          simp only [List.mem_cons] at hr'
          rcases hr' with rfl | rfl | hr'
          · omega
          · omega
          · exact ⟨(hr r hr').1, by have := (hr r hr').2; omega⟩
        · have h1 : PancakeFlipping.flip (a.length + 1) ((a ++ (k + 1) :: b) ++ v) =
              ((k + 1) :: (a.reverse ++ b)) ++ v := by
            rw [List.append_assoc, List.cons_append, flip_to_top]
            simp
          have h2 : PancakeFlipping.flip (k + 1) (((k + 1) :: (a.reverse ++ b)) ++ v) =
              (a.reverse ++ b).reverse ++ (k + 1) :: v := by
            have h := flip_length_append ((k + 1) :: (a.reverse ++ b)) v
            simp only [List.length_cons, List.length_append, List.length_reverse] at h
            rw [show a.length + b.length + 1 = k + 1 by omega] at h
            rw [h]
            simp
          simp only [List.foldl_cons, h1, h2, hf, hsuffix]

/-! ### Results -/

/-- **A\* tree search with the number of gaps as heuristic sorts every stack of pancakes with the
fewest flips.** A stack is a list $(x_1, \dots, x_n)$ of natural numbers, top first; the flip of
length $r$ reverses the top $r$ pancakes, and the stack is sorted when it is $(1, \dots, n)$. Its
gaps are the indices $i \le n$ with $|x_{i+1} - x_i| \ne 1$, with $x_{n+1} = n + 1$ for the plate,
and $G$ is their number. Sorting by flips is a search problem with unit costs, whose least cost from
a stack is the least number of flips that sorts it. Then:

1. for every list $t$ and every $r$, the flip of length $r$ changes $G$ by at most one:
   $G(t) \le G(t') + 1$ and $G(t') \le G(t) + 1$ for the flipped list $t'$;
2. the sorted stack $(1, \dots, n)$ has $G = 0$, for every $n$;
3. for every list $t$, $G(t)$ is at most the least number of flips that sorts $t$, which is infinite
   when no sequence of flips sorts $t$;
4. for every stack $s$ that is a permutation of $(1, \dots, n)$, A\* tree search with the heuristic
   $G$ returns a sequence of flips that sorts $s$ with the least number of flips, once it is allowed
   enough removals from its frontier.

Source: in substance, that the number of gaps is an admissible heuristic for the pancake problem is
in M. Helmert, *Landmark heuristics for the pancake problem*, Proceedings of the Third Annual
Symposium on Combinatorial Search (SoCS), 2010; the proofs are derived here. -/
theorem gaps_le_optimalCost (s : List ℕ) :
    (∀ (t : List ℕ) (r : ℕ), gaps t ≤ gaps (PancakeFlipping.flip r t) + 1 ∧
      gaps (PancakeFlipping.flip r t) ≤ gaps t + 1) ∧
    (∀ n, gaps (List.range' 1 n) = 0) ∧
    (∀ t, (gaps t : ℝ≥0∞) ≤ (pancakeProblem s).optimalCost t) ∧
    (s.Perm (List.range' 1 s.length) → ∃ sol : (pancakeProblem s).Solution s,
      (sol.1.cost : ℝ≥0∞) = (pancakeProblem s).optimalCost s ∧
      ∃ N : ℕ, ∀ fuel ≥ N, aStarTree (pancakeProblem s) (fun t => (gaps t : ℝ≥0)) fuel =
        BestFirst.Outcome.success sol.1 sol.1.cost) := by
  have hadm : ∀ t, (gaps t : ℝ≥0∞) ≤ (pancakeProblem s).optimalCost t := by
    intro t
    refine le_iInf fun p => ?_
    exact_mod_cast gaps_le_cost s p.1 p.2
  refine ⟨fun t r => gaps_flip r t, gaps_sorted, hadm, fun hs => ?_⟩
  -- a solution exists
  have hsol : Nonempty ((pancakeProblem s).Solution s) := by
    obtain ⟨rs, hr, -, hf⟩ := exists_sort s.length s [] hs
    obtain ⟨p, hp, -⟩ := exists_plan s rs s hr
    refine ⟨⟨p, ?_⟩⟩
    change p.endState = List.range' 1 p.endState.length
    rw [hp]
    simp only [List.append_nil] at hf
    rw [hf, List.length_range']
  exact (aStarTree_optimal (pancakeProblem s) (ε := 1) one_pos (fun _ _ => le_rfl) hsol
    (fun t => (gaps t : ℝ≥0)) (fun t => by exact_mod_cast hadm t)).1

/-- **Every stack of $n \ge 2$ pancakes can be sorted with at most $2n - 3$ flips.** A stack is a
list $(x_1, \dots, x_n)$ of natural numbers, top first, that is a permutation of $(1, \dots, n)$;
the flip of length $r$ reverses the top $r$ pancakes. Then:

1. some sequence of at most $2n - 3$ flips, of lengths between $1$ and $n$, sorts the stack into
   $(1, \dots, n)$, with $2n - 3$ read as $0$ for $n \le 1$;
2. the least number of flips that sorts it is at most $2n - 3$.

Source: in substance, the easy upper bound for the problem of H. Dweighter, American Mathematical
Monthly 82 (1975), Problem E2569, which W. H. Gates and C. H. Papadimitriou, *Bounds for sorting by
prefix reversal*, Discrete Mathematics 27 (1979), improve for large $n$; the proof is derived here.
-/
theorem optimalCost_le_two_mul_sub_three (s : List ℕ) (hs : s.Perm (List.range' 1 s.length)) :
    PancakeFlipping.PancakeFlippingFeasible (s, 2 * s.length - 3) ∧
    (pancakeProblem s).optimalCost s ≤ ((2 * s.length - 3 : ℕ) : ℝ≥0∞) := by
  obtain ⟨rs, hr, hl, hf⟩ := exists_sort s.length s [] hs
  simp only [List.append_nil] at hf
  refine ⟨⟨rs, hl, hr, hf⟩, ?_⟩
  obtain ⟨p, hp, hc⟩ := exists_plan s rs s hr
  have hg : (pancakeProblem s).goal p.endState := by
    change p.endState = List.range' 1 p.endState.length
    rw [hp, hf, List.length_range']
  calc (pancakeProblem s).optimalCost s ≤ (p.cost : ℝ≥0∞) := Problem.optimalCost_le ⟨p, hg⟩
    _ = (rs.length : ℝ≥0∞) := by rw [hc]; rfl
    _ ≤ ((2 * s.length - 3 : ℕ) : ℝ≥0∞) := by exact_mod_cast hl

-- No sequence of at most two flips sorts `(1, 3, 2)`.
private theorem no_short_sort :
    ¬ ([1, 3, 2] : List ℕ) = List.range' 1 3 ∧
      (∀ r < 3, ¬ PancakeFlipping.flip (r + 1) [1, 3, 2] = List.range' 1 3) ∧
      ∀ r < 3, ∀ r' < 3, ¬ PancakeFlipping.flip (r' + 1) (PancakeFlipping.flip (r + 1) [1, 3, 2]) =
        List.range' 1 3 := by
  decide

/-- **The stack $(1, 3, 2)$ has $2$ gaps and needs $3$ flips.** For the stack of pancakes
$(1, 3, 2)$, top first, with the plate below counted as $4$, the number of gaps, indices where two
adjacent pancakes differ by more than one, is $2$, and the least number of flips that sorts the
stack into $(1, 2, 3)$ is $3$.

Source: derived here. -/
theorem gaps_one_three_two :
    gaps [1, 3, 2] = 2 ∧ (pancakeProblem [1, 3, 2]).optimalCost [1, 3, 2] = 3 := by
  refine ⟨by decide, le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp, hc⟩ := exists_plan [1, 3, 2] [2, 3, 2] [1, 3, 2] (by decide)
    have hg : (pancakeProblem [1, 3, 2]).goal p.endState := by
      change p.endState = List.range' 1 p.endState.length
      rw [hp]
      decide
    calc (pancakeProblem [1, 3, 2]).optimalCost [1, 3, 2] ≤ (p.cost : ℝ≥0∞) :=
          Problem.optimalCost_le ⟨p, hg⟩
      _ = 3 := by rw [hc]; norm_num
  · refine le_iInf fun ⟨p, hp⟩ => ?_
    obtain ⟨h0, h1, h2⟩ := no_short_sort
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, q⟩⟩⟩
    · exact absurd hp h0
    · have hp' : PancakeFlipping.flip (a.val + 1) [1, 3, 2] = List.range' 1 3 := by
        have h := hp
        change PancakeFlipping.flip (a.val + 1) [1, 3, 2] =
          List.range' 1 (PancakeFlipping.flip (a.val + 1) [1, 3, 2]).length at h
        simpa [length_flip] using h
      exact absurd hp' (h1 a.val a.isLt)
    · have hb : b.val < 3 := by
        have := b.isLt
        change b.val < (PancakeFlipping.flip (a.val + 1) [1, 3, 2]).length at this
        simpa [length_flip] using this
      have hp' : PancakeFlipping.flip (b.val + 1) (PancakeFlipping.flip (a.val + 1) [1, 3, 2]) =
          List.range' 1 3 := by
        have h := hp
        change PancakeFlipping.flip (b.val + 1) (PancakeFlipping.flip (a.val + 1) [1, 3, 2]) =
          List.range' 1 (PancakeFlipping.flip (b.val + 1)
            (PancakeFlipping.flip (a.val + 1) [1, 3, 2])).length at h
        simpa [length_flip] using h
      exact absurd hp' (h2 a.val a.isLt b.val hb)
    · change (3 : ℝ≥0∞) ≤ ((1 + (1 + (1 + q.cost)) : ℝ≥0) : ℝ≥0∞)
      have : (3 : ℝ≥0) ≤ 1 + (1 + (1 + q.cost)) := by
        calc (3 : ℝ≥0) = 1 + (1 + (1 + 0)) := by norm_num
          _ ≤ 1 + (1 + (1 + q.cost)) := by gcongr; exact bot_le
      exact_mod_cast this

end Cslib.Planning.PancakeGaps
