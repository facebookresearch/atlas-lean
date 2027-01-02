/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.Strips.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A STRIPS task whose shortest plan counts through all states of its atoms

How long can the shortest plan of a small planning task be? Take $n$ atoms, read as the bits of a
number, and $n$ operators: operator $k$ requires the bits $0, \dots, k - 1$ present and bit $k$
absent, adds bit $k$ and deletes the bits $0, \dots, k - 1$. From no bit to every bit, an applicable
operator adds exactly $1$ to the number, so every plan has at least $2^n - 1$ steps, and counting
from $0$ to $2^n - 1$ is a plan of exactly that length. In each state at most one operator is
applicable, so exactly one plan reaches the goal with every operator applicable at its turn. For $n
= 0$ the empty plan reaches the goal.

**Setting.** Tasks, operators and plans are those of `Task`, `Operator`, `Task.ValidPlan` and
`Task.Executes`. A valid plan is read in the total semantics, where an inapplicable operator leaves
the state unchanged; in a strict execution every operator must be applicable. The number of a
state is $\sum_{b} 2^b$ over its bits $b$.

* `counterOp`, `counterTask`: the operators and the task of the binary counter on $n$ bits.
* `value_apply`: an applicable operator adds exactly $1$ to the number of the state.
* `isLeast_length`: the least length of a valid plan is $2^n - 1$.
* `existsUnique_strict`: exactly one plan in which every operator is applicable reaches the goal.

## References

* C. Bäckström and B. Nebel, *Complexity results for SAS⁺ planning*, Computational Intelligence 11
  (1995).
-/

@[expose] public section

namespace Cslib.Planning.Strips.BinaryCounter

open Finset

/-- **Operator $k$ of the binary counter on $n$ bits: with the bits below $k$ present and bit $k$
absent, add bit $k$ and delete the bits below $k$.** For $k < n$, the operator whose positive
preconditions and deleted atoms are the bits $j < k$, and whose negative precondition and added atom
are the bit $k$.

Source: in substance, C. Bäckström and B. Nebel, *Complexity results for SAS⁺ planning*,
Computational Intelligence 11 (1995); introduced here as notation. -/
def counterOp (n : ℕ) (k : Fin n) : Operator (Fin n) where
  prePos := univ.filter (· < k)
  preNeg := {k}
  add := {k}
  del := univ.filter (· < k)

/-- **The binary counter on $n$ bits as a STRIPS task: from no bit to every bit, with the $n$
counter operators.** The initial state is empty, the positive goal is every bit, the negative goal
is empty and the operators are those of the counter, in the order of $k$.

Source: introduced here as notation. -/
def counterTask (n : ℕ) : Task (Fin n) where
  init := ∅
  goalPos := univ
  goalNeg := ∅
  ops := List.ofFn (counterOp n)

-- The powers of two below `2 ^ j` add up to `2 ^ j - 1`.
private theorem sum_range_two_pow (j : ℕ) : ∑ m ∈ range j, 2 ^ m + 1 = 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ, pow_succ]; omega

-- The bits below `k` are worth `2 ^ k - 1` together.
private theorem sum_lt (n : ℕ) (k : Fin n) :
    ∑ b ∈ univ.filter (· < k), 2 ^ b.val + 1 = 2 ^ k.val := by
  have : (univ.filter (· < k)).map Fin.valEmbedding = range k.val := by
    ext m
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    exact ⟨fun ⟨b, hb, hbm⟩ => hbm ▸ hb, fun hm => ⟨⟨m, by omega⟩, hm, rfl⟩⟩
  have h := sum_map (univ.filter (· < k)) Fin.valEmbedding (fun m => 2 ^ m)
  simp only [Fin.valEmbedding_apply] at h
  rw [← h, this]
  exact sum_range_two_pow k.val

/-- **An applicable counter operator adds exactly $1$ to the number written by the bits.** For an
operator $k$ of the counter applicable in a state $s$, the number $\sum_{b} 2^b$ of the bits of the
new state is that of $s$ plus $1$. An inapplicable operator leaves the state unchanged in the total
semantics.

Source: derived here. -/
theorem value_apply {n : ℕ} {k : Fin n} {s : Finset (Fin n)}
    (hs : (counterOp n k).applicable s) :
    ∑ b ∈ (counterOp n k).apply s, 2 ^ b.val = ∑ b ∈ s, 2 ^ b.val + 1 := by
  obtain ⟨hpre, hneg⟩ := hs
  simp only [counterOp, disjoint_singleton_left] at hpre hneg
  have happly : (counterOp n k).apply s = insert k (s \ univ.filter (· < k)) := by
    ext b
    simp only [Operator.apply, counterOp, mem_sdiff, mem_union, mem_singleton, mem_filter,
      mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨h | rfl, hb⟩
      · exact Or.inr ⟨h, hb⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨h, hb⟩)
      · exact ⟨Or.inr rfl, lt_irrefl _⟩
      · exact ⟨Or.inl h, hb⟩
  rw [happly, sum_insert (fun h => hneg (mem_sdiff.1 h).1)]
  have hsplit := sum_sdiff hpre (f := fun b : Fin n => 2 ^ b.val)
  have := sum_lt n k
  omega

-- Strict executions compose.
private theorem executes_append {n : ℕ} {s t u : Finset (Fin n)} {p q : List (Operator (Fin n))}
    (h1 : (counterTask n).Executes s p t) (h2 : (counterTask n).Executes t q u) :
    (counterTask n).Executes s (p ++ q) u := by
  induction h1 with
  | nil => exact h2
  | cons hmem happ _ ih => exact Task.Executes.cons hmem happ (ih h2)

-- For `m ≤ n`, the plan that writes the bits below `m` from a state without them, each step
-- applicable; for `m > n` it is empty.
private def fill (n : ℕ) : ℕ → List (Operator (Fin n))
  | 0 => []
  | m + 1 => if h : m < n then fill n m ++ counterOp n ⟨m, h⟩ :: fill n m else []

-- The bits below `m`.
private def low (n m : ℕ) : Finset (Fin n) := univ.filter (·.val < m)

-- From a state without the bits below `m ≤ n`, the plan `fill n m` writes them, strictly.
private theorem executes_fill (n : ℕ) : ∀ m ≤ n, ∀ s : Finset (Fin n), Disjoint s (low n m) →
    (counterTask n).Executes s (fill n m) (s ∪ low n m) := by
  intro m
  induction m with
  | zero =>
    intro _ s _
    simp [fill, low, Task.Executes.nil]
  | succ m ih =>
    intro hm s hs
    have hmn : m < n := by omega
    simp only [fill, hmn, dite_true]
    have hs' : Disjoint s (low n m) :=
      disjoint_of_subset_right (fun b => by simp [low]; omega) hs
    have hm_s : (⟨m, hmn⟩ : Fin n) ∉ s := fun h =>
      disjoint_left.1 hs h (by simp [low])
    have h1 := ih (by omega) s hs'
    have happ : (counterOp n ⟨m, hmn⟩).applicable (s ∪ low n m) := by
      refine ⟨fun b hb => ?_, ?_⟩
      · simp only [counterOp, mem_filter, mem_univ, true_and, Fin.lt_def] at hb
        exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hb⟩)
      · simp only [counterOp, disjoint_singleton_left, mem_union, not_or]
        exact ⟨hm_s, by simp [low]⟩
    have happly : (counterOp n ⟨m, hmn⟩).apply (s ∪ low n m) = insert ⟨m, hmn⟩ s := by
      ext b
      simp only [Operator.apply, counterOp, mem_sdiff, mem_union, mem_singleton, mem_filter,
        mem_univ, true_and, mem_insert, low, Fin.lt_def]
      constructor
      · rintro ⟨(h | h) | rfl, hb⟩
        · exact Or.inr h
        · omega
        · exact Or.inl rfl
      · rintro (rfl | h)
        · exact ⟨Or.inr rfl, lt_irrefl _⟩
        · refine ⟨Or.inl (Or.inl h), fun hb => ?_⟩
          exact disjoint_left.1 hs h (by simp [low]; omega)
    have hs2 : Disjoint (insert ⟨m, hmn⟩ s) (low n m) := by
      rw [disjoint_insert_left]
      exact ⟨by simp [low], hs'⟩
    have h2 := ih (by omega) _ hs2
    have hunion : insert ⟨m, hmn⟩ s ∪ low n m = s ∪ low n (m + 1) := by
      ext b
      simp only [mem_union, mem_insert, low, mem_filter, mem_univ, true_and, Fin.ext_iff]
      by_cases hb : b ∈ s
      · simp [hb]
      · simp only [hb, or_false, false_or]
        omega
    rw [hunion] at h2
    refine executes_append h1 ?_
    refine Task.Executes.cons (List.mem_ofFn.2 ⟨_, rfl⟩) happ ?_
    rw [happly]
    exact h2

-- For `m ≤ n` the plan `fill n m` has `2 ^ m - 1` operators.
private theorem length_fill (n : ℕ) : ∀ m ≤ n, (fill n m).length + 1 = 2 ^ m := by
  intro m
  induction m with
  | zero => intro _; simp [fill]
  | succ m ih =>
    intro hm
    have hmn : m < n := by omega
    simp only [fill, hmn, dite_true, List.length_append, List.length_cons]
    have := ih (by omega)
    rw [pow_succ]
    omega

-- Every operator of the task is one of the counter operators.
private theorem eq_counterOp {n : ℕ} {op : Operator (Fin n)} (h : op ∈ (counterTask n).ops) :
    ∃ k, op = counterOp n k := by
  obtain ⟨k, hk⟩ := List.mem_ofFn.1 h
  exact ⟨k, hk.symm⟩

-- The number written by the bits of a state.
private def value {n : ℕ} (s : Finset (Fin n)) : ℕ := ∑ b ∈ s, 2 ^ b.val

-- Along a total execution the number written grows by at most one per operator.
private theorem value_le {n : ℕ} {s t : Finset (Fin n)} {p : List (Operator (Fin n))}
    (h : (counterTask n).ResultExecutes s p t) : value t ≤ value s + p.length := by
  induction h with
  | nil => simp
  | @cons s s' op plan hmem _ ih =>
    obtain ⟨k, rfl⟩ := eq_counterOp hmem
    have hstep : value ((counterOp n k).result s) ≤ value s + 1 := by
      by_cases happ : (counterOp n k).applicable s
      · rw [Operator.result_eq_apply_of_applicable _ _ happ]
        exact (value_apply happ).le
      · rw [Operator.result_eq_self_of_not_applicable _ _ happ]
        omega
    simp only [List.length_cons]
    omega

-- The goal states are the state with every bit.
private theorem isGoalState_iff {n : ℕ} {t : Finset (Fin n)} :
    (counterTask n).IsGoalState t ↔ t = univ := by
  simp only [Task.IsGoalState, counterTask, disjoint_empty_left, and_true]
  exact ⟨fun h => eq_univ_of_forall fun b => h (mem_univ b), fun h => h ▸ subset_refl _⟩

-- All the bits together are worth `2 ^ n - 1`.
private theorem value_univ (n : ℕ) : value (univ : Finset (Fin n)) + 1 = 2 ^ n := by
  rw [value, Fin.sum_univ_eq_sum_range (fun m => 2 ^ m), sum_range_two_pow]

-- The bits below `n` are all the bits.
private theorem low_self (n : ℕ) : low n n = univ := by
  ext b
  simp [low]

/-- **For every $n$ the counter task with $n$ atoms and $n$ operators has a shortest valid plan of
$2^n - 1$ operators.** Valid plans are read in the total semantics, where an inapplicable operator
leaves the state unchanged: some valid plan has $2^n - 1$ operators, and every valid plan has at
least $2^n - 1$. For $n = 0$ the empty plan is valid.

Source: in substance, C. Bäckström and B. Nebel, *Complexity results for SAS⁺ planning*,
Computational Intelligence 11 (1995). Derived here: this statement. -/
theorem isLeast_length (n : ℕ) :
    IsLeast {L | ∃ plan, (counterTask n).ValidPlan plan ∧ plan.length = L} (2 ^ n - 1) := by
  refine ⟨⟨fill n n, ⟨univ, ?_, isGoalState_iff.2 rfl⟩, ?_⟩, ?_⟩
  · have h := executes_fill n n le_rfl ∅ (disjoint_empty_left _)
    rw [empty_union, low_self] at h
    exact h.toResultExecutes
  · have := length_fill n n le_rfl
    omega
  · rintro L ⟨plan, ⟨t, hex, hgoal⟩, rfl⟩
    rw [isGoalState_iff] at hgoal
    subst hgoal
    have h1 := value_le hex
    have h2 := value_univ n
    have h0 : value (counterTask n).init = 0 := by simp [counterTask, value]
    omega

-- In each state at most one operator is applicable, none in the state with every bit.
private theorem eq_of_applicable {n : ℕ} {s : Finset (Fin n)} {k l : Fin n}
    (hk : (counterOp n k).applicable s) (hl : (counterOp n l).applicable s) : k = l := by
  obtain ⟨hk1, hk2⟩ := hk
  obtain ⟨hl1, hl2⟩ := hl
  simp only [counterOp, disjoint_singleton_left] at hk1 hk2 hl1 hl2
  rcases lt_trichotomy k l with h | h | h
  · exact absurd (hl1 (by simp [h])) hk2
  · exact h
  · exact absurd (hk1 (by simp [h])) hl2

-- Two strict plans from the same state to the goal are equal.
private theorem eq_of_executes {n : ℕ} {s t t' : Finset (Fin n)} {p q : List (Operator (Fin n))}
    (hp : (counterTask n).Executes s p t) (ht : t = univ) (hq : (counterTask n).Executes s q t')
    (ht' : t' = univ) : p = q := by
  induction hp generalizing q with
  | nil =>
    cases hq with
    | nil => rfl
    | cons hmem happ _ =>
      obtain ⟨k, rfl⟩ := eq_counterOp hmem
      exact absurd (ht ▸ mem_univ k) (disjoint_singleton_left.1 happ.2)
  | @cons s s'' op plan hmem happ _ ih =>
    cases hq with
    | nil =>
      obtain ⟨k, rfl⟩ := eq_counterOp hmem
      exact absurd (ht' ▸ mem_univ k) (disjoint_singleton_left.1 happ.2)
    | cons hmem' happ' hq' =>
      obtain ⟨k, rfl⟩ := eq_counterOp hmem
      obtain ⟨l, rfl⟩ := eq_counterOp hmem'
      obtain rfl := eq_of_applicable happ happ'
      rw [ih ht hq']

/-- **Exactly one plan in which every operator is applicable takes the binary counter from no bit to
every bit.** There is a unique list of operators of the task whose strict execution from the empty
state, with every operator applicable at its turn, ends in a goal state.

Source: derived here. -/
theorem existsUnique_strict (n : ℕ) :
    ∃! plan, ∃ s, (counterTask n).Executes (counterTask n).init plan s ∧
      (counterTask n).IsGoalState s := by
  refine ⟨fill n n, ⟨univ, ?_, isGoalState_iff.2 rfl⟩, ?_⟩
  · have h := executes_fill n n le_rfl ∅ (disjoint_empty_left _)
    rwa [empty_union, low_self] at h
  · rintro q ⟨t, hq, hgoal⟩
    have h := executes_fill n n le_rfl ∅ (disjoint_empty_left _)
    rw [empty_union, low_self] at h
    exact (eq_of_executes h rfl hq (isGoalState_iff.1 hgoal)).symm

end Cslib.Planning.Strips.BinaryCounter
