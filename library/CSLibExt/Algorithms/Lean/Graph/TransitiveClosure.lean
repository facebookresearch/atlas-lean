/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import Cslib.Foundations.Data.List.IsChainFromTo
public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.FloydWarshall.Basic

/-!
# Boolean transitive closure

This is the saved-matrix dynamic program from CLRS4, Section 23.2.  One time unit is charged for
each cell assignment.  Matrix allocation, reads, equality tests, and Boolean operations are free
in this cost model.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.TransitiveClosure

open Cslib.Algorithms.Lean

private def initializeRow {n : Nat} (adjacency : Fin n → Fin n → Bool)
    (rowIndex : Fin n) : (columns : Nat) → columns ≤ n → TimeM Nat (Vector Bool columns)
  | 0, _ => pure #v[]
  | columns + 1, hcolumns => do
      let row ← initializeRow adjacency rowIndex columns (by omega)
      TimeM.tick 1
      let column : Fin n := ⟨columns, by omega⟩
      pure (row.push (decide (rowIndex = column) || adjacency rowIndex column))

private def buildInitial {n : Nat} (adjacency : Fin n → Fin n → Bool) :
    (rows : Nat) → rows ≤ n → TimeM Nat (Vector (Vector Bool n) rows)
  | 0, _ => pure #v[]
  | rows + 1, hrows => do
      let table ← buildInitial adjacency rows (by omega)
      let row ← initializeRow adjacency ⟨rows, by omega⟩ n (by omega)
      pure (table.push row)

private def buildStageRow {n : Nat} (previous : Vector (Vector Bool n) n)
    (pivot rowIndex : Fin n) :
    (columns : Nat) → columns ≤ n → TimeM Nat (Vector Bool columns)
  | 0, _ => pure #v[]
  | columns + 1, hcolumns => do
      let row ← buildStageRow previous pivot rowIndex columns (by omega)
      TimeM.tick 1
      let column : Fin n := ⟨columns, by omega⟩
      let value := (previous.get rowIndex).get column ||
        ((previous.get rowIndex).get pivot && (previous.get pivot).get column)
      pure (row.push value)

private def buildStage {n : Nat} (previous : Vector (Vector Bool n) n) (pivot : Fin n) :
    (rows : Nat) → rows ≤ n → TimeM Nat (Vector (Vector Bool n) rows)
  | 0, _ => pure #v[]
  | rows + 1, hrows => do
      let table ← buildStage previous pivot rows (by omega)
      let row ← buildStageRow previous pivot ⟨rows, by omega⟩ n (by omega)
      pure (table.push row)

private def runStages {n : Nat} (initial : Vector (Vector Bool n) n) :
    (pivots : Nat) → pivots ≤ n → TimeM Nat (Vector (Vector Bool n) n)
  | 0, _ => pure initial
  | pivots + 1, hpivots => do
      let previous ← runStages initial pivots (by omega)
      buildStage previous ⟨pivots, by omega⟩ n (by omega)

/-- **Staged transitive-closure computation.** Let $A$ be a Boolean adjacency matrix on the
vertices $0, \dots, n-1$ and let $k \le n$. The computation first builds the $n \times n$ Boolean
matrix $T^{(0)}$ whose entry $(i, j)$ is true exactly when $i = j$ or $A_{ij}$ is true. Then, for
$p = 0, \dots, k - 1$, it builds a new matrix $T^{(p+1)}$ from the saved matrix $T^{(p)}$ by
$T^{(p+1)}_{ij} = T^{(p)}_{ij} \lor (T^{(p)}_{ip} \land T^{(p)}_{pj})$, and it returns $T^{(k)}$.
One time unit is charged for each cell assignment. -/
@[no_expose]
def transitiveClosureStages {n : Nat} (adjacency : Fin n → Fin n → Bool)
    (pivots : Nat) (hpivots : pivots ≤ n) : TimeM Nat (Vector (Vector Bool n) n) := do
  let initial ← buildInitial adjacency n (by omega)
  runStages initial pivots hpivots

/-- **Saved-matrix transitive-closure algorithm.** Given a Boolean adjacency matrix $A$ on the
vertices $0, 1, \dots, n-1$, the algorithm first builds the matrix $t^{(0)}$ with $t^{(0)}_{ij}$
true exactly when $i = j$ or $A_{ij}$ is true. Then, for $k = 0, 1, \dots, n-1$ in turn, it
builds a new matrix $t^{(k+1)}$ with
$t^{(k+1)}_{ij} = t^{(k)}_{ij} \lor (t^{(k)}_{ik} \land t^{(k)}_{kj})$ for all $i, j$, reading
every operand from the saved matrix $t^{(k)}$, and it returns $t^{(n)}$. One time unit is
charged for each cell assignment; reads, Boolean operations and matrix allocation are free.

This is the saved-matrix recurrence of CLRS for the reflexive transitive closure. -/
@[no_expose]
def transitiveClosure {n : Nat} (adjacency : Fin n → Fin n → Bool) :
    TimeM Nat (Fin n → Fin n → Bool) := do
  let final ← transitiveClosureStages adjacency n (by omega)
  pure fun i j => (final.get i).get j

private lemma initializeRow_ret {n : Nat} (adjacency : Fin n → Fin n → Bool)
    (rowIndex : Fin n) (columns : Nat) (hcolumns : columns ≤ n)
    (column : Nat) (hcolumn : column < columns) :
    (initializeRow adjacency rowIndex columns hcolumns).ret[column] =
      (decide (rowIndex = (⟨column, by omega⟩ : Fin n)) ||
        adjacency rowIndex ⟨column, by omega⟩) := by
  induction columns with
  | zero => omega
  | succ columns ih =>
      simp only [initializeRow, TimeM.ret_bind, TimeM.ret_pure]
      by_cases hlt : column < columns
      · rw [Vector.getElem_push_lt hlt]
        exact ih (by omega) hlt
      · have hcolumn' : column = columns := by omega
        subst column
        rw [Vector.getElem_push_eq]

private lemma initializeRow_time {n : Nat} (adjacency : Fin n → Fin n → Bool)
    (rowIndex : Fin n) (columns : Nat) (hcolumns : columns ≤ n) :
    (initializeRow adjacency rowIndex columns hcolumns).time = columns := by
  induction columns with
  | zero => rfl
  | succ columns ih =>
      simp only [initializeRow, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      rw [ih (by omega)]
      omega

private lemma buildInitial_ret {n : Nat} (adjacency : Fin n → Fin n → Bool)
    (rows : Nat) (hrows : rows ≤ n) (row column : Nat)
    (hrow : row < rows) (hcolumn : column < n) :
    ((buildInitial adjacency rows hrows).ret[row])[column] =
      (decide ((⟨row, by omega⟩ : Fin n) = ⟨column, by omega⟩) ||
        adjacency ⟨row, by omega⟩ ⟨column, by omega⟩) := by
  induction rows with
  | zero => omega
  | succ rows ih =>
      simp only [buildInitial, TimeM.ret_bind, TimeM.ret_pure]
      by_cases hlt : row < rows
      · simp only [Vector.getElem_push_lt hlt]
        exact ih (by omega) hlt
      · have hrow' : row = rows := by omega
        subst row
        simp only [Vector.getElem_push_eq]
        exact initializeRow_ret adjacency ⟨rows, by omega⟩ n (by omega) column hcolumn

private lemma buildInitial_time {n : Nat} (adjacency : Fin n → Fin n → Bool)
    (rows : Nat) (hrows : rows ≤ n) :
    (buildInitial adjacency rows hrows).time = rows * n := by
  induction rows with
  | zero => simp [buildInitial]
  | succ rows ih =>
      simp only [buildInitial, TimeM.time_bind, TimeM.time_pure]
      rw [ih (by omega), initializeRow_time]
      simp [Nat.add_mul]

private lemma buildStageRow_ret {n : Nat} (previous : Vector (Vector Bool n) n)
    (pivot rowIndex : Fin n) (columns : Nat) (hcolumns : columns ≤ n)
    (column : Nat) (hcolumn : column < columns) :
    (buildStageRow previous pivot rowIndex columns hcolumns).ret[column] =
      ((previous.get rowIndex).get ⟨column, by omega⟩ ||
        ((previous.get rowIndex).get pivot &&
          (previous.get pivot).get ⟨column, by omega⟩)) := by
  induction columns with
  | zero => omega
  | succ columns ih =>
      simp only [buildStageRow, TimeM.ret_bind, TimeM.ret_pure]
      by_cases hlt : column < columns
      · rw [Vector.getElem_push_lt hlt]
        exact ih (by omega) hlt
      · have hcolumn' : column = columns := by omega
        subst column
        rw [Vector.getElem_push_eq]

private lemma buildStageRow_time {n : Nat} (previous : Vector (Vector Bool n) n)
    (pivot rowIndex : Fin n) (columns : Nat) (hcolumns : columns ≤ n) :
    (buildStageRow previous pivot rowIndex columns hcolumns).time = columns := by
  induction columns with
  | zero => rfl
  | succ columns ih =>
      simp only [buildStageRow, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      rw [ih (by omega)]
      omega

private lemma buildStage_ret {n : Nat} (previous : Vector (Vector Bool n) n)
    (pivot : Fin n) (rows : Nat) (hrows : rows ≤ n)
    (row column : Nat) (hrow : row < rows) (hcolumn : column < n) :
    ((buildStage previous pivot rows hrows).ret[row])[column] =
      ((previous.get ⟨row, by omega⟩).get ⟨column, by omega⟩ ||
        ((previous.get ⟨row, by omega⟩).get pivot &&
          (previous.get pivot).get ⟨column, by omega⟩)) := by
  induction rows with
  | zero => omega
  | succ rows ih =>
      simp only [buildStage, TimeM.ret_bind, TimeM.ret_pure]
      by_cases hlt : row < rows
      · simp only [Vector.getElem_push_lt hlt]
        exact ih (by omega) hlt
      · have hrow' : row = rows := by omega
        subst row
        simp only [Vector.getElem_push_eq]
        exact buildStageRow_ret previous pivot ⟨rows, by omega⟩ n (by omega) column hcolumn

private lemma buildStage_time {n : Nat} (previous : Vector (Vector Bool n) n)
    (pivot : Fin n) (rows : Nat) (hrows : rows ≤ n) :
    (buildStage previous pivot rows hrows).time = rows * n := by
  induction rows with
  | zero => simp [buildStage]
  | succ rows ih =>
      simp only [buildStage, TimeM.time_bind, TimeM.time_pure]
      rw [ih (by omega), buildStageRow_time]
      simp [Nat.add_mul]

private lemma runStages_time {n : Nat} (initial : Vector (Vector Bool n) n)
    (pivots : Nat) (hpivots : pivots ≤ n) :
    (runStages initial pivots hpivots).time = pivots * n * n := by
  induction pivots with
  | zero => simp [runStages]
  | succ pivots ih =>
      simp only [runStages, TimeM.time_bind]
      rw [ih (by omega), buildStage_time]
      simp [Nat.add_mul]

/-- **Initial matrix of the transitive-closure computation.** Let $A$ be a Boolean adjacency
matrix on the vertices $0, \dots, n-1$. For all vertices $i$ and $j$, the entry $(i, j)$ of the
matrix produced by the staged transitive-closure computation with no pivot stages is true if and
only if $i = j$ or $A_{ij}$ is true. -/
theorem transitiveClosureStages_zero_cell {n : Nat} (adjacency : Fin n → Fin n → Bool)
    (i j : Fin n) :
    ((transitiveClosureStages adjacency 0 (by omega)).ret.get i).get j =
      (decide (i = j) || adjacency i j) := by
  simp only [transitiveClosureStages, TimeM.ret_bind, runStages, TimeM.ret_pure]
  exact buildInitial_ret adjacency n (by omega) i.val j.val i.isLt j.isLt

/-- **Transition recurrence of the transitive-closure stages.** Let $A$ be a Boolean adjacency
matrix on the vertices $0, \dots, n-1$, and for $m \le n$ let $T^{(m)}$ be the matrix produced by
the staged transitive-closure computation on $A$ after its first $m$ pivot stages. For every
$k < n$ and all vertices $i$ and $j$,
$$T^{(k+1)}_{ij} = T^{(k)}_{ij} \lor \bigl(T^{(k)}_{ik} \land T^{(k)}_{kj}\bigr).$$

Every operand of stage $k + 1$ is read from the complete matrix saved after stage $k$. -/
theorem transitiveClosureStages_succ_cell {n : Nat} (adjacency : Fin n → Fin n → Bool)
    (k : Nat) (hk : k < n) (i j : Fin n) :
    let previous := (transitiveClosureStages adjacency k (by omega)).ret
    ((transitiveClosureStages adjacency (k + 1) (by omega)).ret.get i).get j =
      ((previous.get i).get j ||
        ((previous.get i).get ⟨k, hk⟩ && (previous.get ⟨k, hk⟩).get j)) := by
  simp only [transitiveClosureStages, TimeM.ret_bind, runStages]
  exact buildStage_ret
    (runStages (buildInitial adjacency n (by omega)).ret k (by omega)).ret
    ⟨k, hk⟩ n (by omega) i.val j.val i.isLt j.isLt

private lemma transitiveClosureStages_time_raw {n : Nat}
    (adjacency : Fin n → Fin n → Bool) (pivots : Nat) (hpivots : pivots ≤ n) :
    (transitiveClosureStages adjacency pivots hpivots).time = n * n + pivots * n * n := by
  simp only [transitiveClosureStages, TimeM.time_bind]
  rw [buildInitial_time, runStages_time]

/-- **Cost of initializing the transitive-closure matrix.** For every Boolean adjacency matrix on
$n$ vertices, the staged transitive-closure computation with no pivot stages (only the
initialization of the $n \times n$ matrix) charges exactly $n^2$ time units, one for each cell
assignment. -/
theorem transitiveClosure_initializations {n : Nat} (adjacency : Fin n → Fin n → Bool) :
    (transitiveClosureStages adjacency 0 (by omega)).time = n ^ 2 := by
  rw [transitiveClosureStages_time_raw]
  simp [pow_two]

/-- **Cost of one transition stage.** For every Boolean adjacency matrix on $n$ vertices and every
$k < n$, the time charged by the staged transitive-closure computation with $k + 1$ pivot stages
minus the time charged with $k$ pivot stages equals $n^2$: one time unit for each cell assignment
of the new stage. -/
theorem transitiveClosure_stage_assignments {n : Nat} (adjacency : Fin n → Fin n → Bool)
    (k : Nat) (hk : k < n) :
    (transitiveClosureStages adjacency (k + 1) (by omega)).time -
        (transitiveClosureStages adjacency k (by omega)).time = n ^ 2 := by
  rw [transitiveClosureStages_time_raw, transitiveClosureStages_time_raw]
  simp [pow_two, Nat.add_sub_add_left, Nat.add_mul]

/-- **Cost of the transition stages of transitive closure.** Charge one time unit for each cell
assignment. For every Boolean adjacency matrix on $n$ vertices, let $a$ be the cost of running the
initialization of the saved-matrix transitive-closure algorithm followed by all $n$ of its
stages, and let $b$ be the cost of running the initialization alone. Then $a - b = n^3$, where the
subtraction is subtraction of natural numbers, truncated at $0$. That is, the $n$ transition
stages together perform exactly $n^3$ cell assignments. -/
theorem transitiveClosure_transition_assignments {n : Nat}
    (adjacency : Fin n → Fin n → Bool) :
    (transitiveClosureStages adjacency n (by omega)).time -
        (transitiveClosureStages adjacency 0 (by omega)).time = n ^ 3 := by
  rw [transitiveClosureStages_time_raw, transitiveClosureStages_time_raw]
  simp [pow_succ, Nat.mul_assoc]

private def ReachesBelow {n : Nat} (adjacency : Fin n → Fin n → Bool) (k : Nat)
    (i j : Fin n) : Prop :=
  ∃ path, path.IsChainFromTo (fun a b => adjacency a b = true) i j ∧
    FloydWarshall.InternalVerticesBelow k path

private lemma ReachesBelow.succ {n k : Nat} {adjacency : Fin n → Fin n → Bool} {i j : Fin n}
    (h : ReachesBelow adjacency k i j) : ReachesBelow adjacency (k + 1) i j := by
  obtain ⟨path, hpath, hbelow⟩ := h
  exact ⟨path, hpath, fun v hv => Nat.lt_succ_of_lt (hbelow v hv)⟩

private lemma eq_last_or_lt_of_mem_tail {n k : Nat} {r : Fin n → Fin n → Prop}
    {path : List (Fin n)} {a b x : Fin n} (hpath : path.IsChainFromTo r a b)
    (hbelow : FloydWarshall.InternalVerticesBelow k path) (hx : x ∈ path.tail) :
    x = b ∨ x.val < k := by
  by_cases hxb : x = b
  · exact Or.inl hxb
  · refine Or.inr (hbelow x (List.mem_dropLast_of_mem_of_ne_getLast hx ?_))
    simpa only [List.getLast_tail, hpath.getLast_eq] using hxb

private lemma ReachesBelow.trans {n k : Nat} {adjacency : Fin n → Fin n → Bool}
    {i pivot j : Fin n} (hl : ReachesBelow adjacency k i pivot) (hpivot : pivot.val < k)
    (hr : ReachesBelow adjacency k pivot j) : ReachesBelow adjacency k i j := by
  obtain ⟨left, hleft, hleftBelow⟩ := hl
  obtain ⟨right, hright, hrightBelow⟩ := hr
  refine ⟨left ++ right.tail, hleft.append_tail hright, ?_⟩
  intro vertex hvertex
  rw [List.tail_append_of_ne_nil hleft.ne_nil] at hvertex
  by_cases h : right.tail = []
  · rw [h, List.append_nil] at hvertex
    exact hleftBelow vertex hvertex
  rw [List.dropLast_append_of_ne_nil h, List.mem_append] at hvertex
  rcases hvertex with hmem | hmem
  · rcases eq_last_or_lt_of_mem_tail hleft hleftBelow hmem with rfl | hlt
    · exact hpivot
    · exact hlt
  · exact hrightBelow vertex hmem

private lemma path_stage_zero_iff {n : Nat} (adjacency : Fin n → Fin n → Bool)
    (i j : Fin n) :
    (decide (i = j) || adjacency i j) = true ↔ ReachesBelow adjacency 0 i j := by
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (rfl | hedge)
    · exact ⟨[i], List.isChainFromTo_singleton, by simp [FloydWarshall.InternalVerticesBelow]⟩
    · exact ⟨[i, j], by simpa using hedge, by simp [FloydWarshall.InternalVerticesBelow]⟩
  · rintro ⟨path, hpath, hbelow⟩
    induction hpath using List.IsChainFromTo.head_induction_on with
    | h_refl => exact Or.inl rfl
    | @h_head a b c rest edge chain _ =>
      have hb : b ∈ rest := chain.head_eq ▸ List.head_mem chain.ne_nil
      rcases eq_last_or_lt_of_mem_tail (chain.cons (a := a) edge) hbelow hb with rfl | hlt
      · exact Or.inr edge
      · exact (Nat.not_lt_zero _ hlt).elim

private lemma path_stage_succ_iff {n k : Nat} (hk : k < n)
    (adjacency : Fin n → Fin n → Bool) (i j : Fin n) :
    ReachesBelow adjacency (k + 1) i j ↔ ReachesBelow adjacency k i j ∨
      (ReachesBelow adjacency k i ⟨k, hk⟩ ∧ ReachesBelow adjacency k ⟨k, hk⟩ j) := by
  constructor
  · rintro ⟨path, hpath, hbelow⟩
    induction hpath using List.IsChainFromTo.head_induction_on with
    | h_refl =>
      exact Or.inl ⟨_, List.isChainFromTo_singleton, by simp [FloydWarshall.InternalVerticesBelow]⟩
    | @h_head a b c rest edge chain ih =>
      have step : ReachesBelow adjacency k a b :=
        ⟨[a, b], by simpa using edge, by simp [FloydWarshall.InternalVerticesBelow]⟩
      have hb : b ∈ rest := chain.head_eq ▸ List.head_mem chain.ne_nil
      rcases eq_last_or_lt_of_mem_tail (chain.cons (a := a) edge) hbelow hb with rfl | hbound
      · exact Or.inl step
      have hrest : FloydWarshall.InternalVerticesBelow (k + 1) rest := by
        intro v hv
        rw [← List.tail_dropLast] at hv
        exact hbelow v (List.mem_of_mem_tail hv)
      specialize ih hrest
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hbound) with hlt | heq
      · exact ih.imp (step.trans hlt) (And.imp_left (step.trans hlt))
      · -- If the tail revisits the pivot, discard the loop back to it.
        have hpivot : b = ⟨k, hk⟩ := Fin.ext heq
        subst b
        exact Or.inr ⟨step, ih.elim id And.right⟩
  · rintro (hkeep | ⟨hleft, hright⟩)
    · exact hkeep.succ
    · exact hleft.succ.trans (Nat.lt_succ_self k) hright.succ

/-- **Invariant of the transitive-closure stages.** Let $A$ be a Boolean adjacency matrix of a
directed graph on the vertices $0, \dots, n-1$ and let $k \le n$. For all vertices $i$ and $j$, the
entry $(i, j)$ of the matrix produced by the staged transitive-closure computation after its first
$k$ pivot stages is true if and only if there are vertices $i = v_0, v_1, \dots, v_m = j$ with
$m \ge 0$ such that each $A_{v_t v_{t+1}}$ is true and every intermediate vertex
$v_1, \dots, v_{m-1}$ is less than $k$. -/
theorem transitiveClosureStages_cell_eq_true_iff {n : Nat}
    (adjacency : Fin n → Fin n → Bool) (pivots : Nat) (hpivots : pivots ≤ n)
    (i j : Fin n) :
    ((transitiveClosureStages adjacency pivots hpivots).ret.get i).get j = true ↔
      ∃ path, path.IsChainFromTo (fun a b => adjacency a b = true) i j ∧
        FloydWarshall.InternalVerticesBelow pivots path := by
  induction pivots generalizing i j with
  | zero =>
      rw [transitiveClosureStages_zero_cell]
      exact path_stage_zero_iff adjacency i j
  | succ pivots ih =>
      have hpivot : pivots < n := by omega
      rw [transitiveClosureStages_succ_cell adjacency pivots hpivot i j]
      simp only [Bool.or_eq_true, Bool.and_eq_true]
      rw [ih (by omega), ih (by omega), ih (by omega)]
      exact (path_stage_succ_iff hpivot adjacency i j).symm

/-- **Correctness of the transitive-closure algorithm.** Let $A$ be a Boolean adjacency matrix
of a directed graph on the vertices $0, \dots, n-1$. For all vertices $i$ and $j$, the entry
$(i, j)$ of the matrix returned by the transitive-closure algorithm on $A$ is true if and only if
$j$ is reachable from $i$ by a sequence of zero or more edges of the graph. -/
theorem transitiveClosure_cell_eq_true_iff {n : Nat}
    (adjacency : Fin n → Fin n → Bool) (i j : Fin n) :
    (transitiveClosure adjacency).ret i j = true ↔
      Relation.ReflTransGen (fun a b => adjacency a b = true) i j := by
  rw [show (transitiveClosure adjacency).ret i j =
      ((transitiveClosureStages adjacency n (by omega)).ret.get i).get j by rfl]
  rw [transitiveClosureStages_cell_eq_true_iff]
  constructor
  · rintro ⟨path, hpath, _⟩
    exact hpath.reflTransGen
  · intro hreach
    obtain ⟨path, hne, hchain, hhead, hlast⟩ :=
      List.exists_isChain_ne_nil_of_relationReflTransGen hreach
    refine ⟨path, ⟨hchain, hne, hhead, hlast⟩, ?_⟩
    intro vertex _
    exact vertex.isLt

/-- **Running time of the transitive-closure algorithm.** For every Boolean adjacency matrix on
$n$ vertices, the transitive-closure algorithm charges exactly $n^2 + n^3$ time units: $n^2$ cell
assignments to initialize the matrix and $n^2$ in each of the $n$ transition stages. -/
theorem transitiveClosure_time {n : Nat} (adjacency : Fin n → Fin n → Bool) :
    (transitiveClosure adjacency).time = n ^ 2 + n ^ 3 := by
  simp only [transitiveClosure, TimeM.time_bind, TimeM.time_pure]
  rw [transitiveClosureStages_time_raw]
  simp [pow_succ, Nat.mul_assoc]

/-- **Cost of transitive closure on the empty graph.** For the graph with no vertices, the
transitive-closure algorithm charges $0$ time units: it performs no cell assignments. -/
theorem transitiveClosure_time_zero (adjacency : Fin 0 → Fin 0 → Bool) :
    (transitiveClosure adjacency).time = 0 := by
  simpa using transitiveClosure_time adjacency

/-- **Cost of transitive closure on one vertex.** For every Boolean adjacency matrix on a single
vertex, the transitive-closure algorithm charges exactly $2$ time units: one cell assignment for
the initialization and one for the single transition stage. -/
theorem transitiveClosure_time_one (adjacency : Fin 1 → Fin 1 → Bool) :
    (transitiveClosure adjacency).time = 2 := by
  simpa using transitiveClosure_time adjacency

end Cslib.Algorithms.Lean.TransitiveClosure
