/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Transcriptomics.SplicingGraphBinPacking
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for coverage bin packing on a splicing graph

A splicing graph on `Fin 4` with read counts `5` on `0 → 1` and `1 → 3` and `3` on `0 → 2` and
`2 → 3` (source `0`, sink `3`), and read counts on a directed `2`-cycle whose junction graph is
not an `s`-`t` DAG. Packing instances: two bins of capacities `4, 3` with three items of sizes
`1, 2, 3`, where the map `![0, 0, 1]` packs sizes `3, 3` (objective `1`) and the map
`![1, 0, 0]` packs sizes `5, 1` (objective `5`); two bins of capacities `1, 2` with two items
of sizes `1, 2`, where the identity map is optimal (objective `0`) and the swap is not
(objective `2`); and one bin of capacity `3` with two items of sizes `1, 2`, where the
linearized objective with products on `j ≤ k` and zeros on `j > k` agrees with the quadratic
objective. Every definition is checked by unfolding, with positive and negative instances,
including a matrix and linearized points that fail exactly one clause, an optimum of positive
objective, and infeasible points of objective `0` that are not optimal.
-/

@[expose] public section

namespace DomainsTest.Biology.Transcriptomics.SplicingGraphBinPacking

open Domains.Biology.Transcriptomics.SplicingGraphBinPacking Finset
open MathlibExt.Combinatorics.Digraph.SafeSequences (IsSTDAG)

/-! ### A splicing graph -/

/-- Read counts on the diamond: `5` on `0 → 1` and `1 → 3`, `3` on `0 → 2` and `2 → 3`. -/
def counts : Fin 4 → Fin 4 → ℕ :=
  ![![0, 5, 3, 0], ![0, 0, 0, 5], ![0, 0, 0, 3], ![0, 0, 0, 0]]

instance : DecidableRel (junctionGraph counts).Adj := fun a b =>
  inferInstanceAs (Decidable (0 < counts a b))

/-- The junction graph has the arc `0 → 1` (count `5`) and not `1 → 0` or `0 → 3` (count `0`). -/
example : (junctionGraph counts).Adj 0 1 ∧ ¬ (junctionGraph counts).Adj 1 0 ∧
    ¬ (junctionGraph counts).Adj 0 3 := by
  decide

/-- The identity order of `Fin 4` as a bijection onto positions. -/
def idOrder : Fin 4 ≃ Fin (Fintype.card (Fin 4)) := finCongr (Fintype.card_fin 4).symm

/-- The identity order is a topological order of the junction graph. -/
theorem idOrder_isTopologicalOrder : (junctionGraph counts).IsTopologicalOrder idOrder := by
  unfold Digraph.IsTopologicalOrder
  decide

/-- Non-vacuity witness: the read counts on the diamond with source `0` and sink `3` form a
splicing graph. -/
def diamond : SplicingGraph (Fin 4) where
  weight := counts
  source := 0
  sink := 3
  isSTDAG := by
    refine ⟨idOrder_isTopologicalOrder.isAcyclic, fun v => ?_, fun v => ?_⟩
    · have h01 : (junctionGraph counts).Adj 0 1 := by decide
      have h02 : (junctionGraph counts).Adj 0 2 := by decide
      have h13 : (junctionGraph counts).Adj 1 3 := by decide
      fin_cases v
      · exact .refl
      · exact .single h01
      · exact .single h02
      · exact (Relation.ReflTransGen.single h01).tail h13
    · have h01 : (junctionGraph counts).Adj 0 1 := by decide
      have h13 : (junctionGraph counts).Adj 1 3 := by decide
      have h23 : (junctionGraph counts).Adj 2 3 := by decide
      fin_cases v
      · exact (Relation.ReflTransGen.single h01).tail h13
      · exact .single h13
      · exact .single h23
      · exact .refl

/-- Read counts on the directed `2`-cycle `0 → 1 → 0`. -/
def cycleCounts : Fin 2 → Fin 2 → ℕ := ![![0, 1], ![1, 0]]

/-- The junction graph of the `2`-cycle has a directed cycle, so it is not an `s`-`t` DAG and the
counts form no splicing graph with source `0` and sink `1`. -/
example : ¬ IsSTDAG (junctionGraph cycleCounts) 0 1 := by
  intro h
  have h01 : (junctionGraph cycleCounts).Adj 0 1 := show 0 < cycleCounts 0 1 by decide
  have h10 : (junctionGraph cycleCounts).Adj 1 0 := show 0 < cycleCounts 1 0 by decide
  exact h.isAcyclic 0 ((Relation.TransGen.single h01).tail h10)

/-- The cut set at the gap `2` of the identity order: the source is first, the sink is last, and
the arcs `0 → 2` and `1 → 3` crossing the gap form a maximal incompatible arc set. -/
example := diamond.gapArcs_maximal idOrder_isTopologicalOrder (i := 2) (by decide) (by decide)

/-- The arc `0 → 2` crosses the gap `2` and `0 → 1` does not. -/
example : ((0 : Fin 4), (2 : Fin 4)) ∈ (junctionGraph diamond.weight).gapArcs idOrder 2 ∧
    ((0 : Fin 4), (1 : Fin 4)) ∉ (junctionGraph diamond.weight).gapArcs idOrder 2 := by
  refine ⟨show _ ∧ _ ∧ _ from ⟨show 0 < counts 0 2 by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨h₁, h₂, h₃⟩
  revert h₃
  decide

/-! ### Packing objective and assignments -/

/-- Capacities `4, 3`. -/
def cap : Fin 2 → ℝ := ![4, 3]

/-- Sizes `1, 2, 3`. -/
def size : Fin 3 → ℝ := ![1, 2, 3]

/-- Items `0, 1` into bin `0` and item `2` into bin `1`. -/
def f₁ : Fin 3 → Fin 2 := ![0, 0, 1]

/-- Item `0` into bin `1` and items `1, 2` into bin `0`. -/
def f₂ : Fin 3 → Fin 2 := ![1, 0, 0]

/-- Items `0` into bin `0` and items `1, 2` into bin `1`. -/
def f₃ : Fin 3 → Fin 2 := ![0, 1, 1]

/-- The matrix of `f₁` has `1` where item `1` goes to bin `0` and `0` for bin `1`. -/
example : assignmentMatrix f₁ 0 1 = 1 ∧ assignmentMatrix f₁ 1 1 = 0 ∧
    assignmentMatrix f₁ 1 2 = 1 := by
  simp [assignmentMatrix, f₁]

/-- The map `f₁` packs sizes `3` and `3` into capacities `4` and `3`: objective
`(4 - 3) ^ 2 + (3 - 3) ^ 2 = 1`. -/
example : packingObjective cap size (assignmentMatrix f₁) = 1 := by
  simp [packingObjective, assignmentMatrix, Fin.sum_univ_succ, cap, size, f₁]
  norm_num

/-- The map `f₂` overfills bin `0` (size `5`) and underfills bin `1` (size `1`): objective
`(4 - 5) ^ 2 + (3 - 1) ^ 2 = 5`. -/
example : packingObjective cap size (assignmentMatrix f₂) = 5 := by
  simp [packingObjective, assignmentMatrix, Fin.sum_univ_succ, cap, size, f₂]
  norm_num

/-- The zero matrix packs nothing: objective `4 ^ 2 + 3 ^ 2 = 25`. -/
example : packingObjective cap size 0 = 25 := by
  simp [packingObjective, Fin.sum_univ_succ, cap]
  norm_num

/-- The objective of the matrix of `f₂` in the per-bin form. -/
example : packingObjective cap size (assignmentMatrix f₂) =
    ∑ i, (cap i - ∑ j ∈ univ.filter (fun j => f₂ j = i), size j) ^ 2 :=
  packingObjective_assignmentMatrix cap size f₂

/-- The matrix of `f₁` is a feasible assignment when every bin needs one item. -/
theorem isPackingAssignment_f₁ : IsPackingAssignment (fun _ => 1) (assignmentMatrix f₁) := by
  refine ⟨fun i j => ?_, fun j => ?_, fun i => ?_⟩
  · unfold assignmentMatrix
    split_ifs <;> simp
  · fin_cases j <;> simp [assignmentMatrix, Fin.sum_univ_succ, f₁]
  · fin_cases i <;> simp only [Fin.sum_univ_three] <;> simp [assignmentMatrix, f₁]

/-- The zero matrix is not feasible: item `0` is in no bin. -/
example : ¬ IsPackingAssignment (fun _ => 1) (0 : Fin 2 → Fin 3 → ℝ) := fun h => by
  have := h.2.1 0
  simp at this

/-- The all-ones matrix is not feasible: item `0` is in both bins. -/
example : ¬ IsPackingAssignment (fun _ => 1) (fun (_ : Fin 2) (_ : Fin 3) => (1 : ℝ)) :=
  fun h => by
    have := h.2.1 0
    simp at this

/-- The matrix with every entry `1 / 2` meets both sum constraints but is not `0`-`1`. -/
example : ¬ IsPackingAssignment (fun _ => 1) (fun (_ : Fin 2) (_ : Fin 3) => (1 / 2 : ℝ)) :=
  fun h => by
    rcases h.1 0 0 with h0 | h0 <;> norm_num at h0

/-- The matrix with every entry `1 / 2` has column sums `1` and row sums `3 / 2 ≥ 1`. -/
example : (∀ _ : Fin 3, ∑ _ : Fin 2, (1 / 2 : ℝ) = 1) ∧
    (∀ _ : Fin 2, (1 : ℝ) ≤ ∑ _ : Fin 3, 1 / 2) := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [Fin.sum_univ_two, Fin.sum_univ_three] <;>
    norm_num

/-- The map sending every item to bin `0` leaves bin `1` empty, so its matrix is infeasible when
every bin needs one item. -/
example : ¬ IsPackingAssignment (fun _ => 1) (assignmentMatrix (fun _ : Fin 3 => (0 : Fin 2))) :=
  fun h => by
    have := h.2.2 1
    simp only [Fin.sum_univ_three] at this
    simp [assignmentMatrix] at this
    norm_num at this

/-- With lower bounds `2, 1` (the trap-vertex program), `f₁` is feasible (two items in bin `0`)
and `f₃` is not (one item in bin `0`). -/
example : IsPackingAssignment ![2, 1] (assignmentMatrix f₁) ∧
    ¬ IsPackingAssignment ![2, 1] (assignmentMatrix f₃) := by
  refine ⟨⟨isPackingAssignment_f₁.1, isPackingAssignment_f₁.2.1, fun i => ?_⟩, fun h => ?_⟩
  · fin_cases i
    · simp only [Fin.sum_univ_three]
      simp [assignmentMatrix, f₁]
      norm_num
    · simp only [Fin.sum_univ_three]
      simp [assignmentMatrix, f₁]
  · have := h.2.2 0
    simp only [Fin.sum_univ_three] at this
    simp [assignmentMatrix, f₃] at this

/-- The characterization recovers a map with the required item counts. -/
example : ∃ f : Fin 3 → Fin 2, assignmentMatrix f₁ = assignmentMatrix f ∧
    ∀ i, (fun _ => 1) i ≤ (univ.filter fun j => f j = i).card :=
  isPackingAssignment_iff.mp isPackingAssignment_f₁

/-- The map `f₁` is surjective, so its matrix is feasible by the surjectivity criterion. -/
example : IsPackingAssignment (fun _ => 1) (assignmentMatrix f₁) :=
  isPackingAssignment_one_iff.mpr ⟨f₁, fun i => by fin_cases i <;> decide, rfl⟩

/-! ### Optimal packings -/

/-- Capacities `1, 2`. -/
def cap₂ : Fin 2 → ℝ := ![1, 2]

/-- Sizes `1, 2`. -/
def size₂ : Fin 2 → ℝ := ![1, 2]

/-- The matrix of the identity map. -/
def xId : Fin 2 → Fin 2 → ℝ := assignmentMatrix ![0, 1]

/-- The matrix of the swap. -/
def xSwap : Fin 2 → Fin 2 → ℝ := assignmentMatrix ![1, 0]

theorem objective_xId : packingObjective cap₂ size₂ xId = 0 := by
  simp [packingObjective, xId, assignmentMatrix, Fin.sum_univ_succ, cap₂, size₂]

theorem objective_xSwap : packingObjective cap₂ size₂ xSwap = 2 := by
  simp [packingObjective, xSwap, assignmentMatrix, Fin.sum_univ_succ, cap₂, size₂]
  norm_num

theorem isPackingAssignment_xId : IsPackingAssignment (fun _ => 1) xId := by
  refine ⟨fun i j => ?_, fun j => ?_, fun i => ?_⟩
  · unfold xId assignmentMatrix
    split_ifs <;> simp
  · fin_cases j <;> simp [xId, assignmentMatrix, Fin.sum_univ_succ]
  · fin_cases i <;> simp only [Fin.sum_univ_two] <;> simp [xId, assignmentMatrix]

theorem isPackingAssignment_xSwap : IsPackingAssignment (fun _ => 1) xSwap := by
  refine ⟨fun i j => ?_, fun j => ?_, fun i => ?_⟩
  · unfold xSwap assignmentMatrix
    split_ifs <;> simp
  · fin_cases j <;> simp [xSwap, assignmentMatrix, Fin.sum_univ_succ]
  · fin_cases i <;> simp only [Fin.sum_univ_two] <;> simp [xSwap, assignmentMatrix]

/-- The identity map fills both bins exactly, so it is optimal. -/
theorem isOptimalPacking_xId : IsOptimalPacking (fun _ => 1) cap₂ size₂ xId := by
  refine ⟨isPackingAssignment_xId, fun x' _ => ?_⟩
  rw [objective_xId]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- The swap is feasible but not optimal: the identity has a smaller objective. -/
example : ¬ IsOptimalPacking (fun _ => 1) cap₂ size₂ xSwap := fun h => by
  have := h.2 xId isPackingAssignment_xId
  rw [objective_xSwap, objective_xId] at this
  norm_num at this

/-! ### The linearized program -/

/-- Capacity `3`. -/
def cap₁ : Fin 1 → ℝ := ![3]

/-- Both items in the single bin. -/
def xOne : Fin 1 → Fin 2 → ℝ := assignmentMatrix ![0, 0]

/-- Products of `xOne` for `j ≤ k`, and `0` for `j > k`. -/
def yUpper : Fin 1 → Fin 2 → Fin 2 → ℝ := fun i j k => if j ≤ k then xOne i j * xOne i k else 0

/-- With the product variables read at `(min j k, max j k)`, the linearized objective of
`yUpper` is `9 - 2 · 3 · 3 + (1 + 2 + 2 + 4) = 0`, the quadratic objective `(3 - 3) ^ 2`. -/
example : linearObjective cap₁ size₂ xOne yUpper = 0 ∧ packingObjective cap₁ size₂ xOne = 0 := by
  constructor
  · simp [linearObjective, yUpper, xOne, assignmentMatrix, Fin.sum_univ_succ, cap₁, size₂]
    norm_num
  · simp [packingObjective, xOne, assignmentMatrix, Fin.sum_univ_succ, cap₁, size₂]
    norm_num

/-- With all product variables `0`, the linearized objective is `9 - 18 = -9`. -/
example : linearObjective cap₁ size₂ xOne 0 = -9 := by
  simp [linearObjective, xOne, assignmentMatrix, Fin.sum_univ_succ, cap₁, size₂]
  norm_num

/-- `(xOne, yUpper)` is feasible for the linearized program. -/
theorem isLinearizedAssignment_yUpper : IsLinearizedAssignment (fun _ => 1) xOne yUpper := by
  refine ⟨⟨fun i j => ?_, fun j => ?_, fun i => ?_⟩, fun i j k hjk => ?_⟩
  · unfold xOne assignmentMatrix
    split_ifs <;> simp
  · fin_cases j <;> simp [xOne, assignmentMatrix]
  · fin_cases i
    simp only [Fin.sum_univ_two]
    simp [xOne, assignmentMatrix]
  · fin_cases i
    simp only [yUpper, hjk, ↓reduceIte]
    fin_cases j <;> fin_cases k <;> simp [xOne, assignmentMatrix]

/-- All product variables `0` violate `x i j + x i k - 1 ≤ y i j k` at `j = k = 0`. -/
example : ¬ IsLinearizedAssignment (fun _ => 1) xOne 0 := fun h => by
  have := (h.2 0 0 0 le_rfl).2.2.2
  simp [xOne, assignmentMatrix] at this
  norm_num at this

/-- Product variable `1` at `(0, 0, 1)` for the identity map violates `y i j k ≤ x i k`. -/
example : ¬ IsLinearizedAssignment (fun _ => 1) xId (fun _ _ _ => 1) := fun h => by
  have := (h.2 0 0 1 (by decide)).2.2.1
  simp [xId, assignmentMatrix] at this
  norm_num at this

/-- Product variable `1` at `(0, 0, 1)` for the swap violates `y i j k ≤ x i j`. -/
example : ¬ IsLinearizedAssignment (fun _ => 1) xSwap (fun _ _ _ => 1) := fun h => by
  have := (h.2 0 0 1 (by decide)).2.1
  simp [xSwap, assignmentMatrix] at this
  norm_num at this

/-- Product variables `-1 / 2` meet the three linear constraints on an empty bin but are not
`0`-`1`. -/
example : ¬ IsLinearizedAssignment (fun _ => 0) (assignmentMatrix (fun _ : Fin 2 => (0 : Fin 2)))
    (fun _ _ _ => -1 / 2) := fun h => by
  rcases (h.2 1 0 0 le_rfl).1 with h0 | h0 <;> norm_num at h0

/-- The feasibility of `(xOne, yUpper)` forces `y 0 0 1 = x 0 0 * x 0 1`. -/
example : yUpper 0 0 1 = xOne 0 0 * xOne 0 1 :=
  isLinearizedAssignment_yUpper.eq_mul (by decide)

/-- The products of the identity map give the optimal point of the linearized program. -/
theorem isOptimalLinearized_xId :
    IsOptimalLinearized (fun _ => 1) cap₂ size₂ xId fun i j k => xId i j * xId i k :=
  isOptimalLinearized_iff.mpr ⟨isOptimalPacking_xId, fun _ _ _ _ => rfl⟩

/-- The products of the swap are feasible but not optimal for the linearized program: the
identity has linear objective `0 < 2`. -/
example : ¬ IsOptimalLinearized (fun _ => 1) cap₂ size₂ xSwap fun i j k => xSwap i j * xSwap i k :=
  fun h => by
    have := h.2 xId _ (isLinearizedAssignment_mul isPackingAssignment_xId)
    simp only [linearObjective, xSwap, xId, assignmentMatrix, Fin.sum_univ_succ, cap₂,
      size₂] at this
    norm_num at this

/-- A junction with one read is an arc. -/
example : (junctionGraph cycleCounts).Adj 0 1 := by
  change 0 < cycleCounts 0 1
  decide

/-- Item `2` is in no bin; the entries are `0` or `1` and every bin holds an item. -/
example : ¬ IsPackingAssignment (fun _ => 1) (![![1, 0, 0], ![0, 1, 0]] : Fin 2 → Fin 3 → ℝ) :=
  fun h => by
    have := h.2.1 2
    simp [Fin.sum_univ_two] at this

/-- Only the `0`-`1` clause on `y` fails. -/
example : ¬ IsLinearizedAssignment (fun _ => 0) (assignmentMatrix (fun _ : Fin 2 => (0 : Fin 2)))
    (fun i _ _ => if i = 0 then 1 else -1 / 2) := fun h => by
  rcases (h.2 1 0 0 le_rfl).1 with h0 | h0 <;> norm_num at h0

/-- Only `y i j k ≤ x i j` fails, at `(1, 0, 1)`. -/
example : ¬ IsLinearizedAssignment (fun _ => 1) xId
    (fun i j k => if i = 1 ∧ j = 0 ∧ k = 1 then 1 else xId i j * xId i k) := fun h => by
  have := (h.2 1 0 1 (by decide)).2.1
  simp [xId, assignmentMatrix] at this
  norm_num at this

/-- Only `y i j k ≤ x i k` fails, at `(0, 0, 1)`. -/
example : ¬ IsLinearizedAssignment (fun _ => 1) xId
    (fun i j k => if i = 0 ∧ j = 0 ∧ k = 1 then 1 else xId i j * xId i k) := fun h => by
  have := (h.2 0 0 1 (by decide)).2.2.1
  simp [xId, assignmentMatrix] at this
  norm_num at this

/-- Only the diagonal entry `(0, 0, 0)` fails. -/
example : ¬ IsLinearizedAssignment (fun _ => 1) xOne
    (fun i j k => if j = 0 ∧ k = 0 then 0 else xOne i j * xOne i k) := fun h => by
  have := (h.2 0 0 0 le_rfl).2.2.2
  simp [xOne, assignmentMatrix] at this
  norm_num at this

/-- Only the assignment clause fails. -/
example : ¬ IsLinearizedAssignment (fun _ => 1) (0 : Fin 2 → Fin 2 → ℝ) 0 := fun h => by
  have := h.1.2.1 0
  simp at this

/-- An optimum with positive objective. -/
example : IsOptimalPacking (fun _ => 1) (![0] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) ![![1]] := by
  refine ⟨⟨fun i j => ?_, fun j => ?_, fun i => ?_⟩, fun xx hxx => ?_⟩
  · fin_cases i; fin_cases j; simp
  · fin_cases j; simp
  · fin_cases i; simp
  · have h1 : xx 0 0 = 1 := by simpa using hxx.2.1 0
    simp [packingObjective, h1]

/-- An infeasible matrix of objective `0` is not optimal. -/
example : ¬ IsOptimalPacking (fun _ => 1) cap₂ size₂ (![![1, 0], ![2, 0]] : Fin 2 → Fin 2 → ℝ) :=
  fun h => by
    rcases h.1.1 1 0 with h0 | h0 <;> norm_num at h0

/-- An infeasible pair of linear objective `0` is not optimal. -/
example : ¬ IsOptimalLinearized (fun _ => 1) (![0] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) ![![1]] 0 :=
  fun h => by
    have := (h.1.2 0 0 0 le_rfl).2.2.2
    norm_num at this

/-- A direct optimum of the linearized program. -/
example : IsOptimalLinearized (fun _ => 1) (![0] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) ![![1]]
    fun _ _ _ => 1 := by
  refine ⟨⟨⟨fun i j => ?_, fun j => ?_, fun i => ?_⟩, fun i j k _ => ?_⟩, fun xx yy h => ?_⟩
  · fin_cases i; fin_cases j; simp
  · fin_cases j; simp
  · fin_cases i; simp
  · fin_cases i; fin_cases j; fin_cases k; norm_num
  · have h1 : xx 0 0 = 1 := by simpa using h.1.2.1 0
    obtain ⟨-, h2, -, h3⟩ := h.2 0 0 0 le_rfl
    rw [h1] at h2 h3
    norm_num at h3
    have hy : yy 0 0 0 = 1 := le_antisymm h2 h3
    simp [linearObjective, hy]

end DomainsTest.Biology.Transcriptomics.SplicingGraphBinPacking
