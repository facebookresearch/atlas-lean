/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.CNF.WeakRankPrinciple

namespace WeakRankPrincipleTest

open Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.WeakRank

private def leftMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![1, 2], ![3, 4]]

private def rightMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![5, 6], ![7, 8]]

private def values : InputVar 2 2 → ℤ :=
  Sum.elim (fun ik ↦ leftMatrix ik.1 ik.2) (fun kj ↦ rightMatrix kj.1 kj.2)

example : InputVar.toVar (.inl (0, 1) : InputVar 2 2) = .left 0 1 := rfl

example : InputVar.toVar (.inr (1, 0) : InputVar 2 2) = .right 1 0 := rfl

example : ∀ i j, MvPolynomial.eval values (rankSystem 2 (leftMatrix * rightMatrix) i j) = 0 :=
  (common_zero_iff _ _).mpr rfl

-- The row 1, column 0 dot product is 3 * 5 + 4 * 7 = 43, not 40.
private def wrongTarget : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![19, 22], ![40, 50]]

example : MvPolynomial.eval values (rankSystem 2 wrongTarget 1 0) = -3 := by
  rw [eval_rankSystem, Matrix.mul_apply, Fin.sum_univ_two]
  decide

example : ¬ ∀ i j, MvPolynomial.eval values (rankSystem 2 wrongTarget i j) = 0 := by
  intro h
  have he := congrFun (congrFun ((common_zero_iff _ _).mp h) (1 : Fin 2)) (0 : Fin 2)
  rw [Matrix.mul_apply, Fin.sum_univ_two] at he
  exact (by decide : (43 : ℤ) ≠ 40) he

-- Over a field the rank-two identity cannot have a width-one factorization.
example {K : Type*} [Field K] : ¬ ∃ v : InputVar 2 1 → K,
    ∀ i j, MvPolynomial.eval v (rankSystem 1 (1 : Matrix (Fin 2) (Fin 2) K) i j) = 0 :=
  no_common_zero_of_lt_rank _ (by rw [Matrix.rank_one, Fintype.card_fin]; decide)

-- A concrete assignment sets precisely the listed variables to true.
private def assignment (ones : List Var) (x : ℕ) : Bool :=
  (ones.map Var.index).contains x

private def cell (value : Bool) : Fin 1 → Fin 1 → Bool := fun _ _ ↦ value

private def oneInput : List Var := [.left 0 0, .right 0 0]
private def twoInputs : List Var := oneInput ++ [.left 0 1, .right 1 0]

-- Check actual clauses through the repository's CNF satisfaction relation.
private def checks (a : Nat → Bool) (φ : CNF) : Bool :=
  φ.all (fun clause ↦ clause.any (fun literal ↦ a literal.1 == literal.2))

private theorem checks_iff (a : Nat → Bool) (φ : CNF) :
    checks a φ = true ↔ φ.Satisfies a := by
  simp [checks, CNF.Satisfies, CNFClause.Satisfies, CNFLiteral.Satisfies]

private theorem rejects {a : Nat → Bool} {φ : CNF} (h : checks a φ = false) :
    ¬ φ.Satisfies a := by
  intro hs
  rw [(checks_iff a φ).mpr hs] at h
  cases h

-- The partial sum after a single active product remains odd at the second slot.
private def bambooWitness : List Var :=
  oneInput ++ [.product 0 0 0, .prefixSum 0 0 0, .prefixSum 0 0 1]

example : (bambooTree 2 (cell true)).Satisfies (assignment bambooWitness) :=
  (checks_iff _ _).mp (by decide)

-- Changing only the prescribed output must reject the same witness.
example : ¬ (bambooTree 2 (cell false)).Satisfies (assignment bambooWitness) :=
  rejects (by decide)

-- Dropping any one gate family would admit a separate invalid assignment.
example : ¬ (bambooTree 2 (cell false)).Satisfies (assignment oneInput) :=
  rejects (by decide)

example : ¬ (bambooTree 2 (cell false)).Satisfies (assignment (oneInput ++ [.product 0 0 0])) :=
  rejects (by decide)

example : ¬ (bambooTree 2 (cell false)).Satisfies
    (assignment (oneInput ++ [.product 0 0 0, .prefixSum 0 0 0])) :=
  rejects (by decide)

-- Two active monomials have a shared matching edge in the even cell.
example : (perfectMatching 2 (cell false)).Satisfies
    (assignment (twoInputs ++ [matchingEdge 0 0 1 0])) :=
  (checks_iff _ _).mp (by decide)

example : ¬ (perfectMatching 2 (cell false)).Satisfies (assignment twoInputs) :=
  fun h ↦ (by decide : checks (assignment twoInputs) (perfectMatching 2 (cell false)) ≠ true)
    ((checks_iff _ _).mpr h)

-- The extra point is unconditionally active: it still needs a mate with all inputs false.
example : ¬ (perfectMatching 2 (cell true)).Satisfies (assignment []) :=
  rejects (by decide)

-- In the odd cell, vertex 2 is the additional active point. A mate must itself be active.
example : (perfectMatching 2 (cell true)).Satisfies
    (assignment (oneInput ++ [matchingEdge 0 0 0 2])) :=
  (checks_iff _ _).mp (by decide)

example : ¬ (perfectMatching 2 (cell true)).Satisfies
    (assignment (oneInput ++ [matchingEdge 0 0 0 1, matchingEdge 0 0 1 2])) :=
  fun h ↦ (by decide : checks
    (assignment (oneInput ++ [matchingEdge 0 0 0 1, matchingEdge 0 0 1 2]))
    (perfectMatching 2 (cell true)) ≠ true) ((checks_iff _ _).mpr h)

-- All three monomials and the extra point cannot use two edges incident to one vertex.
private def threeInputs : List Var := twoInputs ++ [.left 0 2, .right 2 0]
private def branchingEdges : List Var :=
  [matchingEdge 0 0 0 1, matchingEdge 0 0 1 2, matchingEdge 0 0 2 3]

example : ¬ (perfectMatching 3 (cell true)).Satisfies
    (assignment (threeInputs ++ branchingEdges)) :=
  fun h ↦ (by decide : checks (assignment (threeInputs ++ branchingEdges))
    (perfectMatching 3 (cell true)) ≠ true) ((checks_iff _ _).mpr h)

end WeakRankPrincipleTest
