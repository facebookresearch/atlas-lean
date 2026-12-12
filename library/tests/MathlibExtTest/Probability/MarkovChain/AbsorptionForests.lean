/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.AbsorptionForests
import MathlibExt.Combinatorics.SimpleGraph.MatrixTree
import Mathlib.Tactic

/-!
# A directed two-cycle with competing exits

The interior edges have unequal weights. Either endpoint may exit, but choosing both interior
edges creates a cycle and contributes no forest. The root distribution therefore differs from
the one-step exit distribution. The final example uses cancelling signed exit weights.
-/

namespace MathlibExtTest.AbsorptionForests

open Finset Matrix Filter MarkovForest

private abbrev S := Fin 2 ⊕ Bool

private noncomputable def w (i : Fin 2) : S → ℝ :=
  Sum.elim (!![0, 1 / 2; 2 / 3, 0] i) (fun b ↦ if b then ![0, 1 / 3] i else ![1 / 2, 0] i)

private noncomputable def P : Matrix S S ℝ := of fun s ↦
  s.elim w (fun b t ↦ if t = .inr b then 1 else 0)

private lemma normal (i : Fin 2) : ∑ s, w i s = 1 := by
  fin_cases i <;> norm_num [w, Fintype.sum_sum_type, Fintype.sum_bool, Fin.sum_univ_two]

private lemma stochastic : P ∈ rowStochastic ℝ S := by
  apply mem_rowStochastic_iff_sum.mpr
  constructor
  · intro s t; cases s with
    | inl i => cases t with
      | inl j => fin_cases i <;> fin_cases j <;> norm_num [P, w]
      | inr b => fin_cases i <;> cases b <;> norm_num [P, w]
    | inr b => simp [P]; split <;> norm_num
  · intro s; cases s with
    | inl i => exact normal i
    | inr b => simp [P]

private lemma lap : grounded w = !![1, -(1 / 2); -(2 / 3), 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [grounded, normal, diagonal_apply, w]

private lemma det : (grounded w).det = 2 / 3 := by rw [lap]; norm_num [Matrix.det_fin_two]

private lemma red (i : Fin 2) : rootMass w i false = ![1 / 2, 1 / 3] i := by
  rw [← cramer_grounded_eq_root_sum, lap, Matrix.cramer_apply, Matrix.det_fin_two]
  fin_cases i <;> norm_num [Matrix.updateCol_apply, Function.update_apply, w]

private lemma green (i j : Fin 2) : rootMass (mark w j) i none = !![1, 1 / 2; 2 / 3, 1] i j := by
  rw [← adjugate_grounded_eq_marked_root_mass, lap, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> norm_num

example : (limUnder atTop fun n : ℕ ↦ (P ^ n) (.inl 0) (.inr false)) = 3 / 4 ∧
    (limUnder atTop fun n : ℕ ↦ (P ^ n) (.inl 1) (.inr false)) = 1 / 2 := by
  have key (i : Fin 2) := absorption_eq_root_sum_div_det P stochastic (by intro b; simp [P]) false i
    (by change 0 < (grounded w).det; rw [det]; norm_num)
  have eval (i : Fin 2) : (limUnder atTop fun n : ℕ ↦ (P ^ n) (.inl i) (.inr false)) =
      ![1 / 2, 1 / 3] i / (2 / 3) := by
    rw [key i]; change rootMass w i false / (grounded w).det = _; rw [red, det]
  rw [eval, eval]; norm_num

example : P.expectedHittingTime (Set.range (Sum.inr : Bool → S)) (.inl 0) = ENNReal.ofReal (9 / 4) ∧
    P.expectedHittingTime (Set.range (Sum.inr : Bool → S)) (.inl 1) = ENNReal.ofReal (5 / 2) := by
  have key (i : Fin 2) := expectedHittingTime_eq_forest_ratio P stochastic i
    (by change 0 < (grounded w).det; rw [det]; norm_num)
  have eval (i : Fin 2) : P.expectedHittingTime (Set.range (Sum.inr : Bool → S)) (.inl i) =
      ENNReal.ofReal ((∑ j, !![1, 1 / 2; 2 / 3, 1] i j) / (2 / 3)) := by
    rw [key i]; change ENNReal.ofReal ((∑ j, rootMass (mark w j) i none) / (grounded w).det) = _
    simp_rw [green, det]
  rw [eval, eval]; norm_num [Fin.sum_univ_two]

-- An interior cycle cannot be a rooted forest even if the boundary is nonempty.
example : ¬ IsRooted (fun k : Bool ↦ (Sum.inl (!k) : Bool ⊕ Unit)) := by
  intro forest
  obtain ⟨b, path⟩ := forest false
  have noPath (k : Bool) : ¬ FlowsTo (fun v : Bool ↦ .inl (!v)) b k := by
    intro h
    induction h with
    | exit e => contradiction
    | step _ _ ih => exact ih
  exact noPath false path

-- A zero denominator need not annihilate individual root masses for signed weights.
example : ∃ v : Unit → Unit ⊕ Bool → ℤ,
    (grounded v).det = 0 ∧ rootMass v () false = 1 ∧ rootMass v () true = -1 := by
  let v (_ : Unit) : Unit ⊕ Bool → ℤ := Sum.elim (fun _ ↦ 0) (fun b ↦ if b then -1 else 1)
  refine ⟨v, ?_, ?_, ?_⟩
  · simp [grounded, Matrix.det_unique, v, Fintype.sum_sum_type]
  all_goals rw [← cramer_grounded_eq_root_sum, Matrix.cramer_apply, Matrix.det_unique]; simp [v]

-- In the unit-weight, single-root specialization the directed sum counts ordinary spanning trees.
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted in
open Classical in
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph (V ⊕ Unit)) [DecidableRel G.Adj] :
    let w (i : V) (s : V ⊕ Unit) : ℤ := if G.Adj (.inl i) s then 1 else 0
    (∑ f : V → V ⊕ Unit, if IsRooted f then mapWeight w f else 0) = (numSpanningTrees G : ℤ) := by
  intro w
  let root : V ⊕ Unit := .inr ()
  let e : V ≃ {s : V ⊕ Unit // s ≠ root} := Equiv.ofBijective (fun i => ⟨.inl i, by simp [root]⟩)
    ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), by
      rintro ⟨v | b, hv⟩
      · exact ⟨v, rfl⟩
      · exact (hv (congrArg Sum.inr (Subsingleton.elim b ()))).elim⟩
  let L : Matrix {s // s ≠ root} {s // s ≠ root} ℤ :=
    (G.lapMatrix ℤ).submatrix Subtype.val Subtype.val
  have eq : grounded w = L.submatrix e e := by
    ext i j
    change grounded w i j = G.lapMatrix ℤ (.inl i) (.inl j)
    simp [grounded, w, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, diagonal_apply,
      SimpleGraph.adjMatrix_apply, ← G.degree_eq_sum_if_adj]
  rw [← det_grounded_eq_forest_sum, eq, det_submatrix_equiv_self]
  exact kirchhoff_matrix_tree_lapMatrix G root

-- The off-diagonal Green entries have different values; transposing the cofactor fails this test.
example : HasSum (fun n : ℕ ↦ ((of fun i j ↦ w i (.inl j)) ^ n) (0 : Fin 2) 1) (3 / 4) ∧
    HasSum (fun n : ℕ ↦ ((of fun i j ↦ w i (.inl j)) ^ n) (1 : Fin 2) 0) 1 := by
  have hn (i s) : 0 ≤ w i s := nonneg_of_mem_rowStochastic stochastic (i := .inl i) (j := s)
  have h (i j : Fin 2) := hasSum_visits_eq_forest_ratio w hn normal
    (by rw [det]; norm_num) i j
  constructor
  · convert h 0 1 using 1; rw [green, det]; norm_num
  · convert h 1 0 using 1; rw [green, det]; norm_num

-- Both exits lead straight back to the interior: the first hitting time still has the same mean.
private noncomputable def returning : Matrix S S ℝ := of fun s t ↦
  s.elim (fun i ↦ w i t) (fun _ ↦ if t = .inl 0 then 1 else 0)

example : returning (.inr false) (.inl 0) = 1 ∧
      returning.expectedHittingTime (Set.range (Sum.inr : Bool → S)) (.inl 0) = ENNReal.ofReal (9 / 4) := by
  have ht : returning ∈ rowStochastic ℝ S := by
    apply mem_rowStochastic_iff_sum.mpr
    constructor
    · intro s t; cases s with
      | inl i => exact nonneg_of_mem_rowStochastic stochastic (i := .inl i) (j := t)
      | inr b => simp [returning]; split <;> norm_num
    · intro s; cases s with
      | inl i => exact normal i
      | inr b => simp [returning]
  refine ⟨by simp [returning], ?_⟩
  rw [expectedHittingTime_eq_forest_ratio returning ht _
    (by change 0 < (grounded w).det; rw [det]; norm_num)]
  change ENNReal.ofReal ((∑ j, rootMass (mark w j) 0 none) / (grounded w).det) = _
  simp_rw [green, det]; norm_num [Fin.sum_univ_two]

end MathlibExtTest.AbsorptionForests
