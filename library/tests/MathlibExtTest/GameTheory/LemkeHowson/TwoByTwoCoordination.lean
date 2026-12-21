/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TwoByTwo
import MathlibExt.GameTheory.LemkeHowson.Interface
import MathlibExt.GameTheory.LemkeHowson.LabelledEndpoints
import Mathlib.Tactic

/-! # Tests for Lemke-Howson on a symmetric 2x2 coordination game

The diagonal-2/off-diagonal-1 example is derived here to illustrate
Pritchard CO 456 Notes 3 §1 Theorems 1–2 and instantiate the existing
labelled pair and endpoint theorem, not a general geometric constructor
or game-level parity theorem.
-/

namespace MathlibExtTest.GameTheory.LemkeHowson.TwoByTwoCoordination

open Convexity MathlibExt.GameTheory.TwoByTwo MathlibExt.GameTheory.LemkeHowsonWanted
open MathlibExt.GameTheory.LemkeHowson

noncomputable section

/-- Positive symmetric 2x2 coordination payoffs (derived illustrative example,
not from Pritchard verbatim): 2 on the diagonal, 1 elsewhere. -/
private def C : Fin 2 → Fin 2 → ℝ := fun i j => if i.val = j.val then 2 else 1

private lemma row_sum (y : StdSimplex ℝ (Fin 2)) (i : Fin 2) :
    (∑ j : Fin 2, C i j * y.weights j) = 1 + y.weights i := by
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp [C] <;> linarith [y.total_fin_two]

private lemma col_sum (x : StdSimplex ℝ (Fin 2)) (j : Fin 2) :
    (∑ i : Fin 2, x.weights i * C i j) = 1 + x.weights j := by
  rw [Fin.sum_univ_two]
  fin_cases j <;> simp [C] <;> linarith [x.total_fin_two]

private lemma mem_best₁_iff (y : StdSimplex ℝ (Fin 2)) (i : Fin 2) :
    i ∈ bestResponses₁ C y ↔ ∀ i', y.weights i' ≤ y.weights i := by
  simp only [bestResponses₁, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i'
    have h2 := h i'
    rw [row_sum, row_sum] at h2
    linarith
  · intro h i'
    rw [row_sum, row_sum]
    linarith [h i']

private lemma mem_best₂_iff (x : StdSimplex ℝ (Fin 2)) (j : Fin 2) :
    j ∈ bestResponses₂ C x ↔ ∀ j', x.weights j' ≤ x.weights j := by
  simp only [bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h j'
    have h2 := h j'
    rw [col_sum, col_sum] at h2
    linarith
  · intro h j'
    rw [col_sum, col_sum]
    linarith [h j']

private lemma best₁_sub (y : StdSimplex ℝ (Fin 2)) :
    bestResponses₁ C y ⊆ y.weights.support := by
  intro i hi
  rw [mem_best₁_iff] at hi
  rw [Finsupp.mem_support_iff]
  obtain ⟨k, hk⟩ := y.support_weights_nonempty
  rw [Finsupp.mem_support_iff] at hk
  have hnn : 0 ≤ y.weights k := y.nonneg k
  have hpos : 0 < y.weights k := lt_of_le_of_ne hnn hk.symm
  have hle := hi k
  intro hz
  linarith

private lemma best₂_sub (x : StdSimplex ℝ (Fin 2)) :
    bestResponses₂ C x ⊆ x.weights.support := by
  intro j hj
  rw [mem_best₂_iff] at hj
  rw [Finsupp.mem_support_iff]
  obtain ⟨k, hk⟩ := x.support_weights_nonempty
  rw [Finsupp.mem_support_iff] at hk
  have hnn : 0 ≤ x.weights k := x.nonneg k
  have hpos : 0 < x.weights k := lt_of_le_of_ne hnn hk.symm
  have hle := hj k
  intro hz
  linarith

/-- The native nondegeneracy for the diagonal-2 coordination game. -/
private theorem coord_isNondegenerate : IsNondegenerate C C := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · exact Finset.card_le_card (best₂_sub x)
  · exact Finset.card_le_card (best₁_sub y)

/-- Indexed real points: `0 = O = (0,0)`, `1 = V = (0,1/2)`, `2 = M = (1/3,1/3)`,
`3 = H = (1/2,0)`. -/
private def pt : Fin 4 → (ℝ × ℝ) :=
  ![((0 : ℝ), 0), ((0 : ℝ), 1 / 2), ((1 : ℝ) / 3, 1 / 3), ((1 : ℝ) / 2, 0)]

/-- Simplex strategy for each vertex; harmless default at the origin. -/
private def strat : Fin 4 → StdSimplex ℝ (Fin 2) :=
  ![StdSimplex.single 0,
    firstProbEquiv.symm ⟨(0 : ℝ), by norm_num, by norm_num⟩,
    firstProbEquiv.symm ⟨((1 : ℝ) / 2), by norm_num, by norm_num⟩,
    firstProbEquiv.symm ⟨(1 : ℝ), by norm_num, by norm_num⟩]

private lemma strat_w1 (i : Fin 4) :
    (strat i).weights 1 = 1 - (strat i).weights 0 := by
  have h := (strat i).total_fin_two
  linarith

private theorem norm_all (i : Fin 4) (hi : i ≠ 0) :
    0 < (pt i).1 + (pt i).2 ∧
      (strat i).weights 0 = (pt i).1 / ((pt i).1 + (pt i).2) ∧
      (strat i).weights 1 = (pt i).2 / ((pt i).1 + (pt i).2) := by
  fin_cases i
  · exact absurd rfl hi
  · have hw : (strat ⟨1, by norm_num⟩).weights 0 = 0 := by
      simp [strat]
    refine ⟨by simp [pt], ?_, ?_⟩
    · rw [hw]
      simp [pt]
    · rw [strat_w1, hw]
      simp [pt]
  · have hw : (strat ⟨2, by norm_num⟩).weights 0 = 1 / 2 := by
      simp [strat]
    refine ⟨by simp [pt], ?_, ?_⟩
    · rw [hw]
      simp [pt]
      norm_num
    · rw [strat_w1, hw]
      simp [pt]
      norm_num
  · have hw : (strat ⟨3, by norm_num⟩).weights 0 = 1 := by
      simp [strat]
    refine ⟨by simp [pt], ?_, ?_⟩
    · rw [hw]
      simp [pt]
    · rw [strat_w1, hw]
      simp [pt]

/-- The crossing criterion in `TwoByTwo` gives the half–half and the two matching pure
equilibria for this matrix. -/
private lemma nash_crossing (x y : StdSimplex ℝ (Fin 2)) :
    IsBimatrixNash C C x y ↔
      ((firstProbEquiv x : ℝ) = 1 / 2 ∧ (firstProbEquiv y : ℝ) = 1 / 2) ∨
      ((firstProbEquiv x : ℝ) = 1 ∧ (firstProbEquiv y : ℝ) = 1) ∨
      ((firstProbEquiv x : ℝ) = 0 ∧ (firstProbEquiv y : ℝ) = 0) := by
  rw [isBimatrixNash_iff_of_crossing]
  · norm_num [rowGap, colGap, C, Fin.val_zero, Fin.val_one]
  · norm_num [rowGap, colGap, C, Fin.val_zero, Fin.val_one]
  · norm_num [rowGap, colGap, C, Fin.val_zero, Fin.val_one]

private lemma strat_prob (i : Fin 4) (hi : i ≠ 0) :
    ((firstProbEquiv (strat i) : ℝ) = 0 ∧ i = 1) ∨
    ((firstProbEquiv (strat i) : ℝ) = 1 / 2 ∧ i = 2) ∨
    ((firstProbEquiv (strat i) : ℝ) = 1 ∧ i = 3) := by
  fin_cases i
  · exact absurd rfl hi
  · left
    constructor
    · simp [strat]
    · rfl
  · right
    left
    constructor
    · simp [strat]
    · rfl
  · right
    right
    constructor
    · simp [strat]
    · rfl

/-- Nash comparison across all nonorigin vertex pairs, iff diagonal. -/
private theorem nash_iff_diag (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) :
    IsBimatrixNash C C (strat i) (strat j) ↔ i = j := by
  rw [nash_crossing]
  have hpi := strat_prob i hi
  have hpj := strat_prob j hj
  fin_cases i <;> fin_cases j <;> simp_all

/-- Vector coordinates taken from the same `pt` table. -/
private def vec (v : Fin 4) : Fin 2 → ℝ :=
  fun i => if i.val = 0 then (pt v).1 else (pt v).2

private theorem feas_row (v : Fin 4) : vec v ∈ bestResponsePolytope C := by
  rw [mem_bestResponsePolytope_iff]
  constructor
  · intro i
    fin_cases i <;> fin_cases v <;> norm_num [vec, pt]
  · intro k
    fin_cases k <;> fin_cases v <;> norm_num [vec, pt, C, Fin.sum_univ_two]

private theorem feas_swap (v : Fin 4) :
    vec v ∈ bestResponsePolytope (Function.swap C) := by
  rw [mem_bestResponsePolytope_iff]
  constructor
  · intro i
    fin_cases i <;> fin_cases v <;> norm_num [vec, pt]
  · intro k
    fin_cases k <;> fin_cases v <;> norm_num [vec, pt, C, Fin.sum_univ_two, Function.swap]

/-- Left labels in `[O, V, M, H]` order. -/
private def leftLab : Fin 4 → Finset (Fin 2 ⊕ Fin 2) :=
  ![{Sum.inl 0, Sum.inl 1}, {Sum.inl 0, Sum.inr 1},
    {Sum.inr 0, Sum.inr 1}, {Sum.inl 1, Sum.inr 0}]

/-- Right labels: row/column constructors swapped everywhere. -/
private def rightLab : Fin 4 → Finset (Fin 2 ⊕ Fin 2) :=
  ![{Sum.inr 0, Sum.inr 1}, {Sum.inl 1, Sum.inr 0},
    {Sum.inl 0, Sum.inl 1}, {Sum.inl 0, Sum.inr 1}]

private theorem tight_eq (v : Fin 4) : tightLabels C (vec v) = leftLab v := by
  ext l
  rcases l with i | k
  · fin_cases i <;> fin_cases v <;>
      simp [mem_tightLabels, slack, vec, pt, C, leftLab, Fin.sum_univ_two]
  · fin_cases k <;> fin_cases v <;>
      simp [mem_tightLabels, slack, vec, pt, C, leftLab, Fin.sum_univ_two] <;>
      norm_num [vec, pt, C, Fin.sum_univ_two]

private theorem colTight_eq (v : Fin 4) :
    columnTightLabels C (vec v) = rightLab v := by
  ext l
  rcases l with i | j
  · fin_cases i <;> fin_cases v <;>
      simp [inl_mem_columnTightLabels, vec, pt, C, rightLab, Fin.sum_univ_two] <;>
      norm_num [vec, pt, C, Fin.sum_univ_two]
  · fin_cases j <;> fin_cases v <;>
      simp [inr_mem_columnTightLabels, vec, pt, rightLab]

#print axioms coord_isNondegenerate
#print axioms norm_all
#print axioms nash_iff_diag
#print axioms feas_row
#print axioms feas_swap
#print axioms tight_eq
#print axioms colTight_eq

/-- The four-cycle 0-1-2-3-0: adjacent exactly when parities differ. -/
private def cycG : SimpleGraph (Fin 4) where
  Adj v w := v.val % 2 ≠ w.val % 2
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

private instance cycGDec : DecidableRel cycG.Adj :=
  fun v w => inferInstanceAs (Decidable (v.val % 2 ≠ w.val % 2))

private theorem mem_adj_iff (v w : Fin 4) :
    cycG.Adj v w ↔ v.val % 2 ≠ w.val % 2 :=
  Iff.rfl

private theorem adj_iff_left_inter :
    ∀ v w : Fin 4, cycG.Adj v w ↔ (leftLab v ∩ leftLab w).card = 1 := by
  decide

private theorem adj_iff_right_inter :
    ∀ v w : Fin 4, cycG.Adj v w ↔ (rightLab v ∩ rightLab w).card = 1 := by
  decide

/-- One shared neighbour description for even and odd vertices. -/
private theorem neigh_eq (v : Fin 4) :
    cycG.neighborSet v =
      ↑(if v.val % 2 = 0 then ({1, 3} : Finset (Fin 4)) else ({0, 2} : Finset (Fin 4))) := by
  ext w
  rw [SimpleGraph.mem_neighborSet, mem_adj_iff, Finset.mem_coe]
  fin_cases v <;> fin_cases w <;> decide

private theorem encard_two (v : Fin 4) : (cycG.neighborSet v).encard = 2 := by
  rw [neigh_eq, Set.encard_coe_eq_coe_finsetCard]
  by_cases hv : v.val % 2 = 0 <;> simp [hv]

private theorem left_card_all : ∀ v : Fin 4, (leftLab v).card = 2 := by
  decide

private theorem right_card_all : ∀ v : Fin 4, (rightLab v).card = 2 := by
  decide

private theorem left_inj_all : Function.Injective leftLab := by
  decide

private theorem right_inj_all : Function.Injective rightLab := by
  decide

private theorem left_pivot_all :
    ∀ v : Fin 4, ∀ k ∈ leftLab v,
      ∃! w, cycG.Adj v w ∧ leftLab w ∩ leftLab v = (leftLab v).erase k := by
  intro v
  fin_cases v
  · intro k hk
    simp [leftLab] at hk
    rcases hk with rfl | rfl
    · exact ⟨3, by decide, fun w hw => by revert hw; fin_cases w <;> decide⟩
    · exact ⟨1, by decide, fun w hw => by revert hw; fin_cases w <;> decide⟩
  · intro k hk
    simp [leftLab] at hk
    rcases hk with rfl | rfl
    · exact ⟨2, by decide, fun w hw => by revert hw; fin_cases w <;> decide⟩
    · exact ⟨0, by decide, fun w hw => by revert hw; fin_cases w <;> decide⟩
  · intro k hk
    simp [leftLab] at hk
    rcases hk with rfl | rfl
    · exact ⟨1, by decide, fun w hw => by revert hw; fin_cases w <;> decide⟩
    · exact ⟨3, by decide, fun w hw => by revert hw; fin_cases w <;> decide⟩
  · intro k hk
    simp [leftLab] at hk
    rcases hk with rfl | rfl
    · exact ⟨2, by decide, fun w hw => by revert hw; fin_cases w <;> decide⟩
    · exact ⟨0, by decide, fun w hw => by revert hw; fin_cases w <;> decide⟩

private theorem right_pivot_all :
    ∀ v : Fin 4, ∀ k ∈ rightLab v,
      ∃! w, cycG.Adj v w ∧ rightLab w ∩ rightLab v = (rightLab v).erase k := by
  intro v
  fin_cases v
  · intro k hk
    simp [rightLab] at hk
    rcases hk with rfl | rfl
    · exact ⟨3, by decide, fun w hw => by revert hw; fin_cases w <;> decide⟩
    · exact ⟨1, by decide, fun w hw => by revert hw; fin_cases w <;> decide⟩
  · intro k hk
    simp [rightLab] at hk
    rcases hk with rfl | rfl
    · exact ⟨0, by decide, fun w hw => by revert hw; fin_cases w <;> decide⟩
    · exact ⟨2, by decide, fun w hw => by revert hw; fin_cases w <;> decide⟩
  · intro k hk
    simp [rightLab] at hk
    rcases hk with rfl | rfl
    · exact ⟨1, by decide, fun w hw => by revert hw; fin_cases w <;> decide⟩
    · exact ⟨3, by decide, fun w hw => by revert hw; fin_cases w <;> decide⟩
  · intro k hk
    simp [rightLab] at hk
    rcases hk with rfl | rfl
    · exact ⟨0, by decide, fun w hw => by revert hw; fin_cases w <;> decide⟩
    · exact ⟨2, by decide, fun w hw => by revert hw; fin_cases w <;> decide⟩

/-- Left labelled graph of dimension 2 on the four-cycle. -/
private def leftLG : LabeledGraph (Fin 4) (Fin 2 ⊕ Fin 2) 2 where
  graph := cycG
  label := leftLab
  card_label := fun v => left_card_all v
  label_injective := left_inj_all
  encard_neighborSet := fun v => encard_two v
  existsUnique_pivot := fun v k hk => left_pivot_all v k hk

/-- Right labelled graph of dimension 2 on the same four-cycle. -/
private def rightLG : LabeledGraph (Fin 4) (Fin 2 ⊕ Fin 2) 2 where
  graph := cycG
  label := rightLab
  card_label := fun v => right_card_all v
  label_injective := right_inj_all
  encard_neighborSet := fun v => encard_two v
  existsUnique_pivot := fun v k hk => right_pivot_all v k hk

/-- Labelled pair with native sum label type of size 4 and artificial pair. -/
private def cycPair : LabeledGraphPair (Fin 2 ⊕ Fin 2) (Fin 4) (Fin 4) 2 2 where
  card_labels := by decide
  left := leftLG
  right := rightLG
  artificial := (0, 0)
  label_artificial := by decide

#print axioms leftLG
#print axioms rightLG
#print axioms cycPair

-- Symmetric 2x2 diagonal-2/off-diagonal-1 coordination fixture derived here to
-- illustrate Pritchard CO456 Notes 3 §1 Thms 1–2; no general game-to-graph
-- interface or odd-Nash theorem is asserted.

/-- Finite-table fact: the union of the two concrete label tables equals univ
exactly for equal indices, including the origin. -/
private theorem cl_table : ∀ v w : Fin 4, (leftLab v ∪ rightLab w = Finset.univ ↔ v = w) := by
  decide

/-- Graph complete labelling on all 16 pairs holds exactly on the diagonal. -/
private theorem cl_iff_eq (v w : Fin 4) :
    cycPair.IsCompletelyLabeled (v, w) ↔ v = w :=
  cl_table v w

/-- A non-artificial completely labelled pair is one of the three nonzero diagonal pairs. -/
private theorem cl_exact (v w : Fin 4) (h : cycPair.IsCompletelyLabeled (v, w))
    (hne : (v, w) ≠ (0, 0)) :
    (v, w) = (1, 1) ∨ (v, w) = (2, 2) ∨ (v, w) = (3, 3) := by
  have heq : v = w := (cl_iff_eq v w).mp h
  subst heq
  fin_cases v
  · exact absurd rfl hne
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Graph labelling equals native polytope complete labelling via the two bindings. -/
private theorem poly_equiv (v w : Fin 4) :
    IsCompletelyLabelled C C (vec v) (vec w) ↔ cycPair.IsCompletelyLabeled (v, w) := by
  constructor
  · intro h
    obtain ⟨_, _, hcov⟩ := h
    have e1 := tight_eq v
    have e2 := colTight_eq w
    have hunion : leftLab v ∪ rightLab w = Finset.univ := by
      rw [← e1, ← e2]
      exact Finset.eq_univ_iff_forall.mpr (fun l => by
        rw [Finset.mem_union]
        exact hcov l)
    show cycPair.left.label (v, w).1 ∪ cycPair.right.label (v, w).2 = Finset.univ
    have g1 : cycPair.left.label (v, w).1 = leftLab v := rfl
    have g2 : cycPair.right.label (v, w).2 = rightLab w := rfl
    rw [g1, g2]
    exact hunion
  · intro h
    refine ⟨feas_row v, feas_swap w, fun l => ?_⟩
    have e1 := tight_eq v
    have e2 := colTight_eq w
    have hall : ∀ l, l ∈ cycPair.left.label (v, w).1 ∪ cycPair.right.label (v, w).2 :=
      Finset.eq_univ_iff_forall.mp h
    have hl := hall l
    have g1 : cycPair.left.label (v, w).1 = leftLab v := rfl
    have g2 : cycPair.right.label (v, w).2 = rightLab w := rfl
    rw [g1, g2, Finset.mem_union] at hl
    rw [e1, e2]
    exact hl

/-- Every diagonal pair is natively completely labelled. -/
private theorem diag_poly (i : Fin 4) :
    IsCompletelyLabelled C C (vec i) (vec i) := by
  rw [poly_equiv]
  exact (cl_iff_eq i i).mpr rfl

/-- Each nonorigin diagonal pair normalizes to a genuine native Nash equilibrium. -/
private theorem diag_nash (i : Fin 4) (hi : i ≠ 0) :
    IsBimatrixNash C C (strat i) (strat i) :=
  (nash_iff_diag i i hi hi).mpr rfl

/-- Mismatched negative case: neither completely labelled nor Nash. -/
private theorem mismatch_neg :
    ¬ cycPair.IsCompletelyLabeled (1, 2) ∧
      ¬ IsBimatrixNash C C (strat 1) (strat 2) := by
  constructor
  · intro hc
    have heq : (1 : Fin 4) = 2 := (cl_iff_eq 1 2).mp hc
    exact absurd heq (by decide)
  · have h1 : (1 : Fin 4) ≠ 0 := by decide
    have h2 : (2 : Fin 4) ≠ 0 := by decide
    have hne : (1 : Fin 4) ≠ 2 := by decide
    intro hn
    exact hne ((nash_iff_diag 1 2 h1 h2).mp hn)

/-- Artificial configuration for a missing label. -/
private def artCfg (k : Fin 2 ⊕ Fin 2) : cycPair.configurations k :=
  ⟨(0, 0), LabeledGraphPair.IsCompletelyLabeled.mem_configurations cycPair.label_artificial k⟩

/-- For each missing label there exists a distinct endpoint reachable from the
artificial pair whose normalized strategies form a Nash equilibrium of this game. -/
private theorem endpoint_is_nash (k : Fin 2 ⊕ Fin 2) :
    ∃ z : cycPair.configurations k,
      z ≠ artCfg k ∧ (cycPair.configGraph k).Reachable (artCfg k) z ∧
        cycPair.IsCompletelyLabeled (z : Fin 4 × Fin 4) ∧
        (z : Fin 4 × Fin 4).1 ≠ 0 ∧ (z : Fin 4 × Fin 4).2 ≠ 0 ∧
        IsBimatrixNash C C (strat (z : Fin 4 × Fin 4).1) (strat (z : Fin 4 × Fin 4).2) ∧
        0 < (pt (z : Fin 4 × Fin 4).1).1 + (pt (z : Fin 4 × Fin 4).1).2 ∧
        (strat (z : Fin 4 × Fin 4).1).weights 0 =
          (pt (z : Fin 4 × Fin 4).1).1 / ((pt (z : Fin 4 × Fin 4).1).1 + (pt (z : Fin 4 × Fin 4).1).2) ∧
        0 < (pt (z : Fin 4 × Fin 4).2).1 + (pt (z : Fin 4 × Fin 4).2).2 ∧
        (strat (z : Fin 4 × Fin 4).2).weights 0 =
          (pt (z : Fin 4 × Fin 4).2).1 / ((pt (z : Fin 4 × Fin 4).2).1 + (pt (z : Fin 4 × Fin 4).2).2) := by
  obtain ⟨z, hne, hreach, hcl⟩ :=
    cycPair.exists_ne_reachable_completelyLabeled k (artCfg k) rfl
  have heq : (z : Fin 4 × Fin 4).1 = (z : Fin 4 × Fin 4).2 :=
    (cl_iff_eq _ _).mp hcl
  have hne_pair : (z : Fin 4 × Fin 4) ≠ (0, 0) := fun h => hne (Subtype.ext h)
  have h1 : (z : Fin 4 × Fin 4).1 ≠ 0 := by
    intro h0
    have h2 : (z : Fin 4 × Fin 4).2 = 0 := heq ▸ h0
    exact hne_pair (Prod.ext h0 h2)
  have h2 : (z : Fin 4 × Fin 4).2 ≠ 0 := by
    intro h0
    have h0' : (z : Fin 4 × Fin 4).1 = 0 := heq.symm ▸ h0
    exact hne_pair (Prod.ext h0' h0)
  have hn1 := norm_all _ h1
  have hn2 := norm_all _ h2
  have hnash : IsBimatrixNash C C (strat (z : Fin 4 × Fin 4).1) (strat (z : Fin 4 × Fin 4).2) :=
    (nash_iff_diag _ _ h1 h2).mpr heq
  exact ⟨z, hne, hreach, hcl, h1, h2, hnash, hn1.1, hn1.2.1, hn2.1, hn2.2.1⟩

#print axioms cl_iff_eq
#print axioms poly_equiv
#print axioms diag_nash
#print axioms mismatch_neg
#print axioms endpoint_is_nash

end

end MathlibExtTest.GameTheory.LemkeHowson.TwoByTwoCoordination
