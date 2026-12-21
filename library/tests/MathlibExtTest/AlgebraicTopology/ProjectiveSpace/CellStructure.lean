/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ProjectiveSpace.CellularDifferential
import Mathlib.Data.ZMod.Basic

/-! # Coordinate flags and cellular maps on the complex projective plane -/

open Set Topology CategoryTheory AlgebraicTopology Projectivization Projectivization.CellStructure

noncomputable section
namespace ProjectiveCellTest

attribute [local instance] complex

private abbrev U (n : ℕ) : Set (lines n) := univ
private def planeCell (i : Fin 3) : RelCWComplex.cell (U 3) (2 * i.val) :=
  cellEquiv 3 _ ⟨i, rfl⟩
private def a : lines 3 := mk ℂ (![1, 0, 0] : Fin 3 → ℂ) (fun h => one_ne_zero (congrFun h 0))
private def b : lines 3 := mk ℂ (![1, 1, 0] : Fin 3 → ℂ) (fun h => one_ne_zero (congrFun h 0))
private def c : lines 3 := mk ℂ (![1, 1, 1] : Fin 3 → ℂ) (fun h => one_ne_zero (congrFun h 0))

private lemma b_open : b ∈ CWComplex.openCell 2 (planeCell 1) := by
  rw [show CWComplex.openCell 2 (planeCell 1) = stratum (1 : Fin 3) from openCell_eq _]
  constructor
  · apply (mk_mem_flag_iff (k := 2) (N := 3) _ _ _).mpr
    intro j hj; fin_cases j <;> norm_num at *
  · intro h
    exact one_ne_zero ((mk_mem_flag_iff (k := 1) (N := 3) _ _ _).mp h 1 (by decide))

private lemma a_edge : a ∈ CWComplex.closedCell 2 (planeCell 1) ∧
    a ∉ CWComplex.openCell 2 (planeCell 1) := by
  have h : a ∈ flag (show 1 ≤ 3 by decide) := by
    apply (mk_mem_flag_iff _ _ _).mpr
    intro j hj; fin_cases j <;> norm_num at *
  constructor
  · rw [show CWComplex.closedCell 2 (planeCell 1) = flag (show 2 ≤ 3 by decide) from
      closedCell_eq _]
    apply (mk_mem_flag_iff _ _ _).mpr
    intro j hj; exact (mk_mem_flag_iff _ _ _).mp h j (by omega)
  · rw [show CWComplex.openCell 2 (planeCell 1) = stratum (1 : Fin 3) from openCell_eq _]
    exact fun hx => hx.2 h

-- The 2-cell and its closed disk image are not the same. No 3-cell fills the gap from
-- the projective line to the plane: [1:1:1] is outside the entire 3-skeleton.
example : b ∈ CWComplex.openCell 2 (planeCell 1) ∧
    a ∈ CWComplex.closedCell 2 (planeCell 1) ∧ a ∉ CWComplex.openCell 2 (planeCell 1) ∧
    c ∉ CWComplex.skeleton (U 3) 3 ∧ c ∈ CWComplex.openCell 4 (planeCell 2) := by
  have hc : c ∉ flag (show 2 ≤ 3 by decide) :=
    fun h => one_ne_zero ((mk_mem_flag_iff _ _ _).mp h 2 (by decide))
  refine ⟨b_open, a_edge.1, a_edge.2, ?_, ?_⟩
  · change c ∉ (CWComplex.skeleton (U 3) ((3 : ℕ) : ℕ∞) : Set (lines 3))
    rw [skeleton_eq]; exact hc
  · rw [show CWComplex.openCell 4 (planeCell 2) = stratum (2 : Fin 3) from openCell_eq _]
    exact ⟨⟨c, by rw [inclusion_refl]; rfl⟩, hc⟩

-- Zero coordinates give no cells, one coordinate gives a single point, and two of the
-- three cells of CP² sit in strictly positive even dimensions.
example : Nat.card (RelCWComplex.cell (U 0) 0) = 0 ∧ Nat.card (RelCWComplex.cell (U 1) 0) = 1 ∧
    Nat.card (RelCWComplex.cell (U 3) 2) = 1 ∧ Nat.card (RelCWComplex.cell (U 3) 3) = 0 ∧
    Nat.card (RelCWComplex.cell (U 3) 4) = 1 ∧ Nat.card (RelCWComplex.cell (U 3) 6) = 0 := by
  exact ⟨card_cell 0 0, card_cell 1 0, card_cell 3 2, card_cell 3 3, card_cell 3 4, card_cell 3 6⟩

-- The inclusion of the projective line induces the existing skeletal chain map with
-- mod-four coefficients, including the pair of its 2-skeleton and 1-skeleton.
private abbrev G := AddCommGrpCat.of (ZMod 4)
private abbrev ι := inclusion (show 2 ≤ 3 by decide)
private abbrev preserve := cellular_inclusion_lt (show 2 ≤ 3 by decide)
example : (cellularSkeletalChainMap G ι preserve).f 2 =
    (relativeSingularHomologyFunctor _ G 2).map (cellularSkeletonPairMap ι preserve 2) :=
  cellularSkeletalChainMap_f ..

-- Both outgoing and incoming differentials at the top even degree vanish, for the
-- actual cellular complex with a coefficient group containing nontrivial 2-torsion.
example : let C := cellularSkeletalChainComplex (lines 3) G
    C.d 4 3 = 0 ∧ C.d 5 4 = 0 ∧ CategoryTheory.Limits.IsZero (C.X 3) :=
  ⟨zeroDifferential 3 G 4 3, zeroDifferential 3 G 5 4, isZero_odd_cellular 3 1 G⟩

end ProjectiveCellTest
