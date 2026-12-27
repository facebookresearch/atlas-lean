/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.AsymmetricTropicalFermatWeber
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics.Optimization.AsymmetricTropicalFermatWeber
open Domains.Biology.Phylogenetics.AsymmetricTropicalFermatWeber

/-! ### Three equidistant trees on three leaves -/

private def e01 : LeafPair 3 := leafPair (a := 0) (b := 1) (by decide)
private def e02 : LeafPair 3 := leafPair (a := 0) (b := 2) (by decide)
private def e12 : LeafPair 3 := leafPair (a := 1) (b := 2) (by decide)

private theorem leafPair3_cases (p : LeafPair 3) : p = e01 ∨ p = e02 ∨ p = e12 := by
  obtain ⟨q, hq⟩ := p
  revert hq
  refine Sym2.ind (fun a b hq => ?_) q
  rw [Sym2.mk_isDiag_iff] at hq
  simp only [e01, e02, e12, Subtype.ext_iff, leafPair_val, Sym2.eq_iff]
  fin_cases a <;> fin_cases b <;> simp_all

private theorem e01_ne_e02 : e01 ≠ e02 := by
  simp [e01, e02, Subtype.ext_iff, leafPair_val]

private theorem e01_ne_e12 : e01 ≠ e12 := by
  simp [e01, e12, Subtype.ext_iff, leafPair_val]

private theorem e02_ne_e12 : e02 ≠ e12 := by
  simp [e02, e12, Subtype.ext_iff, leafPair_val]

private theorem sum_leafPair3 (f : LeafPair 3 → ℝ) : ∑ p, f p = f e01 + f e02 + f e12 := by
  have huniv : (Finset.univ : Finset (LeafPair 3)) = {e01, e02, e12} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact leafPair3_cases p
  rw [huniv, Finset.sum_insert (by simp [e01_ne_e02, e01_ne_e12]),
    Finset.sum_insert (by simp [e02_ne_e12]), Finset.sum_singleton]
  ring

private theorem card_leafPair3 : Fintype.card (LeafPair 3) = 3 := by
  rw [Sym2.card_subtype_not_diag]
  rfl

/-- The vector of pairwise distances on three leaves with `d₀₁ = x`, `d₀₂ = y` and `d₁₂ = z`. -/
private def tree3 (x y z : ℝ) : LeafPair 3 → ℝ :=
  fun p => if p = e01 then x else if p = e02 then y else z

private theorem tree3_e01 (x y z : ℝ) : tree3 x y z e01 = x := by simp [tree3]

private theorem tree3_e02 (x y z : ℝ) : tree3 x y z e02 = y := by
  simp [tree3, e01_ne_e02.symm]

private theorem tree3_e12 (x y z : ℝ) : tree3 x y z e12 = z := by
  simp [tree3, e01_ne_e12.symm, e02_ne_e12.symm]

private theorem tree3_leafPair (x y z : ℝ) {a b : Fin 3} (h : a ≠ b) :
    tree3 x y z (leafPair h) =
      if s(a, b) = s(0, 1) then x else if s(a, b) = s(0, 2) then y else z := by
  simp [tree3, e01, e02, Subtype.ext_iff, leafPair_val]

private def sites3 : Fin 3 → LeafPair 3 → ℝ := ![tree3 1 3 3, tree3 2 3 3, tree3 3 2 3]

private theorem sites3_ultrametric (s : Fin 3) : IsUltrametricVector (sites3 s) := by
  refine isUltrametricVector_iff.2 fun a b c hab hbc hac => ?_
  fin_cases s <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hbc
    | exact absurd rfl hac
    | norm_num [sites3, tree3_leafPair]

private theorem sites3_lower (y : LeafPair 3 → ℝ) (hy : y ∈ zeroSumHyperplane (LeafPair 3)) :
    4 ≤ fwObjective sites3 y := by
  have hy' := mem_zeroSumHyperplane.1 hy
  rw [sum_leafPair3] at hy'
  have b0 := le_ciSup (Finite.bddAbove_range fun p => sites3 0 p - y p) e02
  have b1 := le_ciSup (Finite.bddAbove_range fun p => sites3 1 p - y p) e12
  have b2 := le_ciSup (Finite.bddAbove_range fun p => sites3 2 p - y p) e01
  rw [fwObjective_def, Fin.sum_univ_three, tropDist_def, tropDist_def, tropDist_def,
    sum_leafPair3, sum_leafPair3, sum_leafPair3, card_leafPair3]
  simp only [sites3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, tree3_e01, tree3_e02, tree3_e12] at b0 b1 b2 ⊢
  push_cast
  linarith

private theorem sites3_value (y : LeafPair 3 → ℝ) (hy : y ∈ zeroSumHyperplane (LeafPair 3))
    (h0 : (⨆ p, (sites3 0 p - y p)) ≤ 3 - y e02) (h1 : (⨆ p, (sites3 1 p - y p)) ≤ 3 - y e12)
    (h2 : (⨆ p, (sites3 2 p - y p)) ≤ 3 - y e01) : fwObjective sites3 y ≤ 4 := by
  have hy' := mem_zeroSumHyperplane.1 hy
  rw [sum_leafPair3] at hy'
  rw [fwObjective_def, Fin.sum_univ_three, tropDist_def, tropDist_def, tropDist_def,
    sum_leafPair3, sum_leafPair3, sum_leafPair3, card_leafPair3]
  simp only [sites3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, tree3_e01, tree3_e02, tree3_e12] at h0 h1 h2 ⊢
  push_cast
  linarith

private theorem mem_fermatWeberSet_sites3 (y : LeafPair 3 → ℝ)
    (hy : y ∈ zeroSumHyperplane (LeafPair 3))
    (h0 : ∀ p, sites3 0 p - y p ≤ 3 - y e02) (h1 : ∀ p, sites3 1 p - y p ≤ 3 - y e12)
    (h2 : ∀ p, sites3 2 p - y p ≤ 3 - y e01) : y ∈ fermatWeberSet sites3 := by
  have : Nonempty (LeafPair 3) := ⟨e01⟩
  exact mem_fermatWeberSet.2 ⟨hy, fun z hz =>
    (sites3_value y hy (ciSup_le h0) (ciSup_le h1) (ciSup_le h2)).trans (sites3_lower z hz)⟩

-- The three-leaf trees `(1, 3, 3)`, `(2, 3, 3)` and `(3, 2, 3)` in the coordinates
-- `(d₀₁, d₀₂, d₁₂)` satisfy the ultrametric inequality. Their Fermat–Weber set contains the
-- representatives in `H` of `(2, 3, 3)` and of `(3, 3, 3)`. Both satisfy the ultrametric
-- inequality; the first displays the rooted triplet `01|2` and the second no rooted triplet.
example :
    (∀ s, IsUltrametricVector (sites3 s)) ∧
    tree3 (-2 / 3) (1 / 3) (1 / 3) ∈ fermatWeberSet sites3 ∧
    tree3 0 0 0 ∈ fermatWeberSet sites3 ∧
    IsUltrametricVector (tree3 (-2 / 3) (1 / 3) (1 / 3)) ∧ IsUltrametricVector (tree3 0 0 0) ∧
    DisplaysTriplet (tree3 (-2 / 3) (1 / 3) (1 / 3)) 0 1 2 ∧
    ∀ i j k, ¬ DisplaysTriplet (tree3 0 0 0) i j k := by
  have hP : tree3 (-2 / 3) (1 / 3) (1 / 3) ∈ fermatWeberSet sites3 := by
    refine mem_fermatWeberSet_sites3 _ ?_ ?_ ?_ ?_
    · rw [mem_zeroSumHyperplane, sum_leafPair3, tree3_e01, tree3_e02, tree3_e12]
      norm_num
    all_goals
      intro p
      rcases leafPair3_cases p with rfl | rfl | rfl <;>
        norm_num [sites3, tree3_e01, tree3_e02, tree3_e12]
  have hQ : tree3 0 0 0 ∈ fermatWeberSet sites3 := by
    refine mem_fermatWeberSet_sites3 _ ?_ ?_ ?_ ?_
    · rw [mem_zeroSumHyperplane, sum_leafPair3, tree3_e01, tree3_e02, tree3_e12]
      norm_num
    all_goals
      intro p
      rcases leafPair3_cases p with rfl | rfl | rfl <;>
        norm_num [sites3, tree3_e01, tree3_e02, tree3_e12]
  refine ⟨sites3_ultrametric, hP, hQ,
    isUltrametricVector_of_mem_fermatWeberSet (by norm_num) sites3_ultrametric hP,
    isUltrametricVector_of_mem_fermatWeberSet (by norm_num) sites3_ultrametric hQ,
    displaysTriplet_iff.2 ⟨by decide, by decide, by decide, ?_⟩, fun i j k => ?_⟩
  · change tree3 (-2 / 3) (1 / 3) (1 / 3) e01 < tree3 (-2 / 3) (1 / 3) (1 / 3) e02
    rw [tree3_e01, tree3_e02]
    norm_num
  · rintro h
    obtain ⟨_, _, _, h⟩ := displaysTriplet_iff.1 h
    simp [tree3] at h

/-! ### Unanimity of the tropical median consensus tree -/

-- With the single site `(d₀₁, d₀₂, d₁₂) = (1, 3, 3)`, the tropical median consensus point is the
-- representative `(-4/3, 2/3, 2/3)` of the site with coordinate sum zero.
example : medianConsensus (fun _ : Fin 1 => tree3 1 3 3) = tree3 (-4 / 3) (2 / 3) (2 / 3) := by
  classical
  have : Nonempty (LeafPair 3) := ⟨e01⟩
  set w := tree3 (-4 / 3) (2 / 3) (2 / 3) with hw
  have hFW : fermatWeberSet (fun _ : Fin 1 => tree3 1 3 3) = {w} := by
    rw [fermatWeberSet_const (by norm_num)]
    congr 1
    funext p
    rw [sum_leafPair3, card_leafPair3, tree3_e01, tree3_e02, tree3_e12]
    rcases leafPair3_cases p with rfl | rfl | rfl <;>
      simp only [hw, tree3_e01, tree3_e02, tree3_e12] <;> norm_num
  have hsum : ∑ p, w p = 0 := by
    rw [sum_leafPair3, hw, tree3_e01, tree3_e02, tree3_e12]
    norm_num
  have hspread (k l : LeafPair 3) :
      fwSpread (fun _ : Fin 1 => tree3 1 3 3) k l = w k - w l := by
    rw [fwSpread_def, hFW, Set.image_singleton, csSup_singleton]
  have hvert : tropicalVertex (fun _ : Fin 1 => tree3 1 3 3) = fun _ => w := by
    funext k l
    rw [tropicalVertex_apply]
    simp only [hspread, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_leafPair3, hsum, nsmul_eq_mul]
    push_cast
    ring
  rw [medianConsensus_def, hvert, Finset.image_const Finset.univ_nonempty]
  simp
