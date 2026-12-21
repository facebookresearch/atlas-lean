/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.SegmentationEntropy

/-! # Tests for interval segmentation entropy -/

namespace Composition.Segmentation.Tests

open InformationTheory
open scoped ENNReal

private abbrev p : Composition 4 := ⟨[1, 3], by simp +decide, rfl⟩
private abbrev q : Composition 4 := ⟨[2, 2], by simp +decide, rfl⟩

private theorem offsetBlocks : (refinement p q).blocks = [1, 1, 2] := by
  let u : Composition 4 := ⟨[1, 1, 2], by simp +decide, rfl⟩
  suffices h : refinement p q = u from congrArg Composition.blocks h
  apply (compositionEquiv 4).injective
  apply CompositionAsSet.ext
  change (refinement p q).boundaries = u.boundaries
  rw [refinement_boundaries]
  decide +kernel

private theorem unequalMass : segmentLaw p 1 = (3 : ℝ≥0∞) / 4 := by rw [segmentLaw_apply]; rfl
private theorem offDiagonal : jointLaw p q (0, 1) = (1 : ℝ≥0∞) / 4 := by
  rw [jointLaw_apply]
  change ((1 : ℕ) : ℝ≥0∞) / 4 = _
  norm_num
private theorem absentCell : jointLaw p q (1, 0) = 0 := by
  rw [jointLaw_apply]
  change ((0 : ℕ) : ℝ≥0∞) / 4 = _
  norm_num

private theorem uniformDirection : conditional p q = 1 / 2 := by
  change finiteConditionalEntropy (jointLaw p q) = _
  have hm : (jointLaw p q).map Prod.fst = segmentLaw q := PMF.map_comp _ _ _
  rw [finiteConditionalEntropy, hm]
  change -(∑ j : Fin 2, ∑ i : Fin 2, ((jointLaw p q) (j, i)).toReal *
    Real.logb 2 (((jointLaw p q) (j, i)).toReal / ((segmentLaw q) j).toReal)) = _
  simp only [Fin.sum_univ_two, jointLaw_apply, segmentLaw_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast]
  norm_num [p, q, Composition.length, sizeUpTo, blocksFun, Real.logb, Real.log_div, Real.log_pow,
    show (4 : ℝ) = 2 ^ 2 by norm_num, (Real.log_pos one_lt_two).ne']

private theorem reverseDifferent : conditional q p ≠ conditional p q := by
  rw [conditional_eq_sub, conditional_eq_sub, refinement_comm q p]
  have hq : entropy q = Real.logb 2 2 := by
    have he : segmentLaw q = PMF.uniformFintype (Fin q.length) := by
      ext i
      apply (ENNReal.toReal_eq_toReal_iff' ((segmentLaw q).apply_ne_top i)
        ((PMF.uniformFintype _).apply_ne_top i)).mp
      rw [segmentLaw_apply, PMF.uniformFintype_apply]
      fin_cases i <;> norm_num [q, Composition.length, blocksFun]
    exact (shannonEntropy_eq_logb_card_iff _).mpr he
  have hp : entropy p ≠ Real.logb 2 2 := by
    intro h
    have he := (shannonEntropy_eq_logb_card_iff (segmentLaw p)).mp (by simpa [p, entropy, Composition.length] using h)
    have := congrArg (fun r : PMF (Fin p.length) ↦ (r 1).toReal) he
    rw [unequalMass] at this
    norm_num [p, Composition.length, PMF.uniformFintype_apply] at this
  grind

private theorem unitExtreme : conditional (ones 4) p = Real.logb 2 4 - entropy p :=
  (conditional_ones p).2
private theorem oneBlockExtreme : conditional (single 4 (by decide)) p = 0 :=
  (conditional_single p).2
private theorem threePositiveCells : Nat.card (jointLaw p q).support = 3 := by
  rw [← Nat.card_congr (positiveCellEquiv p q), Nat.card_fin]
  change (refinement p q).blocks.length = 3
  rw [offsetBlocks]
  rfl

private theorem noEmptyPositionLaw : IsEmpty (PMF (Fin 0)) :=
  ⟨fun r ↦ (r.support_nonempty.elim fun x _ ↦ Fin.elim0 x)⟩

-- A proper embedding adds an unused label, not an entropy contribution.
private theorem paddedEntropy (r : PMF (Fin 2)) : shannonEntropy (r.map Fin.castSucc) =
    shannonEntropy r := shannonEntropy_map_of_injective r _ (Fin.castSucc_injective 2)

private theorem nonnegativeJoint (r : PMF (Fin 2 × Fin 3)) : 0 ≤ finiteConditionalEntropy r :=
  finiteConditionalEntropy_nonneg r

private theorem actualPair (t : Fin 4) :
    ((positiveCellEquiv p q ((refinement p q).index t)).val) = (q.index t, p.index t) := by
  rw [positiveCellEquiv_apply]
  exact Prod.ext_iff.mpr
    ((refinement_index_eq_iff p q _ _).mp ((refinement p q).index_embedding _ _))

end Composition.Segmentation.Tests
