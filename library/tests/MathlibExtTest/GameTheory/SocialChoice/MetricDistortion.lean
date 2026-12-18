/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.MetricDistortion
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-! # Checks for metric elections and distortion

Every profile is consistent with the zero pseudometric. The ratio `costRatio` is `1` at `0 / 0`,
`∞` at `1 / 0` and `3 / 2` at `3 / 2`. For finite voters and finite (and, for randomized rules,
nonempty) candidates, every deterministic and every randomized voting rule has distortion at
least `1`, and a deterministic rule has the distortion of the randomized rule that chooses its
candidate with probability `1`. For one voter at a candidate `0` and a candidate `1` at
distance `1`, the constant rule choosing `1` has distortion `∞`. -/

namespace MathlibExtTest.GameTheory.SocialChoice.MetricDistortion

open MathlibExt.GameTheory.SocialChoice.MetricDistortion
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open scoped ENNReal

-- The strict total order on a finite type that ranks `a` above `b` when `e a < e b`.
private def rankBy {C : Type*} {n : ℕ} (e : C ≃ Fin n) : MathlibExt.Order.StrictTotalOrder C where
  lt a b := e a < e b
  irrefl _ := lt_irrefl _
  trans := lt_trans
  total h := lt_or_gt_of_ne (e.injective.ne h)

-- The pseudometric of positions on the real line.
private noncomputable def lineMetric {X : Type*} (p : X → ℝ) : PseudoMetric X ℝ where
  toFun x y := |p x - p y|
  refl' _ := by simp
  symm' _ _ := abs_sub_comm _ _
  triangle' _ _ _ := abs_sub_le _ _ _

-- At the zero pseudometric every social cost vanishes.
private theorem socialCost_bot {V C : Type*} [Fintype V] (c : C) :
    socialCost (⊥ : PseudoMetric (V ⊕ C) ℝ) c = 0 := by
  simp [socialCost]

/-- Every profile is consistent with the zero pseudometric. -/
example {V C : Type*} (σ : Profile C V) : IsConsistent σ ⊥ := by
  intro v a b h
  simp at h

/-- `costRatio 0 0 = 1`. -/
example : costRatio 0 0 = 1 := by
  simp [costRatio]

/-- `costRatio 1 0 = ∞`. -/
example : costRatio 1 0 = ∞ := by
  simp [costRatio]

/-- `costRatio 3 2 = 3 / 2`. -/
example : costRatio 3 2 = 3 / 2 := by
  simp [costRatio]

/-- For finite `V` and `C`, every deterministic voting rule has distortion at least `1`. -/
example {V C : Type*} [Fintype V] [Fintype C] (f : Profile C V → C) : 1 ≤ distortion f := by
  set σ : Profile C V := fun _ => rankBy (Fintype.equivFin C)
  have hc : (⨅ c, ENNReal.ofReal (socialCost (⊥ : PseudoMetric (V ⊕ C) ℝ) c)) = 0 :=
    le_antisymm ((iInf_le _ (f σ)).trans (by simp [socialCost_bot])) bot_le
  refine le_iSup_of_le σ (le_iSup_of_le ⊥ (le_iSup_of_le (fun v a b h => by simp at h) ?_))
  rw [hc, socialCost_bot]
  simp [costRatio]

/-- For finite `V` and finite nonempty `C`, every randomized voting rule has distortion at least
`1`. -/
example {V C : Type*} [Fintype V] [Fintype C] [Nonempty C] (f : Profile C V → PMF C) :
    1 ≤ randomizedDistortion f := by
  set σ : Profile C V := fun _ => rankBy (Fintype.equivFin C)
  obtain ⟨c₀⟩ := (inferInstance : Nonempty C)
  have hc : (⨅ c, ENNReal.ofReal (socialCost (⊥ : PseudoMetric (V ⊕ C) ℝ) c)) = 0 :=
    le_antisymm ((iInf_le _ c₀).trans (by simp [socialCost_bot])) bot_le
  refine le_iSup_of_le σ (le_iSup_of_le ⊥ (le_iSup_of_le (fun v a b h => by simp at h) ?_))
  rw [hc]
  simp [costRatio, socialCost_bot]

/-- A deterministic voting rule has the distortion of the randomized rule that chooses its
candidate with probability `1`. -/
example {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (f : Profile C V → C) :
    randomizedDistortion (fun σ => PMF.pure (f σ)) = distortion f := by
  unfold randomizedDistortion distortion
  congr! with σ d _
  simp [PMF.pure_apply]

-- The positions on the line of one voter, at the candidate `0`, and of the candidates `0, 1`.
private def position : Unit ⊕ Fin 2 → ℝ
  | .inl _ => 0
  | .inr c => (c : ℕ)

-- One voter at the candidate `0`, and the candidate `1` at distance `1`.
private noncomputable def oneVoterMetric : PseudoMetric (Unit ⊕ Fin 2) ℝ :=
  lineMetric position

private theorem oneVoterMetric_apply (c : Fin 2) :
    oneVoterMetric (.inl ()) (.inr c) = (c : ℕ) := by
  simp [oneVoterMetric, lineMetric, position]

/-- For one voter at the candidate `0` and the candidate `1` at distance `1`, the constant rule
choosing `1` has distortion `∞`. -/
example : distortion (fun _ : Profile (Fin 2) Unit => (1 : Fin 2)) = ∞ := by
  set σ : Profile (Fin 2) Unit := fun _ => rankBy (Equiv.refl (Fin 2))
  have hcons : IsConsistent σ oneVoterMetric := by
    intro v a b h
    change a < b
    rw [oneVoterMetric_apply, oneVoterMetric_apply] at h
    fin_cases a <;> fin_cases b <;> first | decide | (norm_num at h)
  have h0 : (⨅ c, ENNReal.ofReal (socialCost oneVoterMetric c)) = 0 :=
    le_antisymm ((iInf_le _ 0).trans (by simp [socialCost, oneVoterMetric_apply])) bot_le
  have h1 : socialCost oneVoterMetric 1 = 1 := by
    simp [socialCost, oneVoterMetric_apply]
  refine le_antisymm le_top (le_iSup_of_le σ (le_iSup_of_le oneVoterMetric
    (le_iSup_of_le hcons ?_)))
  rw [h0, h1]
  simp [costRatio]

end MathlibExtTest.GameTheory.SocialChoice.MetricDistortion
