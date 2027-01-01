/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationRetrieval.Interleaving
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for team-draft and balanced interleaving

* Team-draft interleaving of $(0, 1, 2, 3, 4)$ and $(3, 1, 4, 0, 2)$ with the coins $1, 0, 1$ labels
  the shown positions $A, B, B, A, A$, and with the opposite coins $B, A, A, B, B$.
* Balanced interleaving of $(0, 1, 2)$ and $(1, 2, 0)$ shows $(0, 1, 2)$ when the coin lets the
  first ranking start and $(1, 0, 2)$ otherwise.
* With a fair coin and one click at a uniform position independent of it, $(1, 2, 0)$ wins with
  probability $2/3$ and $(0, 1, 2)$ with probability $1/3$.
* A user whose only click is at the top position satisfies the hypotheses of the team-draft theorem,
  with two fair coins; both rankings then have the same probability to win.

The examples have no hypothesis.
-/

namespace CSLibExtTest.InformationRetrieval.Interleaving

open MeasureTheory ProbabilityTheory Cslib.InformationRetrieval.Interleaving

/-- Team-draft interleaving with the coins $1, 0, 1$ labels the positions $A, B, B, A, A$. -/
example : (teamDraft [0, 1, 2, 3, 4] [3, 1, 4, 0, 2] (fun r => decide (r % 2 = 0))).map
    Prod.snd = [true, false, false, true, true] := by
  decide

/-- With the opposite coins the labels are $B, A, A, B, B$. -/
example : (teamDraft [0, 1, 2, 3, 4] [3, 1, 4, 0, 2] (fun r => decide (r % 2 = 1))).map
    Prod.snd = [false, true, true, false, false] := by
  decide

/-- Balanced interleaving of $(0, 1, 2)$ and $(1, 2, 0)$ shows $(0, 1, 2)$ or $(1, 0, 2)$. -/
example : balanced [0, 1, 2] [1, 2, 0] true = [0, 1, 2] ∧
    balanced [0, 1, 2] [1, 2, 0] false = [1, 0, 2] := by
  decide

-- the fair coin and the uniform position, independent
private noncomputable abbrev Q : Measure (Bool × Fin 3) :=
  (uniformOn Set.univ : Measure Bool).prod (uniformOn Set.univ : Measure (Fin 3))

/-- With a fair coin and one click at a uniform position independent of it, $(1, 2, 0)$ wins with
probability $2/3$ and $(0, 1, 2)$ with probability $1/3$. -/
example : Q.real {ω | (balancedCredits [0, 1, 2] [1, 2, 0] (balanced [0, 1, 2] [1, 2, 0] ω.1)
        {(ω.2 : ℕ)}).2 < (balancedCredits [0, 1, 2] [1, 2, 0]
        (balanced [0, 1, 2] [1, 2, 0] ω.1) {(ω.2 : ℕ)}).1} = 1 / 3 ∧
      Q.real {ω | (balancedCredits [0, 1, 2] [1, 2, 0] (balanced [0, 1, 2] [1, 2, 0] ω.1)
        {(ω.2 : ℕ)}).1 < (balancedCredits [0, 1, 2] [1, 2, 0]
        (balanced [0, 1, 2] [1, 2, 0] ω.1) {(ω.2 : ℕ)}).2} = 2 / 3 := by
  have hX : HasLaw (fun ω : Bool × Fin 3 => ω.1) (uniformOn Set.univ) Q :=
    (measurePreserving_fst (μ := uniformOn Set.univ) (ν := uniformOn Set.univ)).hasLaw
  have hJ : AEMeasurable (fun ω : Bool × Fin 3 => ω.2) Q := measurable_snd.aemeasurable
  have hXJ : IndepFun (fun ω : Bool × Fin 3 => ω.1) (fun ω => ω.2) Q := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable hJ]
    simp only [Prod.mk.eta, Measure.map_id', Q]
    rw [Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul,
      one_smul]
  have hq (j : Fin 3) : Q.real {ω | ω.2 = j} = 1 / 3 := by
    have : {ω : Bool × Fin 3 | ω.2 = j} = Set.univ ×ˢ {j} := by
      ext ω
      simp
    rw [this, measureReal_prod_prod, measureReal_def, measureReal_def, measure_univ,
      uniformOn_univ, Measure.count_singleton]
    simp
  obtain ⟨h1, h2⟩ := balanced_example hX hJ hXJ
  rw [hq, hq] at h1
  rw [hq] at h2
  constructor
  · rw [h1]
    norm_num
  · rw [h2]
    norm_num

/-- A user whose only click is at the top position, with two fair coins: team-draft interleaving of
$(0, 1)$ and $(1, 0)$ gives both rankings the same probability to win. -/
example : (uniformOn Set.univ : Measure (Fin 2 → Bool)).real
      {ω | teamCredit (teamDraft [0, 1] [1, 0] (fun r => if h : r < 2 then ω ⟨r, h⟩ else false))
        {0} false < teamCredit (teamDraft [0, 1] [1, 0]
        (fun r => if h : r < 2 then ω ⟨r, h⟩ else false)) {0} true} =
    (uniformOn Set.univ : Measure (Fin 2 → Bool)).real
      {ω | teamCredit (teamDraft [0, 1] [1, 0] (fun r => if h : r < 2 then ω ⟨r, h⟩ else false))
        {0} true < teamCredit (teamDraft [0, 1] [1, 0]
        (fun r => if h : r < 2 then ω ⟨r, h⟩ else false)) {0} false} := by
  have hC : HasLaw (fun ω (r : Fin [0, 1].length) =>
      (fun r => if h : r < 2 then ω ⟨r, h⟩ else false) (r : ℕ))
      (uniformOn Set.univ) (uniformOn Set.univ : Measure (Fin 2 → Bool)) := by
    have : (fun (ω : Fin 2 → Bool) (r : Fin [0, 1].length) =>
        (fun r => if h : r < 2 then ω ⟨r, h⟩ else false) (r : ℕ)) = id := by
      funext ω r
      have hr : (r : ℕ) < 2 := by simpa using r.isLt
      simp only [hr, ↓reduceDIte, id]
      rfl
    rw [this]
    exact HasLaw.id
  exact measureReal_teamDraft_win_eq (by decide) (by decide) hC aemeasurable_const
    (indepFun_const_right _ _)

end CSLibExtTest.InformationRetrieval.Interleaving
