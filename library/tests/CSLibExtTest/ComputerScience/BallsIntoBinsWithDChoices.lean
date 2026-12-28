/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.BallsIntoBinsWithDChoices

/-!
# Tests for balls into bins with $d$ choices

With two choices, the rules that break a tie toward the first or toward the second drawn bin give
different greedy placements of four balls into three bins and, for two balls in two bins,
different maximum loads. The rule also changes the law: one ball in two bins lands in bin $0$
with probability $2/4$ when ties go to the first drawn bin and $3/4$ when they go to the smaller
bin label. With two bins and two balls, the balls share a bin with probability $4/16$ with two
choices and $2/4$ with one. For every rule, the loads at the end add up to the number of balls,
and each ball goes into the drawn bin whose index the rule picks from the bins drawn for the
earlier balls and their placement, hence into a drawn bin of least load at its arrival; with one
choice, each ball goes into its only drawn bin. There is no rule for zero choices, and there is
one for every positive number of choices. The uniform measure on choice sequences is the product
of the uniform measures on the bins, one for each draw. The law of the greedy placement is a
probability measure when there is a bin, the zero measure when there is no bin, a ball and a
choice, and, with one choice, the uniform law on placements.
-/

namespace CSLibExtTest.ComputerScience.BallsIntoBinsWithDChoices

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Combinatorics.BallsIntoBins
open Cslib.Algorithms.Lean.BallsIntoBins

/-- With two choices, the rule that breaks a tie toward the first drawn bin. -/
private def tieToFirst (n : ℕ) : TieBreakingRule n 2 where
  pick _ f v := if load f (v 0) ≤ load f (v 1) then 0 else 1
  load_pick_le _ f v k := by
    fin_cases k <;> dsimp only <;> split_ifs <;> simp <;> omega

/-- With two choices, the rule that breaks a tie toward the second drawn bin. -/
private def tieToSecond (n : ℕ) : TieBreakingRule n 2 where
  pick _ f v := if load f (v 1) ≤ load f (v 0) then 1 else 0
  load_pick_le _ f v k := by
    fin_cases k <;> dsimp only <;> split_ifs <;> simp <;> omega

/-- With two choices, the rule that breaks a tie toward the drawn bin of smaller label. -/
private def tieToSmallerLabel (n : ℕ) : TieBreakingRule n 2 where
  pick _ f v :=
    if load f (v 0) < load f (v 1) then 0
    else if load f (v 1) < load f (v 0) then 1
    else if v 0 ≤ v 1 then 0 else 1
  load_pick_le _ f v k := by
    fin_cases k <;> dsimp only <;> split_ifs <;> simp <;> omega

/-- With one choice, the rule that returns the only index. -/
private def onlyChoice (n : ℕ) : TieBreakingRule n 1 where
  pick _ _ _ := 0
  load_pick_le _ _ _ k := by rw [Subsingleton.elim k 0]

/-- Four balls into three bins, each ball drawing two bins. -/
private def choices₀ : Fin 4 → Fin 2 → Fin 3 := ![![0, 1], ![0, 1], ![1, 2], ![2, 0]]

-- Ball 0 meets a tie, ball 1 goes to the empty bin 1, ball 2 to the empty bin 2, and ball 3
-- meets a tie between bins 2 and 0.
example : greedyPlacement (tieToFirst 3) choices₀ = ![0, 1, 2, 2] := by decide

example : greedyPlacement (tieToSecond 3) choices₀ = ![1, 0, 2, 0] := by decide

example : (fun j => load (greedyPlacement (tieToFirst 3) choices₀) j) = ![1, 1, 2] := by decide

example : maxLoad (greedyPlacement (tieToFirst 3) choices₀) = 2 := by decide

/-- Two balls into two bins: the first ball draws both bins, the second draws the first bin
twice. -/
private def choices₁ : Fin 2 → Fin 2 → Fin 2 := ![![0, 1], ![0, 0]]

-- The tie of the first ball decides the maximum load.
example : maxLoad (greedyPlacement (tieToFirst 2) choices₁) = 2 := by decide

example : maxLoad (greedyPlacement (tieToSecond 2) choices₁) = 1 := by decide

variable {n d : ℕ}

/-- The loads at the end add up to the number of balls. -/
example {m : ℕ} (ρ : TieBreakingRule n d) (c : Fin m → Fin d → Fin n) :
    ∑ j, load (greedyPlacement ρ c) j = m := by
  classical
  unfold load
  rw [← Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

/-- The greedy placement, restricted to the first `i` balls, is the greedy placement of their
choices. -/
private theorem greedyPlacement_castLE (ρ : TieBreakingRule n d) :
    ∀ {m : ℕ} (c : Fin m → Fin d → Fin n) {i : ℕ} (h : i ≤ m),
      (fun b : Fin i => greedyPlacement ρ c (Fin.castLE h b)) =
        greedyPlacement ρ fun b : Fin i => c (Fin.castLE h b)
  | 0, c, i, h => by
    obtain rfl : i = 0 := Nat.le_zero.mp h
    funext b
    exact b.elim0
  | m + 1, c, i, h => by
    rcases Nat.lt_or_ge i (m + 1) with hi | hi
    · have him : i ≤ m := Nat.le_of_lt_succ hi
      have := greedyPlacement_castLE ρ (fun b : Fin m => c b.castSucc) him
      funext b
      have hb : (Fin.castLE h b) = (Fin.castLE him b).castSucc := rfl
      rw [hb]
      simp only [greedyPlacement, Fin.snoc_castSucc]
      exact congrFun this b
    · obtain rfl : i = m + 1 := Nat.le_antisymm h hi
      rfl

/-- Ball `i` goes into its drawn bin whose index the rule picks from the bins drawn for the earlier
balls and their placement. -/
private theorem greedyPlacement_apply (ρ : TieBreakingRule n d) {m : ℕ}
    (c : Fin m → Fin d → Fin n) (i : Fin m) :
    greedyPlacement ρ c i =
      c i (ρ.pick (fun b : Fin i => c (Fin.castLE Fin.is_le' b))
        (fun b : Fin i => greedyPlacement ρ c (Fin.castLE Fin.is_le' b)) (c i)) := by
  have h := congrFun (greedyPlacement_castLE ρ c (Nat.succ_le_of_lt i.isLt)) (Fin.last i)
  have hlast : Fin.castLE (Nat.succ_le_of_lt i.isLt) (Fin.last (i : ℕ)) = i := Fin.ext rfl
  rw [hlast] at h
  rw [h]
  simp only [greedyPlacement, Fin.snoc_last]
  rw [hlast]
  congr 2
  exact (greedyPlacement_castLE ρ c Fin.is_le').symm

/-- Every ball goes into one of its drawn bins, of least load among them under the placement of
the earlier balls. -/
example (ρ : TieBreakingRule n d) {m : ℕ} (c : Fin m → Fin d → Fin n) (i : Fin m) :
    (∃ k, greedyPlacement ρ c i = c i k) ∧
      ∀ k, load (fun b : Fin i => greedyPlacement ρ c (Fin.castLE Fin.is_le' b))
          (greedyPlacement ρ c i) ≤
        load (fun b : Fin i => greedyPlacement ρ c (Fin.castLE Fin.is_le' b)) (c i k) := by
  rw [greedyPlacement_apply ρ c i]
  exact ⟨⟨_, rfl⟩, ρ.load_pick_le _ _ _⟩

/-- With one choice, every ball goes into its drawn bin. -/
private theorem greedyPlacement_one (ρ : TieBreakingRule n 1) {m : ℕ}
    (c : Fin m → Fin 1 → Fin n) : greedyPlacement ρ c = fun i => c i 0 := by
  funext i
  rw [greedyPlacement_apply ρ c i, Subsingleton.elim (ρ.pick _ _ _) 0]

/-- There is no tie-breaking rule for zero choices. -/
example : IsEmpty (TieBreakingRule n 0) :=
  ⟨fun ρ => (ρ.pick (i := 0) Fin.elim0 Fin.elim0 Fin.elim0).elim0⟩

/-- There is a tie-breaking rule for every positive number of choices: return an index of least
load. -/
example [NeZero d] : Nonempty (TieBreakingRule n d) := by
  classical
  exact ⟨{ pick := fun _ f v => (Finset.univ.exists_min_image (fun k => load f (v k))
              Finset.univ_nonempty).choose
           load_pick_le := fun _ f v k => ((Finset.univ.exists_min_image (fun k => load f (v k))
              Finset.univ_nonempty).choose_spec.2 k (Finset.mem_univ k)) }⟩

/-- The uniform measure on choice sequences is the product of the uniform measures on the bins,
one for each ball and each draw. -/
example (m : ℕ) : uniformOn (Set.univ : Set (Fin m → Fin d → Fin n)) =
    Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d => uniformOn (Set.univ : Set (Fin n)) := by
  rw [← Set.pi_univ Set.univ, uniformOn_pi]
  congr 1
  funext i
  rw [← Set.pi_univ Set.univ, uniformOn_pi]

/-- With at least one bin, the law of the greedy placement is a probability measure. -/
example [NeZero n] (m : ℕ) (ρ : TieBreakingRule n d) :
    IsProbabilityMeasure (greedyPlacementLaw m ρ) := by
  unfold greedyPlacementLaw
  infer_instance

/-- With no bin, at least one ball and at least one choice, there is no choice sequence, and the
law of the greedy placement is the zero measure. -/
example (m : ℕ) (ρ : TieBreakingRule 0 (d + 1)) : greedyPlacementLaw (m + 1) ρ = 0 := by
  rw [greedyPlacementLaw, Measure.eq_zero_of_isEmpty (uniformOn _), Measure.map_zero]

/-- With one choice, the law of the greedy placement is the uniform law on placements. -/
example (m : ℕ) (ρ : TieBreakingRule n 1) :
    greedyPlacementLaw m ρ = uniformOn (Set.univ : Set (Fin m → Fin n)) := by
  classical
  let e : (Fin m → Fin 1 → Fin n) ≃ (Fin m → Fin n) :=
    Equiv.piCongrRight fun _ => Equiv.funUnique (Fin 1) (Fin n)
  have he : greedyPlacement ρ = e := by
    funext c
    rw [greedyPlacement_one ρ c]
    rfl
  refine Measure.ext_of_singleton fun f => ?_
  rw [greedyPlacementLaw, he, Measure.map_apply Measurable.of_discrete (measurableSet_singleton f),
    uniformOn_univ, uniformOn_univ, Fintype.card_congr e]
  congr 1
  rw [show e ⁻¹' {f} = {e.symm f} by ext; simp [Equiv.eq_symm_apply],
    Measure.count_singleton, Measure.count_singleton]

/-- The law of the greedy placement gives a set of placements the proportion of choice sequences
whose greedy placement lies in it. -/
private theorem greedyPlacementLaw_apply (m : ℕ) (ρ : TieBreakingRule n d)
    (A : Set (Fin m → Fin n)) [DecidablePred (· ∈ A)] :
    greedyPlacementLaw m ρ A =
      (Finset.univ.filter fun c : Fin m → Fin d → Fin n => greedyPlacement ρ c ∈ A).card /
        Fintype.card (Fin m → Fin d → Fin n) := by
  rw [greedyPlacementLaw, Measure.map_apply Measurable.of_discrete (Set.toFinite A).measurableSet,
    uniformOn_univ, ← Measure.count_apply_finset]
  congr 2
  ext c
  simp

-- One ball, two bins, two choices: the ball lands in bin 0 with probability 2/4 when ties go to
-- the first drawn bin and 3/4 when they go to the smaller label, so the law depends on the rule.
example : greedyPlacementLaw 1 (tieToFirst 2) {f | f 0 = 0} = 2 / 4 := by
  rw [greedyPlacementLaw_apply]
  congr 1

example : greedyPlacementLaw 1 (tieToSmallerLabel 2) {f | f 0 = 0} = 3 / 4 := by
  rw [greedyPlacementLaw_apply]
  congr 1

-- Two balls, two bins: with two choices the balls share a bin for 4 of the 16 choice sequences,
-- with one choice for 2 of the 4.
example : greedyPlacementLaw 2 (tieToFirst 2) {f | f 0 = f 1} = 4 / 16 := by
  rw [greedyPlacementLaw_apply]
  congr 1

example : greedyPlacementLaw 2 (onlyChoice 2) {f | f 0 = f 1} = 2 / 4 := by
  rw [greedyPlacementLaw_apply]
  congr 1

end CSLibExtTest.ComputerScience.BallsIntoBinsWithDChoices
