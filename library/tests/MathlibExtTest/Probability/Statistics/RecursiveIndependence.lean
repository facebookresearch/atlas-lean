/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.RecursiveIndependence
import MathlibExt.Probability.Statistics.RecursiveIndependenceSearch
import MathlibExt.Probability.Statistics.RecursiveIndependenceScores
import Mathlib.Tactic.NormNum

/-! # Controls for recursive independence testing -/

namespace MathlibExt.Probability.RecursiveIndependence.Test

open MeasureTheory ProbabilityTheory

-- A chain of two marginal detections, and one isolated candidate.
private def chain (i j : Fin 4) : Bool := decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2))

private theorem chainRun : SearchRun chain {0} {1, 2, 3} {1, 2} 6 := by
  have r₂ : SearchRun chain {2} {3} ∅ 1 := by
    convert SearchRun.stop (edge := chain) (F := {2}) (R := {3}) (by decide) using 1; decide
  have r₁ : SearchRun chain {1} {2, 3} {2} 3 := by
    have h := SearchRun.step (edge := chain) (F := {1}) (R := {2, 3})
      (D := ∅) (c := 1) (by decide) (by convert r₂ using 1 <;> decide)
    convert h using 1 <;> decide
  have h := SearchRun.step (edge := chain) (F := {0}) (R := {1, 2, 3})
    (D := {2}) (c := 3) (by decide) (by convert r₁ using 1 <;> decide)
  convert h using 1 <;> decide

example : SearchRun (fun _ _ : Fin 4 => false) {0} {1, 2, 3} ∅ 3 := by
  convert SearchRun.stop (edge := fun _ _ : Fin 4 => false) (F := {0}) (R := {1, 2, 3})
    (by decide) using 1; decide

example : ¬ Relation.ReflTransGen (fun a b => chain a b = true) 0 3 := by
  have h : SearchRun chain {0} (Finset.univ.erase 0) {1, 2} 6 := by
    convert chainRun using 1; decide
  intro path
  exact (by decide : (3 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)))
    (h.mem_iff_reachable.mpr ⟨by decide, path⟩)

-- Both routes have a tiny score, but not on both legs of the same route.
example : ¬ routeScore (Finset.univ : Finset (Fin 2)) (by simp)
    (fun i => if i = 0 then 0 else 1) (fun i => if i = 0 then 1 else 0) ≤ 1 / 2 := by
  rw [routeScore_le_iff]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, not_exists]
  intro i
  by_cases hi : i = 0 <;> simp [hi] <;> norm_num

example : routeScore (Finset.univ : Finset (Fin 2)) (by simp)
    (fun i => if i = 0 then 1 / 100 else 1) (fun i => if i = 0 then 1 / 50 else 0) ≤ 1 / 25 := by
  rw [routeScore_le_iff]
  refine ⟨0, Finset.mem_univ _, ?_, ?_⟩ <;> norm_num

-- With two p-values 0.03 and 0.04 at level 0.05, the first rank alone fails
-- (0.06) but BH keeps it because the second rank passes (0.04).
private noncomputable def raw (i : Fin 2) : ℝ := if i = 0 then 3 / 100 else 4 / 100

example : rankAdjusted Finset.univ raw 0 = 6 / 100 ∧ bhSeedScore raw 0 = 4 / 100 := by
  have enum : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have h₀ : Finset.univ.filter (fun j => raw j ≤ raw 0) = {0} := by
    ext j; fin_cases j <;> norm_num [raw]
  have h₁ : Finset.univ.filter (fun j => raw j ≤ raw 1) = Finset.univ := by
    ext j; fin_cases j <;> norm_num [raw]
  have above : Finset.univ.filter (fun j => raw 0 ≤ raw j) = Finset.univ := by
    ext j; fin_cases j <;> norm_num [raw]
  have r₀ : rankAdjusted Finset.univ raw 0 = 6 / 100 := by
    unfold rankAdjusted; rw [h₀]; norm_num [raw]
  have r₁ : rankAdjusted Finset.univ raw 1 = 4 / 100 := by
    unfold rankAdjusted; rw [h₁]; norm_num [raw]
  refine ⟨r₀, ?_⟩
  let F : Finset (Fin 2) := Finset.univ
  have hf : F.inf' (show F.Nonempty by simp [F]) (rankAdjusted F raw) = 4 / 100 := by
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ 1)).trans r₁.le
    · apply Finset.le_inf'
      intro j _
      fin_cases j
      · exact le_trans (by norm_num : (4 : ℝ) / 100 ≤ 6 / 100) r₀.ge
      · exact r₁.ge
  simp only [bhSeedScore, above]
  exact (congrArg (min (1 : ℝ)) hf).trans (by norm_num)

-- Once the seed set is empty, no pairwise score can turn a null seed into a discovery.
example (pair : Fin 1 → Fin 1 → ℝ) :
    assignedScores (1 / 20) (fun _ : Fin 1 => 1) pair 0 = 1 := by
  have seed : MathlibExt.Probability.Statistics.MultipleTesting.bhRejections
      (1 / 20) (fun _ : Fin 1 => (1 : ℝ)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    have hb := MathlibExt.Probability.Statistics.MultipleTesting.bhIndex_le
      (1 / 20) (fun _ : Fin 1 => (1 : ℝ))
    norm_num at h
    exact (by linarith [show (MathlibExt.Probability.Statistics.MultipleTesting.bhIndex
      (1 / 20) (fun _ : Fin 1 => (1 : ℝ)) : ℝ) ≤ 1 by exact_mod_cast hb] : False)
  simp only [assignedScores, seed]
  simp [extendScores, bhSeedScore, rankAdjusted]

-- On an actual product of one-point coordinates, every admissible context is independent;
-- positivity and both CWT axioms are simultaneously satisfiable.
private noncomputable abbrev unitLaw := Measure.pi (fun _ : Fin 3 => Measure.dirac PUnit.unit)

private theorem unitCI (A B S : Finset (Fin 3)) : BlockCI unitLaw A B S := by
  have eq : A.restrict (π := fun _ : Fin 3 => PUnit) = fun _ => fun _ => PUnit.unit :=
    Subsingleton.elim _ _
  unfold BlockCI
  split
  · rw [eq]; exact indepFun_const_left _ _
  · rw [eq]; exact condIndepFun_const_left (μ := unitLaw) _ _

example : IsPCWT unitLaw (fun _ : Fin 3 => Measure.dirac PUnit.unit) :=
  ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl,
    ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => unitCI ..,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => Or.inl (unitCI ..)⟩⟩

example : ¬ Relevant unitLaw 0 1 := by
  rintro ⟨_, S, _, _, h⟩
  exact h (unitCI ..)

end MathlibExt.Probability.RecursiveIndependence.Test
