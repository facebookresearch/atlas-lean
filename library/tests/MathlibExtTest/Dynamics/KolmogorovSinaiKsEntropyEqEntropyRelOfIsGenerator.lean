/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.KolmogorovSinaiKsEntropyEqEntropyRelOfIsGenerator

/-! # Tests for Sinai's generator theorem -/

namespace MathlibExtTest.Dynamics.KolmogorovSinaiKsEntropyEqEntropyRelOfIsGenerator

open MeasureTheory ProbabilityTheory
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open MathlibExt.Dynamics.KolmogorovSinaiWanted

private def cycle : Fin 3 ≃ᵐ Fin 3 where
  toEquiv :=
    { toFun := (· + 1)
      invFun := (· - 1)
      left_inv := fun x => add_sub_cancel_right x 1
      right_inv := fun x => sub_add_cancel x 1 }
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

private noncomputable def uniform : Measure (Fin 3) := uniformOn Set.univ

private instance : IsProbabilityMeasure uniform :=
  instIsProbabilityMeasure_uniformOn_univ

private lemma cycle_preserving : MeasurePreserving cycle uniform uniform := by
  refine ⟨cycle.measurable, Measure.ext_of_singleton fun a => ?_⟩
  have hpre : cycle ⁻¹' {a} = {cycle.symm a} := by
    ext x
    exact cycle.toEquiv.eq_symm_apply.symm
  rw [Measure.map_apply cycle.measurable (measurableSet_singleton _), hpre]
  simp [uniform, uniformOn_univ]

private def atoms : Fin 2 → Set (Fin 3) := ![{0}, {0}ᶜ]

private lemma atoms_partition : IsMeasurablePartition uniform atoms where
  measurableSet i := by
    fin_cases i
    · exact measurableSet_singleton _
    · exact (measurableSet_singleton _).compl
  aedisjoint i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_compl_right.aedisjoint
    · exact disjoint_compl_left.aedisjoint
    · exact absurd rfl hij
  measure_compl_iUnion := by
    have h : (⋃ i, atoms i) = Set.univ := Set.eq_univ_of_forall fun x => by
      by_cases hx : x = 0
      · exact Set.mem_iUnion.2 ⟨0, hx⟩
      · exact Set.mem_iUnion.2 ⟨1, hx⟩
    simp [h]

-- The second atom contains both 1 and 2. Forward and inverse iterates separate them.
example : ksEntropy uniform cycle = entropyRel uniform cycle atoms := by
  refine ksEntropy_eq_entropyRel_of_isGenerator cycle cycle_preserving atoms_partition ?_
  intro s _
  let G := Set.range (fun q : ℕ × Fin 2 => cycle^[q.1] ⁻¹' atoms q.2) ∪
    Set.range (fun q : ℕ × Fin 2 => cycle.symm^[q.1] ⁻¹' atoms q.2)
  have h0 : ({0} : Set (Fin 3)) ∈ G := Or.inl ⟨(0, 0), rfl⟩
  have h1 : ({1} : Set (Fin 3)) ∈ G := Or.inr ⟨(1, 0), by
    ext x
    change x - 1 = 0 ↔ x = 1
    fin_cases x <;> decide⟩
  have h2 : ({2} : Set (Fin 3)) ∈ G := Or.inl ⟨(1, 0), by
    ext x
    change x + 1 = 0 ↔ x = 2
    fin_cases x <;> decide⟩
  have hs : ∀ i : Fin 3, MeasurableSet[MeasurableSpace.generateFrom G] ({i} : Set (Fin 3)) := by
    intro i
    fin_cases i
    · exact MeasurableSpace.measurableSet_generateFrom h0
    · exact MeasurableSpace.measurableSet_generateFrom h1
    · exact MeasurableSpace.measurableSet_generateFrom h2
  refine ⟨s, ?_, .rfl⟩
  change MeasurableSet[MeasurableSpace.generateFrom G] s
  rw [← Set.biUnion_of_singleton s]
  exact MeasurableSet.biUnion s.toFinite.countable fun i _ => hs i

end MathlibExtTest.Dynamics.KolmogorovSinaiKsEntropyEqEntropyRelOfIsGenerator
