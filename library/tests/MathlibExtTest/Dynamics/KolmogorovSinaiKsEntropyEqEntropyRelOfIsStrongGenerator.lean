/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import MathlibExt.Dynamics.KolmogorovSinaiKsEntropyEqEntropyRelOfIsStrongGenerator
import MathlibExt.Dynamics.Ergodic.BernoulliEntropy
/-!
# Tests of Sinai's strong generator theorem
The time-zero partition gives the entropy formula for finite one-sided Bernoulli shifts.
-/
open MeasureTheory
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open MathlibExt.Dynamics.Ergodic.BernoulliShift
open MathlibExt.Dynamics.Ergodic.BernoulliEntropy
open MathlibExt.Dynamics.KolmogorovSinaiWanted
open scoped ENNReal
private lemma timeZero_generates (r : ℕ) :
    (inferInstance : MeasurableSpace (ℕ → Fin r)) ≤ MeasurableSpace.generateFrom
      (Set.range (fun q : ℕ × Fin r => shift^[q.1] ⁻¹' timeZeroPartition q.2)) := by
  change MeasurableSpace.pi ≤ _
  rw [MeasurableSpace.pi_eq_generateFrom_projections]
  apply MeasurableSpace.generateFrom_le
  rintro B ⟨k, A, _, rfl⟩
  have heq : Function.eval k ⁻¹' A =
      ⋃ i ∈ A, shift^[k] ⁻¹' timeZeroPartition i := by
    ext x
    simp [timeZeroPartition, shift_iterate_apply]
  rw [heq]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    MeasurableSpace.measurableSet_generateFrom ⟨(k, i), rfl⟩
private lemma bernoulli_entropy (r : ℕ) (p : Measure (Fin r)) [IsProbabilityMeasure p] :
    ksEntropy (Measure.infinitePi fun _ : ℕ => p) shift =
      ENNReal.ofReal (∑ i, Real.negMulLog (p {i}).toReal) := by
  rw [ksEntropy_eq_entropyRel_of_isStrongGenerator (measurePreserving_shift p)
    (isMeasurablePartition_timeZero _)]
  · exact entropyRel_timeZero p
  · intro s hs
    exact ⟨s, timeZero_generates r s hs, Filter.Eventually.of_forall fun _ => Iff.rfl⟩
example :
    ksEntropy (Measure.infinitePi fun _ : ℕ =>
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))) shift =
      ENNReal.ofReal (∑ i : Fin 2,
        Real.negMulLog ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))) {i}).toReal) :=
  bernoulli_entropy 2 _
example (p : Measure (Fin 3)) [IsProbabilityMeasure p] :
    ksEntropy (Measure.infinitePi fun _ : ℕ => p) shift =
      entropyRel (Measure.infinitePi fun _ : ℕ => p) shift timeZeroPartition := by
  rw [bernoulli_entropy, entropyRel_timeZero]

example :
    ksEntropy (Measure.infinitePi fun _ : ℕ =>
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))) shift =
      ENNReal.ofReal (Real.log 2) := by
  rw [bernoulli_entropy]
  congr 1
  norm_num [ProbabilityTheory.uniformOn_univ, Fin.sum_univ_two, Real.negMulLog,
    Real.log_div]
  ring
