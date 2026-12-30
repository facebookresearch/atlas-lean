/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.KolmogorovSinaiKsEntropyEqEntropyRelOfIsStrongGenerator
public import MathlibExt.Dynamics.Ergodic.BernoulliEntropy

/-!
# Kolmogorov–Sinai entropy of a Bernoulli shift

This module proves `ksEntropy_bernoulliShift`: for a finite alphabet `S` whose singletons are
measurable and a probability measure `p` on `S`, the one-sided shift on `ℕ → S` with the product
measure `Measure.infinitePi fun _ => p` has Kolmogorov–Sinai entropy
`-∑_{s ∈ S} p({s}) log p({s})`, with the natural logarithm.
-/

public section

namespace MathlibExt.Dynamics.KolmogorovSinaiWanted

open MeasureTheory
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy MathlibExt.Dynamics.Ergodic.BernoulliShift
open scoped ENNReal

-- Relabelling the atoms of a partition by an equivalence does not change its entropy relative
-- to `T`.
private theorem entropyRel_comp_equiv {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (T : α → α) {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (ξ : ι → Set α) : entropyRel μ T (ξ ∘ e) = entropyRel μ T ξ := by
  unfold entropyRel partitionEntropy
  congr 1
  funext n
  congr 2
  exact Fintype.sum_equiv ((Equiv.refl (Fin n)).arrowCongr e) _ _ fun _ => rfl

-- The time-zero cylinders `{x | x 0 = s}` and their preimages under the iterates of the shift
-- generate the product σ-algebra of `ℕ → S`: the coordinate `x k` lies in `A` exactly when
-- `σ^[k] x` lies in one of the cylinders of the symbols in `A`.
private theorem pi_le_generateFrom_timeZero {S : Type*} [MeasurableSpace S] {r : ℕ}
    (e : Fin r ≃ S) :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → S)) ≤ MeasurableSpace.generateFrom
      (Set.range fun q : ℕ × Fin r =>
        shift^[q.1] ⁻¹' (Ergodic.BernoulliEntropy.timeZeroPartition ∘ e) q.2) := by
  refine iSup_le fun k => MeasurableSpace.comap_le_iff_le_map.2 fun A _ => ?_
  have hA : (fun x : ℕ → S => x k) ⁻¹' A = ⋃ i ∈ {i : Fin r | e i ∈ A},
      shift^[k] ⁻¹' (Ergodic.BernoulliEntropy.timeZeroPartition ∘ e) i := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, Function.comp_apply,
      Ergodic.BernoulliEntropy.timeZeroPartition, shift_iterate_apply, zero_add, exists_prop]
    constructor
    · intro hx
      exact ⟨e.symm (x k), by simpa using hx, by simp⟩
    · rintro ⟨i, hi, hx⟩
      rwa [hx]
  change MeasurableSet[MeasurableSpace.generateFrom _] ((fun x : ℕ → S => x k) ⁻¹' A)
  rw [hA]
  exact MeasurableSet.biUnion (Set.to_countable _) fun i _ =>
    MeasurableSpace.measurableSet_generateFrom ⟨(k, i), rfl⟩

/-- **Entropy of a Bernoulli shift.** The Bernoulli scheme on a finite alphabet `S` with
probability vector `p` has Kolmogorov–Sinai entropy `-∑_{s ∈ S} p(s) log p(s)`
(O. Sarig, *Lecture Notes on Ergodic Theory*, Proposition 4.6, where `log = log₂`; with the
natural logarithm of `partitionEntropy` both sides are rescaled by the same factor). The
computation goes through the generator theorem applied to the partition into 1-cylinders. -/
theorem ksEntropy_bernoulliShift {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (p : Measure S) [IsProbabilityMeasure p] :
    ksEntropy (Measure.infinitePi fun _ : ℕ => p) (shift : (ℕ → S) → ℕ → S) =
      ENNReal.ofReal (∑ s, Real.negMulLog (p {s}).toReal) := by
  set e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  have h0 := Ergodic.BernoulliEntropy.isMeasurablePartition_timeZero (S := S)
    (Measure.infinitePi fun _ : ℕ => p)
  -- The time-zero partition relabelled by `e` is still a measurable partition.
  have hξ : IsMeasurablePartition (Measure.infinitePi fun _ : ℕ => p)
      (Ergodic.BernoulliEntropy.timeZeroPartition ∘ e) :=
    { measurableSet := fun i => h0.measurableSet (e i)
      aedisjoint := fun i j hij => h0.aedisjoint (e.injective.ne hij)
      measure_compl_iUnion := by
        rw [show (⋃ i, (Ergodic.BernoulliEntropy.timeZeroPartition ∘ e) i) =
            ⋃ i, Ergodic.BernoulliEntropy.timeZeroPartition (S := S) i from
          e.surjective.iUnion_comp _]
        exact h0.measure_compl_iUnion }
  -- Sinai's generator theorem for the time-zero partition, then its relative entropy
  -- (`entropyRel_timeZero`).
  rw [ksEntropy_eq_entropyRel_of_isStrongGenerator (measurePreserving_shift p) hξ,
    entropyRel_comp_equiv, Ergodic.BernoulliEntropy.entropyRel_timeZero]
  intro s hs
  exact ⟨s, pi_le_generateFrom_timeZero e s hs, by rfl⟩

end MathlibExt.Dynamics.KolmogorovSinaiWanted
