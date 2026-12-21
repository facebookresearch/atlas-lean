/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.HalmosGenericWeakMixing.Defs
public import MathlibExt.MeasureTheory.Measure.StandardIsomorphism
public import MathlibExt.Dynamics.Ergodic.BernoulliShiftTwoSided

/-!
# A weakly mixing automorphism of every atomless standard probability space

The two-sided Bernoulli shift is mixing, hence weakly mixing; transporting it by the
isomorphism theorem gives a weakly mixing automorphism of every atomless standard probability
space.
-/

@[expose] public section

-- The frozen namespace of the wanted statement repeats `Dynamics`.
set_option linter.dupNamespace false

namespace MathlibExt.Dynamics.HalmosGenericWeakMixingWanted
namespace Dynamics
namespace HalmosGenericWeakMixingProblem

open MeasureTheory Filter Topology
open scoped symmDiff ENNReal

variable {X : Type*} [MeasurableSpace X]

open MathlibExt.Dynamics.Ergodic.Mixing MathlibExt.Dynamics.Ergodic.BernoulliShift

-- A mixing automorphism is weakly mixing: the terms of the Cesàro means tend to `0`.
private theorem isWeaklyMixing_of_isMixing {m : Measure X} [IsProbabilityMeasure m]
    (T : Automorphism m) (h : IsMixing (T.toEquiv : X → X) m) : IsWeaklyMixing m T := by
  intro A B hA hB
  have h1 := (ENNReal.tendsto_toReal (ENNReal.mul_ne_top (measure_ne_top m B)
    (measure_ne_top m A))).comp (h.tendsto_measure_inter_preimage hB hA)
  have h2 : Tendsto (fun n : ℕ => |(m ((T.toEquiv : X → X)^[n] ⁻¹' A ∩ B)).toReal -
      (m A).toReal * (m B).toReal|) atTop (𝓝 0) := by
    have := (h1.sub_const ((m B * m A).toReal)).abs
    simpa [Function.comp_def, Set.inter_comm B, mul_comm] using this
  simpa [div_eq_inv_mul] using h2.cesaro

-- Conjugating a mixing map by a measure-preserving isomorphism gives a mixing map.
private theorem isMixing_conj {Y : Type*} [MeasurableSpace Y] {m : Measure X}
    [IsProbabilityMeasure m] {P : Measure Y} [IsProbabilityMeasure P] (Φ : X ≃ᵐ Y)
    (hΦ : MeasurePreserving Φ m P) (σ : Y ≃ᵐ Y) (hσ : IsMixing σ P) :
    IsMixing (Φ.trans (σ.trans Φ.symm)) m where
  measurePreserving := ((hΦ.symm _).comp hσ.measurePreserving).comp hΦ
  tendsto_measure_inter_preimage A B hA hB := by
    have hit : ∀ (n : ℕ) (x : X),
        (Φ.trans (σ.trans Φ.symm) : X → X)^[n] x = Φ.symm (σ^[n] (Φ x)) := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
        simp
    have hpre : ∀ C : Set X, m C = P (Φ.symm ⁻¹' C) := fun C => by
      rw [← hΦ.measure_preimage_equiv]
      congr 1
      ext x
      simp
    rw [hpre A, hpre B]
    refine (hσ.tendsto_measure_inter_preimage (Φ.symm.measurable hA)
      (Φ.symm.measurable hB)).congr fun n => ?_
    rw [hpre]
    congr 1
    ext y
    simp [hit]

-- The fair coin on `Bool`.
private noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

private theorem coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  cases b <;> simp [coin]

-- A point of `ℤ → Bool` lies in cylinders of fair-coin measure `2⁻ⁿ` for every `n`.
private instance : NullSingletonClass (Measure.infinitePi fun _ : ℤ => coin) where
  measure_singleton x := by
    refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := 2⁻¹) (by norm_num)) fun n => ?_) zero_le
    calc (Measure.infinitePi fun _ : ℤ => coin) {x}
        ≤ (Measure.infinitePi fun _ : ℤ => coin)
            (Set.pi (Finset.Ico (0 : ℤ) n : Set ℤ) fun i => {x i}) :=
          measure_mono (Set.singleton_subset_iff.2 fun i _ => rfl)
      _ = ∏ i ∈ Finset.Ico (0 : ℤ) n, coin {x i} :=
          Measure.infinitePi_pi _ fun i _ => measurableSet_singleton _
      _ = 2⁻¹ ^ n := by simp [coin_singleton]

/-- **Existence of a weakly mixing automorphism.** Let $X$ be a standard Borel space and $m$ a
probability measure on $X$ under which every singleton has measure $0$. Then $(X, m)$ has a
weakly mixing automorphism. -/
theorem exists_isWeaklyMixing [StandardBorelSpace X] (m : Measure X) [IsProbabilityMeasure m]
    [NullSingletonClass m] : ∃ T : Automorphism m, IsWeaklyMixing m T := by
  obtain ⟨Φ, hΦ⟩ := MathlibExt.StandardProbabilitySpace.exists_measurableEquiv m
    (Measure.infinitePi fun _ : ℤ => coin)
  have h := isMixing_conj Φ hΦ twoSidedShiftEquiv (isMixing_twoSidedShift coin)
  exact ⟨⟨_, h.measurePreserving⟩, isWeaklyMixing_of_isMixing _ h⟩

end HalmosGenericWeakMixingProblem
end Dynamics

end MathlibExt.Dynamics.HalmosGenericWeakMixingWanted
