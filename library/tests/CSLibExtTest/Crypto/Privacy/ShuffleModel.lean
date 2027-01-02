/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.ShuffleModel

/-!
# Tests of local and shuffled privacy for general report laws
-/

open MeasureTheory Cslib.Crypto.Privacy

namespace Cslib.Crypto.PrivacyTests

variable {X Ω : Type*} [MeasurableSpace Ω]

-- Local reports keep their user marginals, with no discreteness assumption.
example (R : X → ProbabilityMeasure Ω) (n : ℕ) (x : Fin n → X) (i : Fin n) :
    (shufflePrivacy.localLaw R n x : Measure (Fin n → Ω)).map (fun z ↦ z i) = R (x i) :=
  (measurePreserving_eval (fun j ↦ (R (x j) : Measure Ω)) i).map_eq

-- A constant randomizer is private in both models, including for the empty dataset.
example (μ : ProbabilityMeasure Ω) (n : ℕ) (k : Ω → ℕ) (hk : Measurable k) :
    let p := shufflePrivacy (fun _ : X ↦ μ) n k hk (fun _ ↦ id) (fun _ ↦ measurable_id)
    p.1 0 ∧ p.2 0 0 := by
  constructor <;> intro x y _ S _ <;> simp [shufflePrivacy.shuffledLaw, shufflePrivacy.localLaw]

-- Reporting the input bit itself violates local privacy at zero.
example : ¬ (shufflePrivacy (fun b : Bool ↦ (Measure.dirac b).toProbabilityMeasure) 1
    (fun _ ↦ 0) measurable_const (fun _ ↦ id) (fun _ ↦ measurable_id)).1 0 := by
  intro h
  have h' := h (x := true) (y := false) trivial {true} (measurableSet_singleton _)
  simp [Measure.toProbabilityMeasure] at h'

-- For any profile of positive batch sizes the shuffler keeps every position, even repeats.
example (n : ℕ) (k : Fin n → ℕ) (z : Fin n → Bool) :
    (shufflePrivacy.permute n (fun _ ↦ id) (fun _ ↦ measurable_id) k).1 z
      {v | v.1 = ∑ i, (k i + 1)} = 1 := by
  classical
  have hs : MeasurableSet {v : Σ t, Fin t → Bool | v.1 = ∑ i, (k i + 1)} := by
    change MeasurableSet[⨅ t, MeasurableSpace.map (Sigma.mk t) inferInstance] _
    rw [MeasurableSpace.measurableSet_iInf]
    intro t
    change MeasurableSet {v : Fin t → Bool | t = ∑ i, (k i + 1)}
    exact (Set.toFinite _).measurableSet
  let _ : MeasurableSpace (Equiv.Perm (Σ i, Fin (k i + 1))) := ⊤
  unfold shufflePrivacy.permute
  dsimp only
  rw [Measure.map_apply (measurable_of_finite _) hs]
  simp [Set.preimage, Fintype.card_sigma]

end Cslib.Crypto.PrivacyTests
