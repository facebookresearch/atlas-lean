/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.SampleCompression

/-! # Generalization bound for a sample compression scheme

The bounded-loss sample compression bound for one learner: a compression map selects the kept
indices of each sample, and a reconstruction map outputs a hypothesis from the kept examples.
-/

@[expose] public section

open MeasureTheory Set

namespace CSLibExt.MachineLearning.GeneralizationBounds

/-- **Generalization bound for a sample compression scheme** (Shalev-Shwartz and Ben-David,
Theorem 30.2 and Corollary 30.3). Let `S` consist of `m` independent draws from the probability
law `D`, let the loss `L` take values in `[0, 1]`, and let `compress` select `k` indices of
each sample and `reconstruct` output a hypothesis from the selected examples. Assume that
`(t, z) ↦ L (reconstruct t) z` is jointly measurable, `1 ≤ k`, `2 * k ≤ m` and `0 < δ < 1`, and
set `c = k * log (m / δ) / m`, where `log` is the natural logarithm.

There is a measurable set `G` of samples of probability at least `1 - δ` such that for every
`S` in `G`, the hypothesis `h = reconstruct (S ∘ compress S)` has expected loss `r` under `D`
with `r ≤ q + sqrt (q * (4 * c)) + 8 * c`, where `q` is its mean loss on the indices not selected
by `compress S`; in particular `r ≤ 8 * c` when `q = 0`. No measurability of `compress` is
assumed.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press (2014), Theorem 30.2 and Corollary 30.3. -/
theorem sampleCompressionScheme_generalization {Z H : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {m k : ℕ} (hk : 1 ≤ k) (hm : 2 * k ≤ m)
    (L : H → Z → ℝ) (h01 : ∀ h z, L h z ∈ Icc (0 : ℝ) 1)
    (compress : (Fin m → Z) → (Fin k → Fin m)) (reconstruct : (Fin k → Z) → H)
    (hLR : Measurable fun sz : (Fin k → Z) × Z => L (reconstruct sz.1) sz.2)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ G : Set (Fin m → Z), MeasurableSet G ∧
      (1 - δ ≤ (Measure.pi fun _ : Fin m => D).real G) ∧
      ∀ S ∈ G,
        let I := compress S
        let h := reconstruct (S ∘ I)
        let q := compressionValidationRisk L I S h
        let c := (k : ℝ) * Real.log ((m : ℝ) / δ) / (m : ℝ)
        risk L D h ≤ q + Real.sqrt (q * (4 * c)) + 8 * c ∧
          (q = 0 → risk L D h ≤ 8 * c) := by
  obtain ⟨G, hG, hP, hgood⟩ := sampleCompression_generalization D hk hm
    (fun t z => L (reconstruct t) z) hLR (fun t z => h01 (reconstruct t) z) id measurable_id
    hδ hδ1
  exact ⟨G, hG, hP, fun S hS => hgood S hS (compress S)⟩

end CSLibExt.MachineLearning.GeneralizationBounds
