/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SpatialMutationModelTendstoWaitingTimeMixed

/-!
# Waiting time for `k` mutations in the nucleation regime

In the spatial mutation model of `Domains.Biology.CancerGenomics.SpatialMutationModel` with
asymptotically increasing rates, let `k ≥ 2`, `μ_1 ≫ α / N^{(d+1)/d}` and
`μ_k ≪ 1 / (α^d β_{k-1}^{d+1})`. Then `P(σ_k > β_k t)` converges to `nucleationLimit d k t` for
every `t > 0`.

## Main results

* `tendsto_waitingTime_nucleation`: the limit law of `σ_k` on the time scale `β_k`.

## References

* B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
  J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 3.
-/

open MeasureTheory Filter Topology
open Domains.Biology.CancerGenomics.SpatialMutationModel

namespace WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted

/-- **Waiting time for `k` mutations in the nucleation regime** (Theorem 3 of the source). Let
`d ≥ 1`, let `α N > 0` and `μ N i > 0` for all `N` and all `i ≥ 1`, let `η` be a spatial mutation
model under the probability measure `P` (`IsSpatialMutationModel`) whose rates increase
asymptotically (`AsympIncreasing`, equation (2)), let `k ≥ 2`, and let `μ_1 ≫ α / N^{(d+1)/d}`
and `μ_k ≪ 1 / (α^d β_{k-1}^{d+1})`. Then for every `t > 0`,
`P(σ_k > β_k t) → exp(-γ_d^{k-1} (d!)^{k-1} t^{(k-1)d+k} / ((k-1)d+k)!)` (`nucleationLimit`).

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 3. -/
public theorem tendsto_waitingTime_nucleation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {α : ℕ → ℝ}
    (hα : ∀ N, 0 < α N) {μ : ℕ → ℕ → ℝ} (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    {η : ℕ → ℕ → Ω → Measure (SpaceTime d)} (hM : IsSpatialMutationModel P d μ η)
    (hinc : AsympIncreasing μ) {k : ℕ} (hk : 2 ≤ k)
    (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α))
    (hnuc : MuchLess (fun N => μ N k) (nucleationThreshold d α μ (k - 1))) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun N => P.real {ω | beta d α μ k N * t < waitingTime α η N k ω}) atTop
      (𝓝 (nucleationLimit d k t)) :=
  tendsto_waitingTime_nucleation_at hd hα hμ hM hinc hfill ⟨hk, hnuc⟩ ht

end WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted
