/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.DirectedConfiguration.Scale
public import MathlibExt.Probability.DirectedConfiguration.Meeting.CoalescingWalks
import MathlibExt.Probability.DirectedConfiguration.Meeting.RandomMatching

/-!
# Quenched meeting, coalescence and consensus times on the directed configuration model

Source: L. Avena, F. Capannoli, R. S. Hazra and M. Quattropani, *Meeting, coalescence and
consensus time on random directed graphs*, Annals of Applied Probability 34 (2024), 4940–4997,
doi:10.1214/24-AAP2087; arXiv:2308.01832v2, Theorem 3.1 and Corollary 3.2 (not read; unverified).
The consensus cutoff follows (2.16)–(2.17) of Theorem 2.2 (not read; unverified): the smallest
included level is `K + 1`, and the exponential at level one is never used.
-/

@[expose] public section

open MeasureTheory

namespace DirectedConfiguration

/-- For balanced prescribed degrees on `n` vertices, suppose every out-degree is at least two
and a common constant bounds all in- and out-degrees for every `n`. Sample a uniform stub
matching. Conditional on that graph, divide each time by `ϑₙ n / 2`. For two independent
stationary walks, the meeting law approaches `Exp(1)`; for walks coalescing from all vertices,
the coalescence law approaches the sum of independent exponential times of rates `choose(k,2)`
over `k ≥ 2`. For i.i.d. Bernoulli bits of fixed bias `0 < u < 1`, the consensus law approaches
the sum over `k > K`, where the initial-run cutoff `K` is independent of those times.
In each case the Wasserstein-1 distance tends to zero in probability over matchings, as does
the deviation of the scaled conditional mean meeting time from one. No limit of `ϑₙ` is assumed. -/
theorem meeting_coalescence_consensus (d : (k : ℕ) → Degrees (k + 1))
    (hdeg : ∃ C : ℕ, 2 ≤ C ∧ ∀ k x,
      2 ≤ (d k).outDeg x ∧ (d k).outDeg x ≤ C ∧ (d k).inDeg x ≤ C) :
    let a (k : ℕ) : Set.Ioi (0 : ℝ) := ⟨(d k).timeScale, (d k).timeScale_pos (by
      obtain ⟨_, _, hd⟩ := hdeg
      exact fun x => (hd k x).1)⟩
    QuenchedLimit d (fun k w => (d k).MeetingLaw w (a k)) (exponentialLaw 1 one_pos) ∧
    (∀ ε : ℝ, 0 < ε → Typical d fun k w => ∃ μ : ProbabilityMeasure ℝ,
      (d k).MeetingLaw w (a k) μ ∧ Integrable id (μ : Measure ℝ) ∧
        |(∫ t, t ∂(μ : Measure ℝ)) - 1| < ε) ∧
    QuenchedLimit d (fun k w => (d k).CoalescenceLaw w (a k)) coalescenceLimit ∧
    ∀ u : Set.Ioo (0 : ℝ) 1,
      QuenchedLimit d (fun k w => (d k).ConsensusLaw w ⟨u.1, u.2.1.le, u.2.2.le⟩ (a k))
        (consensusLimit u) := by
  obtain ⟨T, ε, M, m₀, M₀, h⟩ := exists_isMeanField d hdeg
  intro a
  exact IsMeanField.quenchedLimits a h

end DirectedConfiguration
