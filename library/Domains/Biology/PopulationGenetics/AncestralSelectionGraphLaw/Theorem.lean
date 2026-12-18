/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.AncestralSelectionGraphLaw.NonExplosion

/-!
# Ancestral selection graph of a sample

The backward-in-time random graph of potential ancestral lines in the diffusion
limit of the two-type Moran model with selection and mutation.
-/

@[expose] public section

namespace WantedExt.Biology.AncestralSelectionGraphWanted

open Domains.Biology.PopulationGenetics.AncestralSelectionGraph
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

-- The statement is kept verbatim from its wanted form: the proof does not need `hn` or `hν_le`.
set_option linter.unusedVariables false in
/-- **Existence of the ancestral selection graph law of a sample.**
For a sample of `n ≥ 1` individuals, scaled selection coefficient `σ ≥ 0`, scaled mutation rate
`ϑ ≥ 0`, and mutation probabilities `ν` summing to one, there is a backward graphical law,
independent of types, for the random graph of their potential ancestral lines. It starts with
one line per sampled individual; while `k` lines are active, each line branches at rate `σ` into
its incoming and continuing branches, each unordered pair coalesces at rate `1`, and each line
receives mutation marks to types `0` and `1` at rates `ϑ * ν 0` and `ϑ * ν 1` without changing
the lines, all through independent competing clocks. Backward times are positive and strictly
increasing, with finitely many events in every bounded interval. Once frozen (a single line with
`σ = ϑ = 0`), idle filler events continue at rate `1` so streams stay total; they carry no graph
information. Time is in the units in which a pair of lines coalesces at rate `1`; backward time
is measured from the sampling moment. The joint law of each finite prefix of event kinds and
holding times is the product of the normalized jump probabilities with independent exponential
holding-time laws, which is the competing-clock construction above.

Source: E. Baake and A. Wakolbinger, "Lines of descent under selection", J. Stat. Phys. 172
(2018), 156–174, https://doi.org/10.1007/s10955-017-1921-9, Section 3; section numbering as
in arXiv:1710.08209v1, pp. 7–8. The graph is due to S. M. Krone and C. Neuhauser, "Ancestral
processes with selection", Theoret. Population Biol. 51 (1997), 210–237,
https://doi.org/10.1006/tpbi.1997.1299. See also R. Durrett, "Probability Models for DNA
Sequence Evolution", 2nd ed., Springer (2008), https://doi.org/10.1007/978-0-387-78168-6,
§6.1.4, pp. 199–200. -/
public theorem ancestralSelectionGraph (n : ℕ) (hn : 1 ≤ n) (σ ϑ : ℝ≥0)
    (ν : Fin 2 → ℝ≥0) (hν_le : ∀ a, ν a ≤ 1) (hν_sum : ν 0 + ν 1 = 1) :
    ∃ G : Measure ASGStream, IsProbabilityMeasure G ∧
      (∀ᵐ g ∂G, 0 < (g 0).1 ∧ StrictMono (fun k => (g k).1) ∧
        ∀ t : ℝ≥0, {k : ℕ | (g k).1 ≤ t}.Finite) ∧
      ∀ m : ℕ, ∀ κ : Fin m → ASGChannel, ∀ t : Fin m → ℝ≥0,
        G {g | (∀ i : Fin m, (g i.val).2 = κ i) ∧
            ∀ i : Fin m, asgHolding g i.val ≤ t i} =
          ENNReal.ofReal
            ((∏ j : Fin m, (asgJumpProb σ ϑ ν
              (asgPrefixStateBefore n m κ j.castSucc) (κ j) : ℝ)) *
              ∏ j : Fin m, (1 - Real.exp (-((asgStepRate σ ϑ
                (asgPrefixStateBefore n m κ j.castSucc) : ℝ) * (t j : ℝ))))) := by
  classical
  have hmeas := measurable_asgChainStream σ ϑ n
  refine ⟨(asgInputMeasure σ ϑ ν hν_sum).map (asgChainStream σ ϑ n),
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance, ?_, ?_⟩
  · -- a measurable subset of the asserted property holds almost surely
    let S : Set ASGStream := {g | 0 < (g 0).1 ∧ (∀ k, (g k).1 < (g (k + 1)).1) ∧
      ∀ N : ℕ, ∃ k, (N : ℝ≥0) < (g k).1}
    have hS : MeasurableSet S := by
      have hc : ∀ k, Measurable fun g : ASGStream => (g k).1 := fun k =>
        measurable_fst.comp (measurable_pi_apply k)
      have hS' : S = {g : ASGStream | 0 < (g 0).1} ∩
          ((⋂ k, {g : ASGStream | (g k).1 < (g (k + 1)).1}) ∩
            ⋂ N : ℕ, ⋃ k, {g : ASGStream | (N : ℝ≥0) < (g k).1}) := by
        ext g
        simp [S]
      rw [hS']
      refine (measurableSet_lt measurable_const (hc 0)).inter (MeasurableSet.inter ?_ ?_)
      · exact MeasurableSet.iInter fun k => measurableSet_lt (hc k) (hc (k + 1))
      · exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k =>
          measurableSet_lt measurable_const (hc k)
    have hae : ∀ᵐ g ∂(asgInputMeasure σ ϑ ν hν_sum).map (asgChainStream σ ϑ n), g ∈ S := by
      refine (ae_map_iff hmeas.aemeasurable hS).2 ?_
      filter_upwards [ae_asgChainHolding_pos σ ϑ ν hν_sum n,
        ae_tendsto_asgChainTime σ ϑ ν hν_sum n] with ω hpos htend
      refine ⟨?_, fun k => ?_, fun N => ?_⟩
      · change 0 < asgChainTime σ ϑ n ω 0
        simpa [asgChainTime] using hpos 0
      · change asgChainTime σ ϑ n ω k < asgChainTime σ ϑ n ω (k + 1)
        rw [asgChainTime, asgChainTime, Finset.sum_range_succ _ (k + 1)]
        exact lt_add_of_pos_right _ (hpos (k + 1))
      · obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop (N : ℝ≥0)).exists
        exact ⟨k, hk⟩
    filter_upwards [hae] with g ⟨h0, hstep, hunb⟩
    have hmono : StrictMono fun k => (g k).1 := strictMono_nat_of_lt_succ hstep
    refine ⟨h0, hmono, fun t => ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt t
    obtain ⟨k, hk⟩ := hunb N
    refine (Set.finite_lt_nat k).subset fun i hi => ?_
    by_contra hik
    have hle : (g k).1 ≤ (g i).1 := hmono.monotone (not_lt.1 hik)
    exact absurd (lt_of_lt_of_le (hN.trans hk) hle) (not_lt.2 hi)
  · intro m κ t
    rw [Measure.map_apply hmeas (measurableSet_prefix m κ t)]
    exact asgInputMeasure_prefix σ ϑ ν hν_sum n m κ t

end WantedExt.Biology.AncestralSelectionGraphWanted
