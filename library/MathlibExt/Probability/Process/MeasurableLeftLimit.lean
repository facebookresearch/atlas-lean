/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Order.LeftRightLim

/-!
# Observing a left limit

A path's left limit at a fixed time is observable using only observations up to that time.
-/

@[expose] public section

open Filter TopologicalSpace
open scoped Topology

/-- For a process on a measurable space, indexed by a first-countable linearly ordered space
with its order topology and taking values in a pseudometrizable Borel space, assume that all
coordinates up to `t` are measurable and each path has a left limit at `t`. Then evaluating
the left limit at `t` is measurable. At a time isolated on the left, including the initial
time, `Function.leftLim` takes the value at `t`.

Sources: Clive G. Bowsher, arXiv:1010.3916, proof of Proposition 3.1 (general form derived here). -/
theorem measurable_leftLim_of_measurable_until {T Ω E : Type*} [LinearOrder T]
    [TopologicalSpace T] [OrderTopology T] [FirstCountableTopology T] [MeasurableSpace Ω]
    [TopologicalSpace E] [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : T → Ω → E} {t : T} (hm : ∀ s ≤ t, Measurable (X s))
    (hl : ∀ ω, ∃ z, Tendsto (fun s ↦ X s ω) (𝓝[<] t) (𝓝 z)) :
    Measurable fun ω ↦ Function.leftLim (fun s ↦ X s ω) t := by
  rcases eq_or_neBot (𝓝[<] t) with ht | ht
  · simpa only [leftLim_eq_of_eq_bot _ ht] using hm t le_rfl
  · let Y (s : T) := if s ≤ t then X s else X t
    apply measurable_of_tendsto_metrizable' (f := Y) (𝓝[<] t)
    · intro s
      by_cases hs : s ≤ t
      · simpa only [Y, ite_eq_left hs] using hm s hs
      · simpa only [Y, ite_eq_right hs] using hm t le_rfl
    · apply tendsto_pi_nhds.mpr
      intro ω
      apply (tendsto_leftLim_of_tendsto (hl ω)).congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Y, ite_eq_left (le_of_lt (show s < t from hs))]
