/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.AsymptoticSpectrumGraphsConnectedOWR16633Problem008
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for connectedness of the graph spectrum

Spectral values at the five-cycle satisfy the intermediate value property.
-/

namespace MathlibExtTest.GraphTheory.AsymptoticSpectrumGraphsConnectedOWR16633Problem008

open MathlibExt.GraphTheory.AsymptoticSpectrumGraphsConnectedOWR16633Problem008Wanted

private def fiveCycle : FinGraph :=
  ⟨5, SimpleGraph.fromRel (fun x y : Fin 5 => (x.val + 1) % 5 = y.val)⟩

example {f g : FinGraph → ℝ} (hf : f ∈ asymptoticSpectrum) (hg : g ∈ asymptoticSpectrum)
    {a : ℝ} (hfa : f fiveCycle ≤ a) (hag : a ≤ g fiveCycle) :
    ∃ h ∈ asymptoticSpectrum, h fiveCycle = a := by
  have hc : IsConnected ((fun h => h fiveCycle) '' asymptoticSpectrum) :=
    asymptoticSpectrumConnected_holds.image _ (continuous_apply fiveCycle).continuousOn
  exact hc.isPreconnected.ordConnected.out ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ ⟨hfa, hag⟩

end MathlibExtTest.GraphTheory.AsymptoticSpectrumGraphsConnectedOWR16633Problem008
