/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.JarzynskiEqualityMeasurePreservingFlow

/-!
# Volume preservation for a phase-space box

Under the standing hypotheses, in one position and one momentum coordinate, the preimage of
`[0, 1] × [0, 2]` has volume two at the midpoint of switching and under every iterate of the
final flow map.

Sources: C. Jarzynski, "Nonequilibrium equality for free energy differences", Phys. Rev. Lett.
78 (1997) 2690–2693, Eqs. (2a), (3) and the isolated-system argument (arXiv:cond-mat/9610209).
-/

@[expose] public section

namespace DomainsTest.Biology.Biophysics.JarzynskiEqualityMeasurePreservingFlow

open MeasureTheory WantedExt.Biology.Biophysics.JarzynskiEqualityWanted

private def box : Set (PhaseSpace 1) :=
  Set.Icc (0 : Fin 1 → ℝ) 1 ×ˢ Set.Icc (0 : Fin 1 → ℝ) 2

private lemma box_volume : volume box = 2 := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Icc_pi]

private lemma box_measurable : MeasurableSet box :=
  measurableSet_Icc.prod measurableSet_Icc

example (H : ℝ → PhaseSpace 1 → ℝ) (β ts : ℝ)
    (φ : ℝ → PhaseSpace 1 → PhaseSpace 1) (h : Hypotheses H β ts φ) :
    volume (φ (ts / 2) ⁻¹' box) = 2 := by
  have ht : ts / 2 ∈ Set.Icc 0 ts :=
    ⟨(half_pos h.ts_pos).le, half_le_self h.ts_pos.le⟩
  rw [(measurePreserving_flow H β ts φ h (ts / 2) ht).measure_preimage
    box_measurable.nullMeasurableSet, box_volume]

example (H : ℝ → PhaseSpace 1 → ℝ) (β ts : ℝ)
    (φ : ℝ → PhaseSpace 1 → PhaseSpace 1) (h : Hypotheses H β ts φ) (k : ℕ) :
    volume ((φ ts)^[k] ⁻¹' box) = 2 := by
  rw [((measurePreserving_flow H β ts φ h ts ⟨h.ts_pos.le, le_rfl⟩).iterate k).measure_preimage
    box_measurable.nullMeasurableSet, box_volume]

end DomainsTest.Biology.Biophysics.JarzynskiEqualityMeasurePreservingFlow
