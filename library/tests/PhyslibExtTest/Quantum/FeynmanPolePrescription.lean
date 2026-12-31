/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Quantum.FeynmanPolePrescription

open Complex MeasureTheory WantedExt.Physics
open scoped Real

namespace PhyslibExtTest.Quantum.FeynmanPolePrescription

-- At zero time the Fourier phase disappears. This checks the sign and the factor of two.
example {E δ : ℝ} (hE : 0 < E) (hδ : 0 < δ) (hlt : δ < E) :
    (1 / (2 * (π : ℂ))) *
      (∫ p : ℝ, ((p : ℂ) ^ 2 - ((E : ℂ) - I * δ) ^ 2)⁻¹) =
      -I / (2 * ((E : ℂ) - I * δ)) := by
  simpa using ((feynman_polePrescription hE).1 δ hδ hlt 0).2

-- Both time directions give the same integral before removing the damping.
example {E δ : ℝ} (hE : 0 < E) (hδ : 0 < δ) (hlt : δ < E) (t : ℝ) :
    let z := (E : ℂ) - I * δ
    let K := fun s : ℝ => (1 / (2 * (π : ℂ))) *
      ∫ p : ℝ, exp (-I * p * (s : ℂ)) / ((p : ℂ) ^ 2 - z ^ 2)
    K (-t) = K t := by
  have h := (feynman_polePrescription hE).1 δ hδ hlt
  exact (h (-t)).2.trans (by simpa only [abs_neg] using (h t).2.symm)

end PhyslibExtTest.Quantum.FeynmanPolePrescription
