/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.InfinitePiSplit

open MeasureTheory

-- Events on disjoint even and odd coordinates have the product of their marginal probabilities.
example (μ : ℕ → Measure Bool) [∀ n, IsProbabilityMeasure (μ n)]
    (S : Set ({n : ℕ // n % 2 = 0} → Bool)) (T : Set ({n : ℕ // ¬ n % 2 = 0} → Bool))
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    Measure.infinitePi μ
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ => Bool) (fun n : ℕ => n % 2 = 0)) ⁻¹'
        (S ×ˢ T)) =
      Measure.infinitePi (fun i : {n : ℕ // n % 2 = 0} => μ i) S *
        Measure.infinitePi (fun i : {n : ℕ // ¬ n % 2 = 0} => μ i) T := by
  rw [← Measure.map_apply (MeasurableEquiv.piEquivPiSubtypeProd _ _).measurable (hS.prod hT),
    Measure.infinitePi_map_piEquivPiSubtypeProd, Measure.prod_prod]
