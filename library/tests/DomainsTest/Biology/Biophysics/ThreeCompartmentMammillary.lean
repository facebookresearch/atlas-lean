/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.ThreeCompartmentMammillary

open WantedExt.Biology.ThreeCompartmentMammillaryWanted

namespace DomainsTest.Biology.Biophysics.ThreeCompartmentMammillary

#check @threeCompartmentMammillaryModel

-- The characterization read off the bundle: a model has positive volumes and its plasma
-- concentration is the central amount over the central volume at every nonnegative time.
example (V1 V2 V3 CL Q2 Q3 ke0 Ce0 E0 Emax K h : ℝ) (u A1 A2 A3 Cp Ce E : ℝ → ℝ)
    (hm : (threeCompartmentMammillaryModel V1 V2 V3 CL Q2 Q3 ke0 Ce0 E0 Emax K h u).1
      A1 A2 A3 Cp Ce E) :
    0 < V1 ∧ 0 < V2 ∧ 0 < V3 ∧ ∀ t : ℝ, 0 ≤ t → Cp t = A1 t / V1 := by
  have h' := ((threeCompartmentMammillaryModel V1 V2 V3 CL Q2 Q3 ke0 Ce0 E0 Emax K h u).2
    A1 A2 A3 Cp Ce E).1 hm
  exact ⟨h'.1, h'.2.1, h'.2.2.1, fun t ht => (h'.2.2.2.2.2.2.2.2 t ht).1⟩

end DomainsTest.Biology.Biophysics.ThreeCompartmentMammillary
