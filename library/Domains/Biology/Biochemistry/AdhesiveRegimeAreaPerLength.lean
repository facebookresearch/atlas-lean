/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Defs

/-!
# Adhesive-regime area per unit interfacial length

The two measurements come from the same tissue–sealant cross section. Their ratio has units
of length and measures the size of the adhesive regime, not its fluorescence intensity.

## References

* [N. Artzi, T. Shazly, A. B. Baker, A. Bon and E. R. Edelman, *Aldehyde-Amine Chemistry Enables
  Modulated Biosealants with Tissue-Specific Adhesion* (Figure 3B–C and Experimental,
  “Adhesive interface morphology”)][artzi2009aldehyde].
-/

namespace Domains.Biology.Biochemistry.TissueAdhesion

open scoped NNReal

/-- In a cross-sectional fluorescence image, the adhesive-regime size is the nonnegative area
between tissue and bulk sealant divided by the positive interface length over which that area
was measured.

Source: [N. Artzi, T. Shazly, A. B. Baker, A. Bon and E. R. Edelman, *Aldehyde-Amine Chemistry
Enables Modulated Biosealants with Tissue-Specific Adhesion* (Figure 3B–C and Experimental,
“Adhesive interface morphology”)][artzi2009aldehyde]. -/
@[expose] public noncomputable def adhesiveRegimeAreaPerLength (regimeArea : ℝ≥0)
    (interfaceLength : {l : ℝ // 0 < l}) : ℝ :=
  (regimeArea : ℝ) / interfaceLength.val

end Domains.Biology.Biochemistry.TissueAdhesion
