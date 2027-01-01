/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.AmbidextrousSofa.Area

/-!
# Romik lower bound for the ambidextrous sofa

A symmetric shape bounded by three arcs per quadrant witnesses the lower bound.
-/

open MovingSofa

namespace AmbidextrousSofaWanted

/-- **Romik lower bound for the ambidextrous sofa.** The supremum of the areas of
ambidextrous sofas, taken in $[0, \infty]$, is at least
$164495521/100000000 = 1.64495521$.

Source: catalogue lower row, Romik (2016), exact decimal endpoint
`164495521 / 100000000`. -/
public theorem romik_lower :
    ENNReal.ofReal ((164495521 : ℝ) / 100000000) ≤
      MovingSofa.ambidextrousOptimalArea := by
  obtain ⟨p, hp⟩ := Romik.exists_parameters
  obtain ⟨h, hh⟩ := p.exists_profile
  exact le_iSup_of_le (p.shape h) (le_iSup_of_le (p.ambidextrous hh)
    ((ENNReal.ofReal_le_ofReal hp.le).trans (p.area_lower hh)))

end AmbidextrousSofaWanted
