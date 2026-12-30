/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import PhyslibExt.Engineering.Process.Drying

/-!
# Dry mass retention and water content of a hydrogel

* `stability`: the stability $D_t / D_0$ of a hydrogel, its dry mass after incubation for a time
  $t$ as a fraction of the dry mass at fabrication.
* `waterContent`: the water content $(W_t - D_t) / W_t$ of a hydrogel collected after incubation
  for a time $t$, with wet mass $W_t$ and dry mass $D_t$: the wet-basis moisture fraction
  `Engineering.Process.Drying.wetBasis` with water mass $W_t - D_t$ and dry-solid mass $D_t$.
-/

namespace Domains.Biology.Biochemistry.HydrogelMassRatios

/-- **Stability of a hydrogel.** Let $D_0 > 0$ be the dry mass of a reference gel at fabrication
and, for a matching gel collected after incubation for a time $t$, let $D_t$ be its dry mass after
freeze-drying, in the same units as $D_0$. The stability of the gel at time $t$ is the dry mass
fraction $D_t / D_0$.

Source: as defined on the repository page `graph/roadmap/Biology/biochemistry/`
`biomaterials-and-transport/degradable-and-responsive-release/`
`dry-mass-retention-and-water-fraction.md`, which credits [G. Muñoz Taboada, D. Dahis, P. Dosta,
E. Edelman and N. Artzi, *Sprayable Hydrogel Sealant for Gastrointestinal Wound Shielding* (§4,
experimental methods, p. 13, water content and stability assays: equation (2) for the water
fraction and the paragraph immediately after (2) for the retained dry mass
fraction)][munozTaboada2024sprayable] (not read; unverified). -/
@[expose] public noncomputable def stability (D₀ : {x : ℝ // 0 < x}) (Dₜ : ℝ) : ℝ :=
  Dₜ / D₀.val

/-- **Water content of a hydrogel.** For a gel collected after incubation for a time $t$, let
$W_t > 0$ be its wet mass and $D_t$ its dry mass after freeze-drying, in the same units. The water
content of the gel is $(W_t - D_t) / W_t$.

It is the wet-basis moisture fraction `Engineering.Process.Drying.wetBasis`, water mass over total
mass, for the water mass $W_t - D_t$ and the dry-solid mass $D_t$, whose total is $W_t$; the two
agree for every $D_t$, as $(W_t - D_t) + D_t = W_t$.

Source: as defined on the repository page `graph/roadmap/Biology/biochemistry/`
`biomaterials-and-transport/degradable-and-responsive-release/`
`dry-mass-retention-and-water-fraction.md`, which credits [G. Muñoz Taboada, D. Dahis, P. Dosta,
E. Edelman and N. Artzi, *Sprayable Hydrogel Sealant for Gastrointestinal Wound Shielding* (§4,
experimental methods, p. 13, water content and stability assays: equation (2) for the water
fraction and the paragraph immediately after (2) for the retained dry mass
fraction)][munozTaboada2024sprayable] (not read; unverified). -/
@[expose] public noncomputable def waterContent (Wₜ : {x : ℝ // 0 < x}) (Dₜ : ℝ) : ℝ :=
  Engineering.Process.Drying.wetBasis (Wₜ.val - Dₜ) Dₜ

end Domains.Biology.Biochemistry.HydrogelMassRatios
