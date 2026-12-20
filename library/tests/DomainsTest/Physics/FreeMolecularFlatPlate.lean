/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.FreeMolecularFlatPlate

/-!
# Free-molecular flat-plate limit checks

The examples in `DomainsTest.Physics.FreeMolecularFlatPlate` use
`Domains.Physics.free_molecular_flat_plate_hypersonic_limit` at the interior angle `π / 6`,
the upper endpoint `π / 2`, and zero. They check both reflection models and both ratio branches.

Source: J. R. Stalder and V. J. Zurick, *Theoretical Aerodynamic Characteristics of Bodies in a
Free-Molecule-Flow Field*, NACA Technical Note 2423 (1951), Summary and Introduction (the
free-molecule model and the speed ratio), "Force Due to Molecular Reflection Analogous to
Hypersonic Flow" (half the specular coefficients), "Discussion and Results: Flat Plate" (the
limits as the speed ratio tends to infinity, and the lift-drag ratio `cot α`), and the Appendix,
flat-plate equations (A1)–(A4).
-/

namespace DomainsTest.Physics.FreeMolecularFlatPlate

open Filter Real Topology
open Domains.Physics.FluidMechanics.FreeMolecularFlatPlate

example :
    Tendsto (fun s => (freeMolecularFlatPlateCoefficients 2 (π / 6) s).1)
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun s => (freeMolecularFlatPlateCoefficients 2 (π / 6) s).2)
      atTop (𝓝 (sqrt 3 / 2)) ∧
    Tendsto (fun s => (freeMolecularFlatPlateCoefficients 1 (π / 6) s).1)
      atTop (𝓝 (1 / 4)) ∧
    Tendsto (fun s => (freeMolecularFlatPlateCoefficients 1 (π / 6) s).2)
      atTop (𝓝 (sqrt 3 / 4)) ∧
    (if 4 * sin (π / 6) ^ 3 = 0 then none
      else some ((4 * sin (π / 6) ^ 2 * cos (π / 6)) / (4 * sin (π / 6) ^ 3))) =
      some (sqrt 3) := by
  have h := Domains.Physics.free_molecular_flat_plate_hypersonic_limit (π / 6)
    (by positivity) (by linarith [pi_pos])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert h.1 using 1
    norm_num [sin_pi_div_six]
  · convert h.2.1 using 1
    norm_num [sin_pi_div_six, cos_pi_div_six]
  · convert h.2.2.2.2.1 using 1
    norm_num [sin_pi_div_six]
  · convert h.2.2.2.2.2 using 1
    norm_num [sin_pi_div_six, cos_pi_div_six]
    ring
  · simpa [cot_eq_cos_div_sin, sin_pi_div_six, cos_pi_div_six] using
      h.2.2.1 (by positivity)

example :
    Tendsto (fun s => (freeMolecularFlatPlateCoefficients 2 (π / 2) s).1) atTop (𝓝 4) ∧
    Tendsto (fun s => (freeMolecularFlatPlateCoefficients 2 (π / 2) s).2) atTop (𝓝 0) ∧
    Tendsto (fun s => (freeMolecularFlatPlateCoefficients 1 (π / 2) s).1) atTop (𝓝 2) ∧
    Tendsto (fun s => (freeMolecularFlatPlateCoefficients 1 (π / 2) s).2) atTop (𝓝 0) ∧
    (if 4 * sin (π / 2) ^ 3 = 0 then none
      else some ((4 * sin (π / 2) ^ 2 * cos (π / 2)) / (4 * sin (π / 2) ^ 3))) =
      some 0 := by
  have h := Domains.Physics.free_molecular_flat_plate_hypersonic_limit (π / 2)
    (by positivity) le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using h.1
  · simpa using h.2.1
  · convert h.2.2.2.2.1 using 1
    norm_num
  · simpa using h.2.2.2.2.2
  · convert h.2.2.1 (by positivity) using 1
    simp [cot_eq_cos_div_sin]

example :
    4 * sin (0 : ℝ) ^ 3 = 0 ∧ 4 * sin (0 : ℝ) ^ 2 * cos 0 = 0 ∧
    (if 4 * sin (0 : ℝ) ^ 3 = 0 then none
      else some ((4 * sin (0 : ℝ) ^ 2 * cos 0) / (4 * sin (0 : ℝ) ^ 3))) = none := by
  exact (Domains.Physics.free_molecular_flat_plate_hypersonic_limit 0
    le_rfl (by positivity)).2.2.2.1 rfl

end DomainsTest.Physics.FreeMolecularFlatPlate
