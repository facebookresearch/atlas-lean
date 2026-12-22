/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.MolecularDynamics.DiatomicSystems
import Mathlib.Tactic

/-!
# Checks for two atoms with clamped nuclei

Charges and positions of the two nuclei, the split of the electrons, the potentials of an atom,
of a diatomic system and of two non-interacting atoms on exact points, a product wavefunction in
the tensor product, and the dipole–dipole function of two aligned electrons.
-/

namespace DomainsTest.Chemistry.MolecularDynamics.DiatomicSystems

open MeasureTheory Domains.Chemistry.MolecularDynamics

private theorem distR3_unit : distR3 ![1, 0, 0] 0 = 1 := by
  simp [distR3, Fin.sum_univ_three]

example : diatomicNuclearCharges 2 3 0 = 2 := by simp [diatomicNuclearCharges]

example : diatomicNuclearCharges 2 3 1 = 3 := by simp [diatomicNuclearCharges]

example (y : Fin 3 → ℝ) : diatomicNuclearPositions y 0 = 0 ∧ diatomicNuclearPositions y 1 = y := by
  simp [diatomicNuclearPositions]

example (x : ElectronConfig (1 + 1)) : electronsA x 0 = x 0 := rfl

example (x : ElectronConfig (1 + 1)) : electronsB x 0 = x 1 := rfl

-- A hydrogen atom with its electron at distance 1 from the proton.
example : ionPotential 1 1 (fun _ => ![1, 0, 0]) = -1 := by
  simp [ionPotential, electronicPotential, electronNucleusAttraction, electronElectronRepulsion,
    distR3_unit]

-- A bare nucleus of charge 2 with one electron at distance 1: the ion potential is -2.
example : ionPotential 2 1 (fun _ => ![1, 0, 0]) = -2 := by
  simp [ionPotential, electronicPotential, electronNucleusAttraction, electronElectronRepulsion,
    distR3_unit]

-- A proton at the origin, a neutral second centre of charge 0 at (0, 2, 0), and one electron at
-- distance 1 from the proton: only the attraction to the proton counts.
example : diatomicPotential 1 0 ![0, 2, 0] (fun _ => ![1, 0, 0]) = -1 := by
  simp [diatomicPotential, diatomicNuclearCharges, diatomicNuclearPositions, electronicPotential,
    electronNucleusAttraction, electronElectronRepulsion, nucleusNucleusRepulsion,
    Fin.sum_univ_two, distR3_unit]

-- Two hydrogen atoms, each electron at distance 1 from its own proton.
example : uncoupledPotential 1 1 (fun _ => ![1, 0, 0]) = -2 := by
  simp [uncoupledPotential, electronsA, electronsB, ionPotential, electronicPotential,
    electronNucleusAttraction, electronElectronRepulsion, distR3_unit]
  norm_num

-- A product of members of the two subspaces lies in their tensor product.
example (WA : Submodule ℂ (Lp ℂ 2 (volume : Measure (ElectronConfig 1))))
    (WB : Submodule ℂ (Lp ℂ 2 (volume : Measure (ElectronConfig 1))))
    (φA : Lp ℂ 2 (volume : Measure (ElectronConfig 1))) (hA : φA ∈ WA)
    (φB : Lp ℂ 2 (volume : Measure (ElectronConfig 1))) (hB : φB ∈ WB)
    (ψ : Lp ℂ 2 (volume : Measure (ElectronConfig (1 + 1))))
    (hψ : ⇑ψ =ᵐ[volume] fun x => φA (electronsA x) * φB (electronsB x)) :
    ψ ∈ tensorSubspace 1 1 WA WB :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φA, hA, φB, hB, hψ⟩)

-- Two electrons both along the axis of the atoms: the dipole–dipole function is 1 - 3 = -2.
example : dipoleDipole 1 1 ![0, 0, 1] (fun _ => ![0, 0, 1]) = -2 := by
  simp [dipoleDipole, electronsA, electronsB, Fin.sum_univ_three]
  norm_num

end DomainsTest.Chemistry.MolecularDynamics.DiatomicSystems
