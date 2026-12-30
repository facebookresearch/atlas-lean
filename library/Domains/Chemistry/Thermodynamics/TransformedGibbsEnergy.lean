/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Chemistry.SolutionComposition
public import PhyslibExt.Chemistry.Thermodynamics.FundamentalRelation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Ring

/-!
# Transformed Gibbs energy at specified pH and pMg

A state determines the temperature and pressure through the entropy fundamental relation.
The standard formation energies are inputs at this temperature and ionic strength. The medium
specifies potentials using concentrations, not activities. Agreement of a species potential
with its reservoir value is a separate hypothesis, needed for cancellation but not for Euler's
identity. The pH-only transform does not require a magnesium species.

## References

Credits from the ATLAS page *Transformed Gibbs energy at specified pH and pMg*:

* [R. A. Alberty et al., *Recommendations for nomenclature and tables in biochemical
  thermodynamics* (1994, web version, §5, (46)–(48) and §5.3)][alberty1994nomenclature]
  (not read; unverified).
* [R. A. Alberty et al., *Recommendations for terminology and databases for biochemical
  thermodynamics* (2011, author manuscript, §3, (3-1)–(3-4), §5,
  (5-1) and (5-3))][alberty2011terminology] (not read; unverified).
-/

@[expose] public section

open Chemistry.Thermodynamics Chemistry.SolutionComposition

namespace Domains.Chemistry.Thermodynamics

/-- An aqueous equilibrium state with `k` species, including free hydrogen ions. The state
has positive energy, volume in litres and particle numbers, hence positive temperature.
The gas and Avogadro constants are positive. The hydrogen standard formation energy at the
state's temperature and ionic strength is set to zero by convention only at zero strength. -/
structure BufferedState (k : ℕ) where
  /-- Entropy fundamental relation in the particle convention. -/
  relation : FundamentalRelation k
  /-- Internal energy, volume and particle numbers. -/
  state : ThermoState k
  /-- The state lies in the domain of the fundamental relation. -/
  domain : state ∈ thermoDomain k
  /-- Particles per mole. -/
  avogadro : ℝ
  avogadro_pos : 0 < avogadro
  /-- Molar gas constant. -/
  gasConstant : ℝ
  gasConstant_pos : 0 < gasConstant
  /-- Fixed ionic strength of the medium. -/
  ionicStrength : ℝ
  /-- Index of the free hydrogen ion. -/
  hydrogen : Fin k
  /-- Hydrogen atoms per species particle. -/
  hydrogenCount : Fin k → ℕ
  hydrogen_self : hydrogenCount hydrogen = 1
  /-- Standard molar Gibbs energy of formation of the free hydrogen ion. -/
  hydrogenStandard : ℝ
  standard_zero : ionicStrength = 0 → hydrogenStandard = 0

namespace BufferedState

variable {k : ℕ} (s : BufferedState k)

/-- A second reservoir for a free magnesium ion in the same solution. The hydrogen and
magnesium atom counts on the two free ions form the identity matrix. -/
structure Magnesium (s : BufferedState k) where
  /-- Index of the free magnesium ion. -/
  ion : Fin k
  /-- Magnesium atoms per species particle. -/
  count : Fin k → ℕ
  count_self : count ion = 1
  count_hydrogen : count s.hydrogen = 0
  hydrogen_ion : s.hydrogenCount ion = 0
  /-- Standard molar formation energy of the ion at the given temperature and ionic strength. -/
  standard : ℝ

noncomputable section

/-- Moles of species `j`, obtained from its particle number by dividing by Avogadro's constant. -/
def moles (j : Fin k) : ℝ := s.state.2.2 j / s.avogadro

/-- Molar chemical potential of species `j`, from the entropy derivative per particle. -/
def molarPotential (j : Fin k) : ℝ := s.avogadro * chemPot s.relation.S s.state j

/-- Total moles of a component, counting its atoms in all species, free and bound. -/
def componentAmount (count : Fin k → ℕ) : ℝ := ∑ j, (count j : ℝ) * s.moles j

/-- Concentration scale pH or pMg: negative base-ten logarithm of the molarity of the
free ion `i` relative to one mole per litre. The argument is positive on the state domain. -/
def ionScale (i : Fin k) : ℝ := -Real.logb 10 (molarity (s.moles i) s.state.2.1)

/-- Potential fixed by the medium for free ion `i` with standard formation energy `g`:
subtract the product of the gas constant, temperature, natural log of ten and ion scale. -/
def reservoirPotential (i : Fin k) (g : ℝ) : ℝ :=
  g - s.gasConstant * temp s.relation.S s.state * Real.log 10 * s.ionScale i

/-- Gibbs energy at specified pH only: subtract the hydrogen reservoir contribution from
internal energy minus temperature times entropy plus pressure times volume. -/
def transformedGibbsPH : ℝ :=
  s.state.1 - temp s.relation.S s.state * s.relation.S s.state +
    press s.relation.S s.state * s.state.2.1 -
    s.componentAmount s.hydrogenCount * s.reservoirPotential s.hydrogen s.hydrogenStandard

/-- Molar species potential at specified pH only, subtracting one hydrogen reservoir
potential per hydrogen atom. -/
def transformedPotentialPH (j : Fin k) : ℝ :=
  s.molarPotential j - s.hydrogenCount j * s.reservoirPotential s.hydrogen s.hydrogenStandard

variable (mg : s.Magnesium)

/-- Transformed Gibbs energy at specified pH and pMg. From the Gibbs energy subtract the
total moles of hydrogen times the free hydrogen ion reservoir potential and the total moles
of magnesium times the free magnesium ion reservoir potential, both with minus signs.

Source: [R. A. Alberty et al., *Recommendations for nomenclature and tables in biochemical
thermodynamics* (1994, web version, §5, (46))][alberty1994nomenclature] (not read; unverified). -/
def transformedGibbsEnergy : ℝ :=
  s.transformedGibbsPH - s.componentAmount mg.count * s.reservoirPotential mg.ion mg.standard

/-- Transformed molar chemical potential of species `j` at specified pH and pMg. Subtract
each of the two free ion reservoir potentials once per corresponding atom in the species.

Source: [R. A. Alberty et al., *Recommendations for nomenclature and tables in biochemical
thermodynamics* (1994, web version, §5, (48))][alberty1994nomenclature] (not read; unverified). -/
def transformedChemPot (j : Fin k) : ℝ :=
  s.transformedPotentialPH j - mg.count j * s.reservoirPotential mg.ion mg.standard

/-- At the specified hydrogen potential the free proton contributes zero in the pH-only
transform, even in a solution without magnesium. -/
theorem transformedPotentialPH_hydrogen
    (h : s.molarPotential s.hydrogen = s.reservoirPotential s.hydrogen s.hydrogenStandard) :
    s.transformedPotentialPH s.hydrogen = 0 := by
  simp [transformedPotentialPH, h, s.hydrogen_self]

/-- When the two free ions have the prescribed potentials, both transformed molar
potentials vanish. This follows here from the atom counts on the two ions. -/
theorem transformedChemPot_ions
    (h : s.molarPotential s.hydrogen = s.reservoirPotential s.hydrogen s.hydrogenStandard)
    (m : s.molarPotential mg.ion = s.reservoirPotential mg.ion mg.standard) :
    s.transformedChemPot mg s.hydrogen = 0 ∧ s.transformedChemPot mg mg.ion = 0 := by
  constructor
  · simp [transformedChemPot, s.transformedPotentialPH_hydrogen h, mg.count_hydrogen]
  · simp [transformedChemPot, transformedPotentialPH, mg.hydrogen_ion, mg.count_self, m]

/-- Euler's identity in the pH-only convention: the transformed Gibbs energy is the sum
of the transformed molar potentials times the amounts in moles. -/
theorem transformedGibbsPH_eq_sum :
    s.transformedGibbsPH = ∑ j, s.transformedPotentialPH j * s.moles j := by
  have he : s.state.1 - temp s.relation.S s.state * s.relation.S s.state +
      press s.relation.S s.state * s.state.2.1 = ∑ j, s.molarPotential j * s.moles j := by
    calc
      _ = ∑ j, chemPot s.relation.S s.state j * s.state.2.2 j := by
        rw [euler_relation s.relation s.state s.domain]
        ring
      _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [molarPotential, moles, mul_comm s.avogadro, mul_assoc,
          mul_div_cancel₀ _ s.avogadro_pos.ne']
  rw [transformedGibbsPH, he, componentAmount, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transformedPotentialPH]
  ring

/-- At specified pH and pMg the transformed Gibbs energy is the sum of the transformed
molar potentials weighted by moles. Derived here without assuming either free ion matches
its reservoir. -/
theorem transformedGibbsEnergy_eq_sum :
    s.transformedGibbsEnergy mg = ∑ j, s.transformedChemPot mg j * s.moles j := by
  rw [transformedGibbsEnergy, transformedGibbsPH_eq_sum, componentAmount, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transformedChemPot]
  ring

end

end BufferedState

end Domains.Chemistry.Thermodynamics
