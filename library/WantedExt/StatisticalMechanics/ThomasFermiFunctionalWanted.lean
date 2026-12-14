/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.ElectronicStructure.ThomasFermi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

set_option autoImplicit false

namespace WantedExt.StatisticalMechanics.ThomasFermiFunctionalWanted

open MeasureTheory Domains.Chemistry.ElectronicStructure

/-- The admissible densities `𝓘 = {ρ ∈ L¹(ℝ³) ∩ L^{5/3}(ℝ³) : ρ ≥ 0}`.

Source: E. H. Lieb and B. Simon, "The Thomas–Fermi theory of atoms, molecules and solids",
Advances in Mathematics 23 (1977), 22–116, Section II.1, p. 36. -/
def admissibleDensities : Set (PhysicalSpace → ℝ) :=
  {ρ | IsTFDensity ρ}

/-- The direct Coulomb self-energy `D(ρ, ρ) = ½ ∬ ρ(x) ρ(y) / |x - y| dx dy`, an integral over
`ℝ³ × ℝ³` with the product of Lebesgue measures, when the integrand is integrable.
Otherwise this real-valued definition returns zero.

Source: E. H. Lieb and B. Simon, "The Thomas–Fermi theory of atoms, molecules and solids",
Advances in Mathematics 23 (1977), 22–116, Section I, Eq. (7a), p. 28. -/
noncomputable def coulombSelfEnergy (ρ : PhysicalSpace → ℝ) : ℝ :=
  (1 / 2) * ∫ p : PhysicalSpace × PhysicalSpace, ρ p.1 * ρ p.2 / dist p.1 p.2

/-- The data of Thomas–Fermi theory for `K ≥ 1` static nuclei: a kinetic constant `γ > 0`, and
nuclei at pairwise distinct points `R₁, …, R_K` of `ℝ³` with charges `Z₁, …, Z_K > 0`.

Source: E. H. Lieb and B. Simon, "The Thomas–Fermi theory of atoms, molecules and solids",
Advances in Mathematics 23 (1977), 22–116, Section I, Eqs. (1a), (3e) and (6)–(7a),
pp. 24–28. -/
structure ThomasFermiData (K : ℕ) where
  γ : ℝ
  position : Fin K → PhysicalSpace
  charge : Fin K → ℝ
  one_le : 1 ≤ K
  γ_pos : 0 < γ
  position_injective : Function.Injective position
  charge_pos : ∀ j, 0 < charge j

namespace ThomasFermiData

variable {K : ℕ}

/-- **Thomas–Fermi energy functional.** For a density `ρ`, meant for `ρ ∈ 𝓘`, the energy
`γ ∫ ρ^{5/3} - ∑ⱼ Zⱼ ∫ ρ(x) / |x - Rⱼ| dx + D(ρ, ρ) + ∑_{j < k} Zⱼ Z_k / |Rⱼ - R_k|`: a local
kinetic term, the attraction of the nuclei, the direct Coulomb self-energy, and the repulsion
between nuclei. Lieb and Simon's functional `ℰ(ρ; V)` of Eq. (7a), with the internuclear
repulsion added as in their Section V, has the kinetic constant `γ = (3/5) c`, which is `3/5` in
their units `c = 1`; here `γ` is a parameter. Each nonintegrable Bochner integral defaults
to zero separately, not the whole functional.

Source: E. H. Lieb and B. Simon, "The Thomas–Fermi theory of atoms, molecules and solids",
Advances in Mathematics 23 (1977), 22–116, Section I, Eqs. (1a), (6) and (7a), pp. 24–28, and
Section V, p. 83. -/
noncomputable def functional (S : ThomasFermiData K) (ρ : PhysicalSpace → ℝ) : ℝ :=
  S.γ * (∫ x, ρ x ^ (5 / 3 : ℝ)) - (∑ j, S.charge j * (∫ x, ρ x / dist x (S.position j))) +
    coulombSelfEnergy ρ +
    (∑ p ∈ (Finset.univ : Finset (Fin K × Fin K)).filter (fun p => p.1 < p.2),
      S.charge p.1 * S.charge p.2 / dist (S.position p.1) (S.position p.2))

/-- The Thomas–Fermi ground-state energy: the infimum of the functional over the admissible
densities, with no constraint on `∫ ρ`. It is Real's `⨅`, which is the infimum when the values
of the functional on `𝓘` are bounded below.

Source: E. H. Lieb and B. Simon, "The Thomas–Fermi theory of atoms, molecules and solids",
Advances in Mathematics 23 (1977), 22–116, Section II.1, p. 36, Theorem II.3 (the infimum over
`𝓘`), p. 37, and Section V, p. 83. -/
noncomputable def groundStateEnergy (S : ThomasFermiData K) : ℝ :=
  ⨅ ρ : admissibleDensities, S.functional ρ

end ThomasFermiData

/-- For an admissible density `ρ`, the integrand of the direct Coulomb self-energy is integrable
on `ℝ³ × ℝ³`, the self-energy `D(ρ, ρ)` is nonnegative, and the nuclear attraction
`∫ ρ(x) / |x - R| dx` of every point `R` is finite.

Source: E. H. Lieb and B. Simon, "The Thomas–Fermi theory of atoms, molecules and solids",
Advances in Mathematics 23 (1977), 22–116, Section II.1, Theorem II.2(a) and its proof,
Eqs. (14a)–(14c), pp. 36–37, and the proof of Theorem II.2(c), (d) (`∫ (ρ * |x|⁻¹) ρ ≥ 0` for
`ρ ∈ 𝓘`), p. 37. -/
theorem_wanted thomasFermi_terms_finite (ρ : PhysicalSpace → ℝ) (hρ : ρ ∈ admissibleDensities) :
    Integrable (fun p : PhysicalSpace × PhysicalSpace => ρ p.1 * ρ p.2 / dist p.1 p.2) ∧
      0 ≤ coulombSelfEnergy ρ ∧ ∀ R : PhysicalSpace, Integrable (fun x => ρ x / dist x R)

end WantedExt.StatisticalMechanics.ThomasFermiFunctionalWanted

end
