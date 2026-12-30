/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.MembraneCable
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic


/-! # Passive Donnan equilibrium of the two-compartment pump–leak model

This module proves `passive_donnan_equilibrium`: under positive bath data
(`R`, `T`, `F`, bath ion concentrations and `Y` positive, bath electroneutral),
the bath osmolarity relation, `X_j > 0` and Assumption 1 (`Passive`), the
two-compartment pump–leak model has an equilibrium with `X_j / w_j = ξ_j` for
the explicit `ξ_j` of `xi` (the smaller positive root when `z_j² < 1`), with
the stated ion concentrations, volumes and membrane potentials. It also
provides the model parameters (`Parameters`), states (`State`) and rate
functions (`ionFlux`, `amountRate`, `volumeRate`) the statement uses.

Source: K. Tarrant, A. R. Kay, Z. Aminzare, "Stability and Robustness of a
Generalized Pump-Leak Model for Epithelial Vesicles", Bulletin of Mathematical
Biology (2026), Assumption 1, Lemma 1, Proposition 1 and Equations (9)–(17),
https://doi.org/10.1007/s11538-026-01683-7.
-/

@[expose] public section

namespace WantedExt.Biology.PassiveDonnanEquilibriumWanted

open scoped BigOperators

/-- Parameters of the two-compartment pump–leak model. Compartments `j = 0, 1` are A, B;
ions `i = 0, 1, 2` are sodium, potassium, chloride; pathways `k = 0, 1, 2` are eA, AB, eB.
`R`, `T`, `F` are the gas constant, the temperature and the Faraday constant; `bath i` is
the bath concentration `[i]_e`; `Y` and `zY` are the bath's impermeant-solute concentration
`[Y]_e` and valence; `O` is the bath osmolarity `O_e`; `X j` and `z j` are the fixed amount
and the valence of compartment `j`'s impermeant solute; `g i k` is the conductance of ion `i`
on pathway `k`; `ν k` is the water permeability of pathway `k`; `pumpRate j` is the
sodium–potassium pump rate `p_j` in compartment `j`. The bath potential is the reference zero. -/
structure Parameters where
  R : ℝ
  T : ℝ
  F : ℝ
  bath : Fin 3 → ℝ
  Y : ℝ
  zY : ℝ
  O : ℝ
  X : Fin 2 → ℝ
  z : Fin 2 → ℝ
  g : Fin 3 → Fin 3 → ℝ
  ν : Fin 3 → ℝ
  pumpRate : Fin 2 → ℝ

/-- In each compartment the state records volume, ion concentrations, and potential. -/
abbrev State := Fin 2 → ℝ × (Fin 3 → ℝ) × ℝ

/-- Compartment volume. -/
def volume (s : State) (j : Fin 2) : ℝ := (s j).1

/-- Ion concentration. -/
def concentration (s : State) (j : Fin 2) (i : Fin 3) : ℝ := (s j).2.1 i

/-- Membrane potential relative to the bath. -/
def potential (s : State) (j : Fin 2) : ℝ := (s j).2.2

/-- Sodium and potassium have valence +1; chloride has valence −1. -/
def ionValence (i : Fin 3) : ℝ := if i = 2 then -1 else 1

/-- The osmolarity of compartment `j`: `Osm_j = c_{j,0} + c_{j,1} + c_{j,2} + X_j / w_j`, the sum
of its ion concentrations `c_{j,i}` and of its impermeant-solute concentration, where `w_j` is
its volume. -/
noncomputable def osmolarity (p : Parameters) (s : State) (j : Fin 2) : ℝ :=
  (∑ i, concentration s j i) + p.X j / volume s j

/-- A physical state: `w_j > 0` and `c_{j,i} > 0` for every compartment `j` and ion `i`, and
each compartment is electroneutral, `∑ᵢ zᵢ c_{j,i} + z_j X_j / w_j = 0`, where `zᵢ` is
`ionValence i` and `z_j`, `X_j` are the valence and the amount of the impermeant solute. -/
def Physical (p : Parameters) (s : State) : Prop :=
  (∀ j, 0 < volume s j) ∧ (∀ j i, 0 < concentration s j i) ∧
    ∀ j, (∑ i, ionValence i * concentration s j i) +
      p.z j * (p.X j / volume s j) = 0

/-- At least two of three pathway coefficients are strictly positive. -/
def TwoPositive (a : Fin 3 → ℝ) : Prop :=
  (0 < a 0 ∧ 0 < a 1) ∨ (0 < a 0 ∧ 0 < a 2) ∨ (0 < a 1 ∧ 0 < a 2)

/-- Assumption 1 (passive system): `p_j = 0` for both compartments, `g_{i,k} ≥ 0` for every
ion and pathway, for each ion `i` at least two of `g_{i,eA}, g_{i,AB}, g_{i,eB}` are positive
(`TwoPositive`), `ν_k ≥ 0` for every pathway, and at least two of `ν_eA, ν_AB, ν_eB` are
positive. -/
def Passive (p : Parameters) : Prop :=
  (∀ j, p.pumpRate j = 0) ∧ (∀ i k, 0 ≤ p.g i k) ∧
    (∀ i, TwoPositive (p.g i)) ∧ (∀ k, 0 ≤ p.ν k) ∧ TwoPositive p.ν

/-- The molar flux of ion `i` on pathway `k`, oriented from side 1 to side 2 (eA: bath to A,
AB: A to B, eB: bath to B): `J_{i,k} = g_{i,k} / (F zᵢ) · (V₁ − V₂ − E)`, where `c₁, V₁` and
`c₂, V₂` are the ion's concentration and the potential on sides 1 and 2, the bath has
potential `0`, and `E = RT / (zᵢ F) · log (c₂ / c₁)` is the ion's Nernst potential
(`nernstPotential` with `cIn = c₁` and `cOut = c₂`), `zᵢ = ionValence i`. -/
noncomputable def ionFlux (p : Parameters) (s : State) (i k : Fin 3) : ℝ :=
  let c₁ := if k = 1 then concentration s 0 i else p.bath i
  let c₂ := if k = 0 then concentration s 0 i else concentration s 1 i
  let V₁ := if k = 1 then potential s 0 else 0
  let V₂ := if k = 0 then potential s 0 else potential s 1
  p.g i k / (p.F * ionValence i) *
    (V₁ - V₂ -
      MathlibExt.Biology.Biophysics.MembraneCable.nernstPotential p.R p.T (ionValence i) p.F c₁ c₂)

/-- The rate of change of the amount of ion `i` in compartment `j`: `J_{i,eA} − J_{i,AB}` in A
and `J_{i,eB} + J_{i,AB}` in B, plus the pump term: `−3 p_j` for sodium, `+2 p_j` for
potassium and `0` for chloride, with `J = ionFlux` and `p_j = pumpRate j`. -/
noncomputable def amountRate (p : Parameters) (s : State) (j : Fin 2) (i : Fin 3) : ℝ :=
  (if j = 0 then ionFlux p s i 0 - ionFlux p s i 1
    else ionFlux p s i 2 + ionFlux p s i 1) +
      (if i = 0 then -3 else if i = 1 then 2 else 0) * p.pumpRate j

/-- The rate of change of the volume of compartment `j`, with water flowing towards higher
osmolarity: `RT (ν_eA (Osm_A − O_e) + ν_AB (Osm_A − Osm_B))` for A and
`RT (ν_eB (Osm_B − O_e) + ν_AB (Osm_B − Osm_A))` for B, where `Osm_j = osmolarity p s j`. -/
noncomputable def volumeRate (p : Parameters) (s : State) (j : Fin 2) : ℝ :=
  p.R * p.T *
    (if j = 0 then
      p.ν 0 * (osmolarity p s 0 - p.O) +
        p.ν 1 * (osmolarity p s 0 - osmolarity p s 1)
    else
      p.ν 2 * (osmolarity p s 1 - p.O) +
        p.ν 1 * (osmolarity p s 1 - osmolarity p s 0))

/-- An equilibrium: a physical state `s` at which the volume rate and every ion-amount rate
vanish, `volumeRate p s j = 0` and `amountRate p s j i = 0` for every compartment `j` and
ion `i`. -/
def IsEquilibrium (p : Parameters) (s : State) : Prop :=
  Physical p s ∧ (∀ j, volumeRate p s j = 0) ∧ ∀ j i, amountRate p s j i = 0

/-- `C_eq² = [Cl]_e ([Na]_e + [K]_e)`, written without taking a square root. -/
noncomputable def ceqSq (p : Parameters) : ℝ := p.bath 2 * (p.bath 0 + p.bath 1)

/-- `ξ_j = (O_e − √(4 (1 − z_j²) C_eq² + z_j² O_e²)) / (1 − z_j²)` when `z_j² ≠ 1`, and
`ξ_j = (O_e² − 4 C_eq²) / (2 O_e)` when `z_j² = 1`, for compartment `j` with
impermeant-solute valence `z_j`. -/
noncomputable def xi (p : Parameters) (j : Fin 2) : ℝ :=
  if p.z j ^ 2 = 1 then (p.O ^ 2 - 4 * ceqSq p) / (2 * p.O)
  else (p.O - Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)) /
    (1 - p.z j ^ 2)

/-- `D_j = O_e + (z_j − 1) ξ_j`, the common denominator in the equilibrium concentration
formulas. -/
noncomputable def denominator (p : Parameters) (j : Fin 2) : ℝ :=
  p.O + (p.z j - 1) * xi p j

/-- Sodium has valence `+1`. -/
private theorem ionValence_zero : ionValence 0 = (1 : ℝ) := ite_eq_right (by decide)

/-- Potassium has valence `+1`. -/
private theorem ionValence_one : ionValence 1 = (1 : ℝ) := ite_eq_right (by decide)

/-- Chloride has valence `−1`. -/
private theorem ionValence_two : ionValence 2 = (-1 : ℝ) := ite_eq_left rfl

/-- For positive bath concentrations and `Y`, with `O_e = ∑ᵢ [i]_e + Y`, the bath
osmolarity `O_e` and `C_eq²` are positive and `4 C_eq² < O_e²`. -/
private theorem bath_facts (p : Parameters) (hBath : ∀ i, 0 < p.bath i) (hY : 0 < p.Y)
    (hOsmolarity : p.O = (∑ i, p.bath i) + p.Y) :
    0 < p.O ∧ 0 < ceqSq p ∧ 4 * ceqSq p < p.O ^ 2 := by
  have hb0 := hBath 0
  have hb1 := hBath 1
  have hb2 := hBath 2
  rw [Fin.sum_univ_three] at hOsmolarity
  have hO : 0 < p.O := by linarith
  have hC : 0 < ceqSq p := by
    simp only [ceqSq]
    positivity
  refine ⟨hO, hC, ?_⟩
  simp only [ceqSq]
  have hY2 : (0 : ℝ) < p.Y ^ 2 := by positivity
  have hYmix : (0 : ℝ) < 2 * p.Y * (p.bath 0 + p.bath 1 + p.bath 2) := by positivity
  have hsq : (0 : ℝ) ≤ (p.bath 0 + p.bath 1 - p.bath 2) ^ 2 := sq_nonneg _
  have key : p.O ^ 2 - 4 * (p.bath 2 * (p.bath 0 + p.bath 1))
      = (p.bath 0 + p.bath 1 - p.bath 2) ^ 2 + p.Y ^ 2
        + 2 * p.Y * (p.bath 0 + p.bath 1 + p.bath 2) := by
    rw [hOsmolarity]
    ring
  linarith

/-- The square root of the quarter-discriminant in the formula for `ξ_j`. -/
private noncomputable def discRoot (p : Parameters) (j : Fin 2) : ℝ :=
  Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)

/-- Clearing the denominator and rationalizing the numerator give two identities for `ξ_j`.
Both continue to hold when the quadratic degenerates to a linear equation. -/
private theorem xi_root_identities (p : Parameters) (j : Fin 2) (hO : 0 < p.O)
    (hC : 0 < ceqSq p) (hCO : 4 * ceqSq p < p.O ^ 2) :
    (1 - p.z j ^ 2) * xi p j = p.O - discRoot p j ∧
      (p.O + discRoot p j) * xi p j = p.O ^ 2 - 4 * ceqSq p := by
  by_cases hz : p.z j ^ 2 = 1
  · have hs : discRoot p j = p.O := by
      simp [discRoot, hz, Real.sqrt_sq hO.le]
    rw [hs, xi, ite_eq_left hz, hz, sub_self, zero_mul, sub_self, ← two_mul]
    exact ⟨rfl, mul_div_cancel₀ _ (mul_pos two_pos hO).ne'⟩
  have ha : 1 - p.z j ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have hΔ : 0 ≤ 4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2 := by
    linarith only [hC, mul_nonneg (sq_nonneg (p.z j)) (sub_nonneg.mpr hCO.le)]
  have hs : discRoot p j ^ 2 = 4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2 :=
    Real.sq_sqrt hΔ
  have hx : (1 - p.z j ^ 2) * xi p j = p.O - discRoot p j := by
    rw [xi, ite_eq_right hz, mul_div_cancel₀ _ ha]
    rfl
  refine ⟨hx, mul_left_cancel₀ ha ?_⟩
  linear_combination (p.O + discRoot p j) * hx - hs

/-- Rationalization puts `ξ_j` strictly between zero and the bath osmolarity. -/
private theorem xi_bounds (p : Parameters) (hBath : ∀ i, 0 < p.bath i) (hY : 0 < p.Y)
    (hOsmolarity : p.O = (∑ i, p.bath i) + p.Y) (j : Fin 2) :
    0 < xi p j ∧ xi p j < p.O := by
  obtain ⟨hO, hC, hCO⟩ := bath_facts p hBath hY hOsmolarity
  have hx := (xi_root_identities p j hO hC hCO).2
  have hs : 0 ≤ discRoot p j := Real.sqrt_nonneg _
  have hsum := add_pos_of_pos_of_nonneg hO hs
  constructor
  · exact pos_of_mul_pos_right (hx.symm ▸ sub_pos.mpr hCO) hsum.le
  · apply lt_of_mul_lt_mul_left _ hsum.le
    rw [hx]
    linarith only [hC, mul_nonneg hs hO.le]

/-- The electroneutrality quadratic in product form: `D_j (O_e - (1 + z_j) ξ_j) = 4 C_eq²`. -/
private theorem denominator_product (p : Parameters) (hBath : ∀ i, 0 < p.bath i)
    (hY : 0 < p.Y) (hOsmolarity : p.O = (∑ i, p.bath i) + p.Y) (j : Fin 2) :
    denominator p j * (p.O - (1 + p.z j) * xi p j) = 4 * ceqSq p := by
  obtain ⟨hO, hC, hCO⟩ := bath_facts p hBath hY hOsmolarity
  obtain ⟨hsub, hadd⟩ := xi_root_identities p j hO hC hCO
  unfold denominator
  linear_combination xi p j * hsub - hadd

/-- For positive bath concentrations and `Y`, with `O_e = ∑ᵢ [i]_e + Y`, the common
denominator `D_j = O_e + (z_j - 1) ξ_j` is positive. -/
private theorem denominator_pos (p : Parameters) (hBath : ∀ i, 0 < p.bath i)
    (hY : 0 < p.Y) (hOsmolarity : p.O = (∑ i, p.bath i) + p.Y) (j : Fin 2) :
    0 < denominator p j := by
  have hC := (bath_facts p hBath hY hOsmolarity).2.1
  have hprod := denominator_product p hBath hY hOsmolarity j
  have hpos : 0 < denominator p j * (p.O - (1 + p.z j) * xi p j) := by
    rw [hprod]
    positivity
  rcases mul_pos_iff.mp hpos with h | ⟨h₁, h₂⟩
  · exact h.1
  · -- The factors cannot both be negative: their sum is `2 (O_e - ξ_j)`.
    unfold denominator at h₁
    linarith only [h₁, h₂, (xi_bounds p hBath hY hOsmolarity j).2]

/-- The equilibrium state: volumes `X_j / ξ_j`, the Donnan ion concentrations and
the Nernst potentials for the common denominator `D_j`. -/
private noncomputable def eqState (p : Parameters) : State := fun j =>
  (p.X j / xi p j,
    (fun i =>
      if i = 0 then 2 * p.bath 0 * p.bath 2 / denominator p j
      else if i = 1 then 2 * p.bath 1 * p.bath 2 / denominator p j
      else denominator p j / 2),
    p.R * p.T / p.F * Real.log (denominator p j / (2 * p.bath 2)))

/-- The equilibrium volume in compartment `j`. -/
private theorem eqState_volume (p : Parameters) (j : Fin 2) :
    volume (eqState p) j = p.X j / xi p j :=
  rfl

/-- The equilibrium volume gives the prescribed impermeant-solute concentration. -/
private theorem eqState_solute (p : Parameters) (j : Fin 2) (hX : 0 < p.X j) :
    p.X j / volume (eqState p) j = xi p j := by
  rw [eqState_volume, div_div_cancel₀ hX.ne']

/-- The equilibrium sodium concentration in compartment `j`. -/
private theorem eqState_conc0 (p : Parameters) (j : Fin 2) :
    concentration (eqState p) j 0
      = 2 * p.bath 0 * p.bath 2 / denominator p j := by
  rfl

/-- The equilibrium potassium concentration in compartment `j`. -/
private theorem eqState_conc1 (p : Parameters) (j : Fin 2) :
    concentration (eqState p) j 1
      = 2 * p.bath 1 * p.bath 2 / denominator p j := by
  rfl

/-- The equilibrium chloride concentration in compartment `j`. -/
private theorem eqState_conc2 (p : Parameters) (j : Fin 2) :
    concentration (eqState p) j 2 = denominator p j / 2 := by
  rfl

/-- The equilibrium membrane potential in compartment `j`. -/
private theorem eqState_potential (p : Parameters) (j : Fin 2) :
    potential (eqState p) j
      = p.R * p.T / p.F * Real.log (denominator p j / (2 * p.bath 2)) :=
  rfl

/-- For positive bath concentrations and `Y`, with `O_e = ∑ᵢ [i]_e + Y`, the Donnan
concentrations balance charge:
`2 [Na]_e [Cl]_e / D_j + 2 [K]_e [Cl]_e / D_j − D_j / 2 + z_j ξ_j = 0`. -/
private theorem ion_balance (p : Parameters) (hBath : ∀ i, 0 < p.bath i)
    (hY : 0 < p.Y) (hOsmolarity : p.O = (∑ i, p.bath i) + p.Y) (j : Fin 2) :
    2 * p.bath 0 * p.bath 2 / denominator p j
      + 2 * p.bath 1 * p.bath 2 / denominator p j
      - denominator p j / 2 + p.z j * xi p j = 0 := by
  have hD0 := (denominator_pos p hBath hY hOsmolarity j).ne'
  have hprod := denominator_product p hBath hY hOsmolarity j
  unfold ceqSq at hprod
  field_simp
  unfold denominator at hprod ⊢
  linear_combination -hprod

/-- The ion flux on the bath-to-A pathway, with the sides reduced. -/
private theorem ionFlux_k0 (p : Parameters) (s : State) (i : Fin 3) :
    ionFlux p s i 0 = p.g i 0 / (p.F * ionValence i) *
      (0 - potential s 0 -
        MathlibExt.Biology.Biophysics.MembraneCable.nernstPotential p.R p.T
          (ionValence i) p.F (p.bath i) (concentration s 0 i)) := rfl

/-- The ion flux on the A-to-B pathway, with the sides reduced. -/
private theorem ionFlux_k1 (p : Parameters) (s : State) (i : Fin 3) :
    ionFlux p s i 1 = p.g i 1 / (p.F * ionValence i) *
      (potential s 0 - potential s 1 -
        MathlibExt.Biology.Biophysics.MembraneCable.nernstPotential p.R p.T
          (ionValence i) p.F (concentration s 0 i) (concentration s 1 i)) := rfl

/-- The ion flux on the bath-to-B pathway, with the sides reduced. -/
private theorem ionFlux_k2 (p : Parameters) (s : State) (i : Fin 3) :
    ionFlux p s i 2 = p.g i 2 / (p.F * ionValence i) *
      (0 - potential s 1 -
        MathlibExt.Biology.Biophysics.MembraneCable.nernstPotential p.R p.T
          (ionValence i) p.F (p.bath i) (concentration s 1 i)) := rfl

/-- For nonzero `b`, the bath-side driving force of a monovalent cation vanishes at
concentration `2 b b2 / D` and potential `(RT/F) log (D / (2 b2))`. -/
private theorem bath_factor_cation (R T F b b2 D : ℝ) (hb : b ≠ 0) :
    0 - R * T / F * Real.log (D / (2 * b2))
      - R * T / (1 * F) * Real.log ((2 * b * b2 / D) / b) = 0 := by
  have hinv : (2 * b * b2 / D) / b = (D / (2 * b2))⁻¹ := by
    rw [div_div, mul_right_comm, mul_div_mul_right _ _ hb, inv_div]
  rw [hinv, Real.log_inv]
  ring

/-- The bath-side driving force of chloride vanishes at concentration `D / 2` and
potential `(RT/F) log (D / (2 b2))`. -/
private theorem bath_factor_anion (R T F b2 D : ℝ) :
    0 - R * T / F * Real.log (D / (2 * b2))
      - R * T / ((-1) * F) * Real.log ((D / 2) / b2) = 0 := by
  rw [div_div]
  ring

/-- Every ion has positive concentration when the bath and `D_j` are positive. -/
private theorem eqState_concentration_pos (p : Parameters) (hBath : ∀ i, 0 < p.bath i)
    (j : Fin 2) (hD : 0 < denominator p j) (i : Fin 3) :
    0 < concentration (eqState p) j i := by
  have cation (k : Fin 3) : 0 < 2 * p.bath k * p.bath 2 / denominator p j :=
    div_pos (mul_pos (mul_pos two_pos (hBath k)) (hBath 2)) hD
  fin_cases i
  · exact cation 0
  · exact cation 1
  · exact div_pos hD two_pos

/-- The bath-to-compartment driving force vanishes for every ion in either compartment. -/
private theorem bath_driving_force (p : Parameters) (hBath : ∀ i, 0 < p.bath i)
    (j : Fin 2) (i : Fin 3) :
    0 - potential (eqState p) j -
      MathlibExt.Biology.Biophysics.MembraneCable.nernstPotential p.R p.T (ionValence i) p.F
        (p.bath i) (concentration (eqState p) j i) = 0 := by
  have cation (k : Fin 3) :=
    bath_factor_cation p.R p.T p.F (p.bath k) (p.bath 2) (denominator p j) (hBath k).ne'
  fin_cases i
  · exact cation 0
  · exact cation 1
  · exact bath_factor_anion p.R p.T p.F (p.bath 2) (denominator p j)

/-- For positive bath concentrations and `Y`, with `O_e = ∑ᵢ [i]_e + Y`, every ion
flux on every pathway vanishes at the equilibrium state. -/
private theorem flux_zero (p : Parameters) (hBath : ∀ i, 0 < p.bath i)
    (hY : 0 < p.Y) (hOsmolarity : p.O = (∑ i, p.bath i) + p.Y) (i k : Fin 3) :
    ionFlux p (eqState p) i k = 0 := by
  have hD := denominator_pos p hBath hY hOsmolarity
  have hforce (j : Fin 2) := bath_driving_force p hBath j i
  fin_cases k
  · change ionFlux p (eqState p) i 0 = 0
    rw [ionFlux_k0, hforce 0, mul_zero]
  · -- The A-to-B driving force is the difference of the two bath driving forces.
    change ionFlux p (eqState p) i 1 = 0
    rw [ionFlux_k1]
    apply mul_eq_zero_of_right
    have hc (j : Fin 2) := (eqState_concentration_pos p hBath j (hD j) i).ne'
    have hA := hforce 0
    have hB := hforce 1
    unfold MathlibExt.Biology.Biophysics.MembraneCable.nernstPotential at hA hB ⊢
    rw [Real.log_div (hc 0) (hBath i).ne'] at hA
    rw [Real.log_div (hc 1) (hBath i).ne'] at hB
    rw [Real.log_div (hc 1) (hc 0)]
    linear_combination hB - hA
  · change ionFlux p (eqState p) i 2 = 0
    rw [ionFlux_k2, hforce 1, mul_zero]

/-- For positive bath concentrations and `Y`, with `O_e = ∑ᵢ [i]_e + Y` and `X_j > 0`,
each compartment has bath osmolarity at the equilibrium state. -/
private theorem osm_eq (p : Parameters) (hBath : ∀ i, 0 < p.bath i) (hY : 0 < p.Y)
    (hOsmolarity : p.O = (∑ i, p.bath i) + p.Y) (hX : ∀ j, 0 < p.X j)
    (j : Fin 2) : osmolarity p (eqState p) j = p.O := by
  have hb := ion_balance p hBath hY hOsmolarity j
  unfold denominator at hb
  simp only [osmolarity, Fin.sum_univ_three, eqState_conc0 p j, eqState_conc1 p j,
    eqState_conc2 p j, eqState_solute p j (hX j), denominator]
  linear_combination hb

/-- Let `R, T, F > 0`, let the bath have positive ion concentrations `[i]_e` and
impermeant-solute concentration `Y > 0`, be electroneutral (`∑ᵢ zᵢ [i]_e + z_Y Y = 0`) and have
osmolarity `O_e = ∑ᵢ [i]_e + Y`, let `X_j > 0`, and assume Assumption 1 (`Passive`). Then
`4 C_eq² < O_e²` and `ξ_j > 0`, and there is an equilibrium at which, for
`j = A, B` and `D_j = O_e + (z_j − 1) ξ_j`: `D_j > 0`, `X_j / w_j = ξ_j`, `[Cl]_j = D_j / 2`,
`[Na]_j = 2 [Na]_e [Cl]_e / D_j`, `[K]_j = 2 [K]_e [Cl]_e / D_j`, `w_j = X_j / ξ_j` and
`V_j = (RT / F) log (D_j / (2 [Cl]_e))`, potentials being measured from the bath's zero.

Source: K. Tarrant, A. R. Kay, Z. Aminzare, "Stability and Robustness of a Generalized
Pump-Leak Model for Epithelial Vesicles", Bulletin of Mathematical Biology (2026),
Assumption 1, Lemma 1, Proposition 1 and Equations (9)–(17),
https://doi.org/10.1007/s11538-026-01683-7. -/
public theorem passive_donnan_equilibrium (p : Parameters)
    (hR : 0 < p.R) (hT : 0 < p.T) (hF : 0 < p.F)
    (hBath : ∀ i, 0 < p.bath i) (hY : 0 < p.Y)
    (hBathNeutral : (∑ i, ionValence i * p.bath i) + p.zY * p.Y = 0)
    (hOsmolarity : p.O = (∑ i, p.bath i) + p.Y)
    (hX : ∀ j, 0 < p.X j) (hPassive : Passive p) :
    4 * ceqSq p < p.O ^ 2 ∧ (∀ j, 0 < xi p j) ∧
      ∃ sEq : State, IsEquilibrium p sEq ∧
        ∀ j : Fin 2,
          0 < denominator p j ∧
          p.X j / volume sEq j = xi p j ∧
          concentration sEq j 2 = denominator p j / 2 ∧
          concentration sEq j 0 = 2 * p.bath 0 * p.bath 2 / denominator p j ∧
          concentration sEq j 1 = 2 * p.bath 1 * p.bath 2 / denominator p j ∧
          volume sEq j = p.X j / xi p j ∧
          potential sEq j = p.R * p.T / p.F *
            Real.log (denominator p j / (2 * p.bath 2))
    := by
  -- The positivity of `R`, `T`, `F` and bath electroneutrality are not needed below.
  have _unused := And.intro hR (And.intro hT (And.intro hF hBathNeutral))
  have hCO : 4 * ceqSq p < p.O ^ 2 :=
    (bath_facts p hBath hY hOsmolarity).2.2
  refine ⟨hCO, fun j => (xi_bounds p hBath hY hOsmolarity j).1, eqState p, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro j
        rw [eqState_volume p j]
        exact div_pos (hX j) (xi_bounds p hBath hY hOsmolarity j).1
      · intro j
        exact eqState_concentration_pos p hBath j (denominator_pos p hBath hY hOsmolarity j)
      · intro j
        simp only [Fin.sum_univ_three, ionValence_zero, ionValence_one,
          ionValence_two, eqState_conc0 p j, eqState_conc1 p j, eqState_conc2 p j,
          eqState_solute p j (hX j)]
        linear_combination ion_balance p hBath hY hOsmolarity j
    · intro j
      have hOA : osmolarity p (eqState p) 0 = p.O :=
        osm_eq p hBath hY hOsmolarity hX 0
      have hOB : osmolarity p (eqState p) 1 = p.O :=
        osm_eq p hBath hY hOsmolarity hX 1
      by_cases hj : j = 0
      · subst hj
        unfold volumeRate
        rw [ite_eq_left rfl, hOA, hOB]
        ring
      · unfold volumeRate
        rw [ite_eq_right hj, hOA, hOB]
        ring
    · intro j i
      have hflux0 := flux_zero p hBath hY hOsmolarity i 0
      have hflux1 := flux_zero p hBath hY hOsmolarity i 1
      have hflux2 := flux_zero p hBath hY hOsmolarity i 2
      have hpump : p.pumpRate j = 0 := hPassive.1 j
      unfold amountRate
      by_cases hj : j = 0
      · rw [ite_eq_left hj, hflux0, hflux1, hpump]
        ring
      · rw [ite_eq_right hj, hflux2, hflux1, hpump]
        ring
  · intro j
    exact ⟨denominator_pos p hBath hY hOsmolarity j, eqState_solute p j (hX j),
      eqState_conc2 p j, eqState_conc0 p j, eqState_conc1 p j, eqState_volume p j,
      eqState_potential p j⟩

end WantedExt.Biology.PassiveDonnanEquilibriumWanted
