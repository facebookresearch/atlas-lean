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

/-- When `4 C_eq² < O_e²` and `1 - z_j² > 0`, the quarter-discriminant
`Δ = 4 (1 - z_j²) C_eq² + z_j² O_e²` is below `O_e²`. -/
private theorem delta_lt_of_pos (p : Parameters) (hCO : 4 * ceqSq p < p.O ^ 2)
    (j : Fin 2) (ha : 0 < 1 - p.z j ^ 2) :
    4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2 < p.O ^ 2 := by
  have h := mul_lt_mul_of_pos_left hCO ha
  have heq : (1 - p.z j ^ 2) * p.O ^ 2 + p.z j ^ 2 * p.O ^ 2 = p.O ^ 2 := by ring
  linarith

/-- When `4 C_eq² < O_e²` and `1 - z_j² < 0`, the quarter-discriminant
`Δ = 4 (1 - z_j²) C_eq² + z_j² O_e²` exceeds `O_e²`. -/
private theorem osq_lt_delta_of_neg (p : Parameters) (hCO : 4 * ceqSq p < p.O ^ 2)
    (j : Fin 2) (ha : 1 - p.z j ^ 2 < 0) :
    p.O ^ 2 < 4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2 := by
  have h1 : (0 : ℝ) < (p.z j ^ 2 - 1) * (p.O ^ 2 - 4 * ceqSq p) :=
    mul_pos (by linarith) (by linarith)
  have heq : 4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2 - p.O ^ 2
      = (p.z j ^ 2 - 1) * (p.O ^ 2 - 4 * ceqSq p) := by ring
  linarith

/-- When `C_eq² ≥ 0` and `1 - z_j² ≥ 0`, the quarter-discriminant
`Δ = 4 (1 - z_j²) C_eq² + z_j² O_e²` is nonnegative. -/
private theorem delta_nonneg_of_pos (p : Parameters) (hC : 0 ≤ ceqSq p)
    (j : Fin 2) (ha : 0 ≤ 1 - p.z j ^ 2) :
    0 ≤ 4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2 := by
  have h1 : (0 : ℝ) ≤ 4 * (1 - p.z j ^ 2) * ceqSq p := by positivity
  have h2 : (0 : ℝ) ≤ p.z j ^ 2 * p.O ^ 2 := by positivity
  linarith

/-- For positive bath concentrations and `Y`, with `O_e = ∑ᵢ [i]_e + Y`, the
impermeant-solute concentration `ξ_j` is positive in both branches. -/
private theorem xi_pos (p : Parameters) (hBath : ∀ i, 0 < p.bath i) (hY : 0 < p.Y)
    (hOsmolarity : p.O = (∑ i, p.bath i) + p.Y) (j : Fin 2) : 0 < xi p j := by
  obtain ⟨hO, -, hCO⟩ := bath_facts p hBath hY hOsmolarity
  by_cases hz : p.z j ^ 2 = 1
  · have hξ : xi p j = (p.O ^ 2 - 4 * ceqSq p) / (2 * p.O) := by
      unfold xi
      rw [ite_eq_left hz]
    rw [hξ]
    exact div_pos (by linarith) (by linarith)
  · have hξ : xi p j
        = (p.O - Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)) /
          (1 - p.z j ^ 2) := by
      unfold xi
      rw [ite_eq_right hz]
    rw [hξ]
    by_cases ha : 0 < 1 - p.z j ^ 2
    · refine div_pos ?_ ha
      rw [sub_pos, Real.sqrt_lt' hO]
      exact delta_lt_of_pos p hCO j ha
    · have ha' : 1 - p.z j ^ 2 < 0 :=
        lt_of_le_of_ne (le_of_not_gt ha) (by intro hcon; apply hz; linarith)
      have hΔ := osq_lt_delta_of_neg p hCO j ha'
      have hnum : p.O
          - Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2) < 0 := by
        rw [sub_neg, Real.lt_sqrt hO.le]
        exact hΔ
      exact div_pos_of_neg_of_neg hnum ha'

/-- For positive bath concentrations and `Y`, with `O_e = ∑ᵢ [i]_e + Y`, `ξ_j`
satisfies the electroneutrality quadratic
`(1 - z_j²) ξ_j² - 2 O_e ξ_j + (O_e² - 4 C_eq²) = 0`. -/
private theorem quad_relation (p : Parameters) (hBath : ∀ i, 0 < p.bath i)
    (hY : 0 < p.Y) (hOsmolarity : p.O = (∑ i, p.bath i) + p.Y) (j : Fin 2) :
    (1 - p.z j ^ 2) * (xi p j) ^ 2 - 2 * p.O * xi p j
      + (p.O ^ 2 - 4 * ceqSq p) = 0 := by
  obtain ⟨hO, hC, hCO⟩ := bath_facts p hBath hY hOsmolarity
  by_cases hz : p.z j ^ 2 = 1
  · have hξ : xi p j = (p.O ^ 2 - 4 * ceqSq p) / (2 * p.O) := by
      unfold xi
      rw [ite_eq_left hz]
    have hz1 : (1 : ℝ) - p.z j ^ 2 = 0 := by linarith
    have hO0 : p.O ≠ 0 := ne_of_gt hO
    have h2Oξ : 2 * p.O * xi p j = p.O ^ 2 - 4 * ceqSq p := by
      rw [hξ]
      field_simp
    rw [hz1, zero_mul, zero_sub]
    linear_combination -h2Oξ
  · have hξ : xi p j
        = (p.O - Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)) /
          (1 - p.z j ^ 2) := by
      unfold xi
      rw [ite_eq_right hz]
    have ha0 : (1 : ℝ) - p.z j ^ 2 ≠ 0 := by
      intro hcon
      apply hz
      linarith
    have hΔnn : 0 ≤ 4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2 := by
      by_cases ha : 0 ≤ 1 - p.z j ^ 2
      · exact delta_nonneg_of_pos p hC.le j ha
      · have ha' : 1 - p.z j ^ 2 < 0 := lt_of_not_ge ha
        have hΔ := osq_lt_delta_of_neg p hCO j ha'
        have hO2 : (0 : ℝ) ≤ p.O ^ 2 := sq_nonneg _
        linarith
    have hsq : Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2) ^ 2
        = 4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2 :=
      Real.sq_sqrt hΔnn
    have hdisc : discrim (1 - p.z j ^ 2) (-2 * p.O) (p.O ^ 2 - 4 * ceqSq p)
        = (2 * Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2))
          * (2 * Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)) := by
      unfold discrim
      linear_combination (-4) * hsq
    have hmem : (1 - p.z j ^ 2) * (xi p j * xi p j) + (-2 * p.O) * xi p j
        + (p.O ^ 2 - 4 * ceqSq p) = 0 := by
      have h2a : (2 : ℝ) * (1 - p.z j ^ 2) ≠ 0 := mul_ne_zero two_ne_zero ha0
      rw [quadratic_eq_zero_iff ha0 hdisc]
      right
      rw [hξ]
      field_simp
    linear_combination hmem

/-- For the quarter-discriminant `Δ = 4 (1 - z_j²) C_eq² + z_j² O_e²`,
`(√Δ - z_j O_e) (√Δ + z_j O_e) = Δ - z_j² O_e² = 4 (1 - z_j²) C_eq²` when `Δ ≥ 0`. -/
private theorem disc_factored (p : Parameters) (j : Fin 2)
    (hΔ : 0 ≤ 4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2) :
    (Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2) - p.z j * p.O)
      * (Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)
        + p.z j * p.O)
      = 4 * (1 - p.z j ^ 2) * ceqSq p := by
  have hsq := Real.sq_sqrt hΔ
  linear_combination hsq

/-- For positive bath concentrations and `Y`, with `O_e = ∑ᵢ [i]_e + Y`, the common
denominator `D_j = O_e + (z_j - 1) ξ_j` is positive. -/
private theorem denominator_pos (p : Parameters) (hBath : ∀ i, 0 < p.bath i)
    (hY : 0 < p.Y) (hOsmolarity : p.O = (∑ i, p.bath i) + p.Y) (j : Fin 2) :
    0 < denominator p j := by
  obtain ⟨hO, hC, hCO⟩ := bath_facts p hBath hY hOsmolarity
  have hO0 : p.O ≠ 0 := ne_of_gt hO
  have hD : denominator p j = p.O + (p.z j - 1) * xi p j := rfl
  by_cases hz : p.z j ^ 2 = 1
  · have hz12 : p.z j = 1 ∨ p.z j = -1 := sq_eq_one_iff.mp hz
    have hξe : xi p j = (p.O ^ 2 - 4 * ceqSq p) / (2 * p.O) := by
      unfold xi
      rw [ite_eq_left hz]
    rcases hz12 with h1 | hm1
    · rw [hD, h1]
      have hzero : ((1 : ℝ) - 1) * xi p j = 0 := by ring
      rw [hzero, add_zero]
      exact hO
    · have hD2 : denominator p j = 4 * ceqSq p / p.O := by
        rw [hD, hm1, hξe]
        field_simp
        ring
      rw [hD2]
      exact div_pos (by linarith [hC]) hO
  · have hξ : xi p j
        = (p.O - Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)) /
          (1 - p.z j ^ 2) := by
      unfold xi
      rw [ite_eq_right hz]
    have ha0 : (1 : ℝ) - p.z j ^ 2 ≠ 0 := by
      intro hcon
      apply hz
      linarith
    have h1z : (1 : ℝ) + p.z j ≠ 0 := by
      intro hcon
      have hzm : p.z j = -1 := by linarith
      apply hz
      rw [hzm]
      norm_num
    have hΔnn : 0 ≤ 4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2 := by
      by_cases ha : 0 ≤ 1 - p.z j ^ 2
      · exact delta_nonneg_of_pos p hC.le j ha
      · have ha' : 1 - p.z j ^ 2 < 0 := lt_of_not_ge ha
        have hΔ := osq_lt_delta_of_neg p hCO j ha'
        have hO2 : (0 : ℝ) ≤ p.O ^ 2 := sq_nonneg _
        linarith
    have hfact := disc_factored p j hΔnn
    have hu0 : 0
        ≤ Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2) :=
      Real.sqrt_nonneg _
    have haxi : (1 - p.z j ^ 2) * xi p j
        = p.O - Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2) := by
      rw [hξ]
      field_simp
    have key : (1 + p.z j) * denominator p j
        = p.z j * p.O
          + Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2) := by
      have h1 : (1 + p.z j) * denominator p j
          = (1 + p.z j) * p.O + (p.z j ^ 2 - 1) * xi p j := by
        rw [hD]
        ring
      have h2 : (p.z j ^ 2 - 1) * xi p j
          = -(p.O
            - Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)) := by
        linear_combination -haxi
      linear_combination h1 + h2
    by_cases ha : 0 < 1 - p.z j ^ 2
    · have h1zpos : (0 : ℝ) < 1 + p.z j := by
        linarith [sq_nonneg (p.z j + 1), ha]
      have h4pos : (0 : ℝ) < 4 * (1 - p.z j ^ 2) * ceqSq p := by positivity
      have hnum : (0 : ℝ) < p.z j * p.O
          + Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2) := by
        by_cases hzp : 0 < p.z j
        · have hzpO : (0 : ℝ) < p.z j * p.O := mul_pos hzp hO
          linarith [hu0]
        · have hzp' : p.z j ≤ 0 := le_of_not_gt hzp
          have hmpos : (0 : ℝ)
              < Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)
                - p.z j * p.O := by
            have hnn : (0 : ℝ) ≤ -(p.z j * p.O) :=
              neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hzp' hO.le)
            have hne : Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)
                - p.z j * p.O ≠ 0 := by
              intro hcon
              have h0 : (Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p
                  + p.z j ^ 2 * p.O ^ 2) - p.z j * p.O)
                  * (Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)
                    + p.z j * p.O) = 0 := by
                rw [hcon, zero_mul]
              rw [hfact] at h0
              linarith [h4pos]
            have hle : (0 : ℝ)
                ≤ Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)
                  - p.z j * p.O := by
              linarith [hu0]
            exact lt_of_le_of_ne hle (Ne.symm hne)
          have hdiv : Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)
                + p.z j * p.O
              = 4 * (1 - p.z j ^ 2) * ceqSq p
                / (Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)
                  - p.z j * p.O) := by
            rw [eq_div_iff (ne_of_gt hmpos)]
            linear_combination hfact
          have hpos : (0 : ℝ)
              < Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)
                + p.z j * p.O := by
            rw [hdiv]
            exact div_pos h4pos hmpos
          linarith [hpos]
      have hDeq : denominator p j
          = (p.z j * p.O
            + Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2))
            / (1 + p.z j) := by
        rw [eq_div_iff (ne_of_gt h1zpos)]
        linear_combination key
      rw [hDeq]
      exact div_pos hnum h1zpos
    · have ha' : 1 - p.z j ^ 2 < 0 :=
        lt_of_le_of_ne (le_of_not_gt ha) (by intro hcon; apply hz; linarith)
      have hsq1 : (1 : ℝ) < p.z j ^ 2 := by linarith
      by_cases hz1 : 1 < p.z j
      · have h1zpos : (0 : ℝ) < 1 + p.z j := by linarith
        have hzpos : (0 : ℝ) < p.z j := by linarith
        have hzpO : (0 : ℝ) < p.z j * p.O := mul_pos hzpos hO
        have hnum : (0 : ℝ) < p.z j * p.O
            + Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2) := by
          linarith [hu0]
        have hDeq : denominator p j
            = (p.z j * p.O
              + Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2))
              / (1 + p.z j) := by
          rw [eq_div_iff (ne_of_gt h1zpos)]
          linear_combination key
        rw [hDeq]
        exact div_pos hnum h1zpos
      · have hzm1 : p.z j < -1 := by
          push Not at hz1
          by_contra hcon
          push Not at hcon
          have hnn : (0 : ℝ) ≤ (1 - p.z j) * (1 + p.z j) :=
            mul_nonneg (by linarith) (by linarith)
          linarith [hsq1, hnn]
        have h1zneg : 1 + p.z j < 0 := by linarith
        have h4neg : 4 * (1 - p.z j ^ 2) * ceqSq p < 0 := by
          have hneg : (1 - p.z j ^ 2) * ceqSq p < 0 := mul_neg_of_neg_of_pos ha' hC
          linarith
        have hmpos : (0 : ℝ)
            < Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)
              - p.z j * p.O := by
          have h1 : (0 : ℝ) < -(p.z j * p.O) := by
            have h2 : p.z j * p.O < 0 := mul_neg_of_neg_of_pos (by linarith) hO
            linarith
          linarith [hu0]
        have hdiv : Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)
              + p.z j * p.O
            = 4 * (1 - p.z j ^ 2) * ceqSq p
              / (Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)
                - p.z j * p.O) := by
          rw [eq_div_iff (ne_of_gt hmpos)]
          linear_combination hfact
        have hnum : p.z j * p.O
            + Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)
            < 0 := by
          have hneg : Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)
              + p.z j * p.O < 0 := by
            rw [hdiv]
            exact div_neg_of_neg_of_pos h4neg hmpos
          linarith [hneg]
        have hDeq : denominator p j
            = (p.z j * p.O
              + Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2))
              / (1 + p.z j) := by
          rw [eq_div_iff h1z]
          linear_combination key
        rw [hDeq]
        exact div_pos_of_neg_of_neg hnum h1zneg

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

/-- The equilibrium sodium concentration in compartment `j`. -/
private theorem eqState_conc0 (p : Parameters) (j : Fin 2) :
    concentration (eqState p) j 0
      = 2 * p.bath 0 * p.bath 2 / denominator p j := by
  have h : concentration (eqState p) j 0
      = (if (0 : Fin 3) = 0 then 2 * p.bath 0 * p.bath 2 / denominator p j
        else if (0 : Fin 3) = 1 then 2 * p.bath 1 * p.bath 2 / denominator p j
        else denominator p j / 2) := rfl
  rw [h, ite_eq_left rfl]

/-- The equilibrium potassium concentration in compartment `j`. -/
private theorem eqState_conc1 (p : Parameters) (j : Fin 2) :
    concentration (eqState p) j 1
      = 2 * p.bath 1 * p.bath 2 / denominator p j := by
  have h : concentration (eqState p) j 1
      = (if (1 : Fin 3) = 0 then 2 * p.bath 0 * p.bath 2 / denominator p j
        else if (1 : Fin 3) = 1 then 2 * p.bath 1 * p.bath 2 / denominator p j
        else denominator p j / 2) := rfl
  rw [h, ite_eq_right (by decide : (1 : Fin 3) ≠ 0), ite_eq_left rfl]

/-- The equilibrium chloride concentration in compartment `j`. -/
private theorem eqState_conc2 (p : Parameters) (j : Fin 2) :
    concentration (eqState p) j 2 = denominator p j / 2 := by
  have h : concentration (eqState p) j 2
      = (if (2 : Fin 3) = 0 then 2 * p.bath 0 * p.bath 2 / denominator p j
        else if (2 : Fin 3) = 1 then 2 * p.bath 1 * p.bath 2 / denominator p j
        else denominator p j / 2) := rfl
  rw [h, ite_eq_right (by decide : (2 : Fin 3) ≠ 0),
    ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]

/-- The equilibrium membrane potential in compartment `j`. -/
private theorem eqState_potential (p : Parameters) (j : Fin 2) :
    potential (eqState p) j
      = p.R * p.T / p.F * Real.log (denominator p j / (2 * p.bath 2)) :=
  rfl

/-- For positive bath concentrations and `Y`, with `O_e = ∑ᵢ [i]_e + Y` and `D_j ≠ 0`, the Donnan
concentrations balance charge:
`2 [Na]_e [Cl]_e / D_j + 2 [K]_e [Cl]_e / D_j − D_j / 2 + z_j ξ_j = 0`. -/
private theorem ion_balance (p : Parameters) (hBath : ∀ i, 0 < p.bath i)
    (hY : 0 < p.Y) (hOsmolarity : p.O = (∑ i, p.bath i) + p.Y) (j : Fin 2)
    (hD0 : denominator p j ≠ 0) :
    2 * p.bath 0 * p.bath 2 / denominator p j
      + 2 * p.bath 1 * p.bath 2 / denominator p j
      - denominator p j / 2 + p.z j * xi p j = 0 := by
  have hquad := quad_relation p hBath hY hOsmolarity j
  simp only [ceqSq] at hquad
  have hD : denominator p j = p.O + (p.z j - 1) * xi p j := rfl
  field_simp
  rw [hD]
  linear_combination -hquad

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

/-- For nonzero `b`, `b2` and `D`, the bath-side driving force of a monovalent cation vanishes at
concentration `2 b b2 / D` and potential `(RT/F) log (D / (2 b2))`. -/
private theorem bath_factor_cation (R T F b b2 D : ℝ) (hb : b ≠ 0)
    (hb2 : b2 ≠ 0) (hD : D ≠ 0) :
    0 - R * T / F * Real.log (D / (2 * b2))
      - R * T / (1 * F) * Real.log ((2 * b * b2 / D) / b) = 0 := by
  have hb2' : (2 : ℝ) * b2 ≠ 0 := mul_ne_zero two_ne_zero hb2
  have hinv : (2 * b * b2 / D) / b = (D / (2 * b2))⁻¹ := by
    field_simp
  rw [hinv, Real.log_inv]
  ring

/-- For nonzero `b2` and `D`, the bath-side driving force of chloride vanishes at concentration
`D / 2` and potential `(RT/F) log (D / (2 b2))`. -/
private theorem bath_factor_anion (R T F b2 D : ℝ) (hb2 : b2 ≠ 0)
    (hD : D ≠ 0) :
    0 - R * T / F * Real.log (D / (2 * b2))
      - R * T / ((-1) * F) * Real.log ((D / 2) / b2) = 0 := by
  have heq : D / 2 / b2 = D / (2 * b2) := by
    field_simp
  rw [heq]
  ring

/-- For nonzero `b`, `b2`, `DA` and `DB`, the A-to-B driving force of a monovalent cation vanishes
at concentrations `2 b b2 / DA` in A and `2 b b2 / DB` in B and potentials
`(RT/F) log (DA / (2 b2))` in A and `(RT/F) log (DB / (2 b2))` in B. -/
private theorem ab_factor_cation (R T F b b2 DA DB : ℝ) (hb : b ≠ 0)
    (hb2 : b2 ≠ 0) (hDA : DA ≠ 0) (hDB : DB ≠ 0) :
    R * T / F * Real.log (DA / (2 * b2)) - R * T / F * Real.log (DB / (2 * b2))
      - R * T / (1 * F) * Real.log ((2 * b * b2 / DB) / (2 * b * b2 / DA))
      = 0 := by
  have hb2' : (2 : ℝ) * b2 ≠ 0 := mul_ne_zero two_ne_zero hb2
  have hX0 : DA / (2 * b2) ≠ 0 := div_ne_zero hDA hb2'
  have hY0 : DB / (2 * b2) ≠ 0 := div_ne_zero hDB hb2'
  have hratio : (2 * b * b2 / DB) / (2 * b * b2 / DA) = DA / DB := by
    field_simp
  have hdiv : (DA / (2 * b2)) / (DB / (2 * b2)) = DA / DB := by
    field_simp
  have hlog : Real.log (DA / (2 * b2)) - Real.log (DB / (2 * b2))
      = Real.log (DA / DB) := by
    rw [← Real.log_div hX0 hY0, hdiv]
  rw [hratio, ← mul_sub, hlog]
  ring

/-- For nonzero `b2`, `DA` and `DB`, the A-to-B driving force of chloride vanishes at
concentrations `DA / 2` in A and `DB / 2` in B and potentials `(RT/F) log (DA / (2 b2))` in A
and `(RT/F) log (DB / (2 b2))` in B. -/
private theorem ab_factor_anion (R T F b2 DA DB : ℝ) (hb2 : b2 ≠ 0)
    (hDA : DA ≠ 0) (hDB : DB ≠ 0) :
    R * T / F * Real.log (DA / (2 * b2)) - R * T / F * Real.log (DB / (2 * b2))
      - R * T / ((-1) * F) * Real.log ((DB / 2) / (DA / 2)) = 0 := by
  have hb2' : (2 : ℝ) * b2 ≠ 0 := mul_ne_zero two_ne_zero hb2
  have hX0 : DA / (2 * b2) ≠ 0 := div_ne_zero hDA hb2'
  have hY0 : DB / (2 * b2) ≠ 0 := div_ne_zero hDB hb2'
  have hratio : (DB / 2) / (DA / 2) = DB / DA := by
    field_simp
  have hinv : DB / DA = (DA / DB)⁻¹ := by
    field_simp
  have hdiv : (DA / (2 * b2)) / (DB / (2 * b2)) = DA / DB := by
    field_simp
  have hlog : Real.log (DA / (2 * b2)) - Real.log (DB / (2 * b2))
      = Real.log (DA / DB) := by
    rw [← Real.log_div hX0 hY0, hdiv]
  rw [hratio, hinv, Real.log_inv, ← mul_sub, hlog]
  ring

/-- For positive bath concentrations and `Y`, with `O_e = ∑ᵢ [i]_e + Y`, every ion
flux on every pathway vanishes at the equilibrium state. -/
private theorem flux_zero (p : Parameters) (hBath : ∀ i, 0 < p.bath i)
    (hY : 0 < p.Y) (hOsmolarity : p.O = (∑ i, p.bath i) + p.Y) (i k : Fin 3) :
    ionFlux p (eqState p) i k = 0 := by
  have hDA : 0 < denominator p 0 := denominator_pos p hBath hY hOsmolarity 0
  have hDB : 0 < denominator p 1 := denominator_pos p hBath hY hOsmolarity 1
  have hb0 : p.bath 0 ≠ 0 := ne_of_gt (hBath 0)
  have hb1 : p.bath 1 ≠ 0 := ne_of_gt (hBath 1)
  have hb2 : p.bath 2 ≠ 0 := ne_of_gt (hBath 2)
  have hDA0 : denominator p 0 ≠ 0 := ne_of_gt hDA
  have hDB0 : denominator p 1 ≠ 0 := ne_of_gt hDB
  fin_cases k
  · change ionFlux p (eqState p) i 0 = 0
    fin_cases i
    · change ionFlux p (eqState p) 0 0 = 0
      rw [ionFlux_k0 p (eqState p) 0, eqState_potential p 0, eqState_conc0 p 0,
        ionValence_zero]
      simp only [MathlibExt.Biology.Biophysics.MembraneCable.nernstPotential]
      rw [bath_factor_cation p.R p.T p.F (p.bath 0) (p.bath 2) (denominator p 0)
        hb0 hb2 hDA0, mul_zero]
    · change ionFlux p (eqState p) 1 0 = 0
      rw [ionFlux_k0 p (eqState p) 1, eqState_potential p 0, eqState_conc1 p 0,
        ionValence_one]
      simp only [MathlibExt.Biology.Biophysics.MembraneCable.nernstPotential]
      rw [bath_factor_cation p.R p.T p.F (p.bath 1) (p.bath 2) (denominator p 0)
        hb1 hb2 hDA0, mul_zero]
    · change ionFlux p (eqState p) 2 0 = 0
      rw [ionFlux_k0 p (eqState p) 2, eqState_potential p 0, eqState_conc2 p 0,
        ionValence_two]
      simp only [MathlibExt.Biology.Biophysics.MembraneCable.nernstPotential]
      rw [bath_factor_anion p.R p.T p.F (p.bath 2) (denominator p 0) hb2 hDA0,
        mul_zero]
  · change ionFlux p (eqState p) i 1 = 0
    fin_cases i
    · change ionFlux p (eqState p) 0 1 = 0
      rw [ionFlux_k1 p (eqState p) 0, eqState_potential p 0, eqState_potential p 1,
        eqState_conc0 p 0, eqState_conc0 p 1, ionValence_zero]
      simp only [MathlibExt.Biology.Biophysics.MembraneCable.nernstPotential]
      rw [ab_factor_cation p.R p.T p.F (p.bath 0) (p.bath 2) (denominator p 0)
        (denominator p 1) hb0 hb2 hDA0 hDB0, mul_zero]
    · change ionFlux p (eqState p) 1 1 = 0
      rw [ionFlux_k1 p (eqState p) 1, eqState_potential p 0, eqState_potential p 1,
        eqState_conc1 p 0, eqState_conc1 p 1, ionValence_one]
      simp only [MathlibExt.Biology.Biophysics.MembraneCable.nernstPotential]
      rw [ab_factor_cation p.R p.T p.F (p.bath 1) (p.bath 2) (denominator p 0)
        (denominator p 1) hb1 hb2 hDA0 hDB0, mul_zero]
    · change ionFlux p (eqState p) 2 1 = 0
      rw [ionFlux_k1 p (eqState p) 2, eqState_potential p 0, eqState_potential p 1,
        eqState_conc2 p 0, eqState_conc2 p 1, ionValence_two]
      simp only [MathlibExt.Biology.Biophysics.MembraneCable.nernstPotential]
      rw [ab_factor_anion p.R p.T p.F (p.bath 2) (denominator p 0)
        (denominator p 1) hb2 hDA0 hDB0, mul_zero]
  · change ionFlux p (eqState p) i 2 = 0
    fin_cases i
    · change ionFlux p (eqState p) 0 2 = 0
      rw [ionFlux_k2 p (eqState p) 0, eqState_potential p 1, eqState_conc0 p 1,
        ionValence_zero]
      simp only [MathlibExt.Biology.Biophysics.MembraneCable.nernstPotential]
      rw [bath_factor_cation p.R p.T p.F (p.bath 0) (p.bath 2) (denominator p 1)
        hb0 hb2 hDB0, mul_zero]
    · change ionFlux p (eqState p) 1 2 = 0
      rw [ionFlux_k2 p (eqState p) 1, eqState_potential p 1, eqState_conc1 p 1,
        ionValence_one]
      simp only [MathlibExt.Biology.Biophysics.MembraneCable.nernstPotential]
      rw [bath_factor_cation p.R p.T p.F (p.bath 1) (p.bath 2) (denominator p 1)
        hb1 hb2 hDB0, mul_zero]
    · change ionFlux p (eqState p) 2 2 = 0
      rw [ionFlux_k2 p (eqState p) 2, eqState_potential p 1, eqState_conc2 p 1,
        ionValence_two]
      simp only [MathlibExt.Biology.Biophysics.MembraneCable.nernstPotential]
      rw [bath_factor_anion p.R p.T p.F (p.bath 2) (denominator p 1) hb2 hDB0,
        mul_zero]

/-- For positive bath concentrations and `Y`, with `O_e = ∑ᵢ [i]_e + Y` and `X_j > 0`,
each compartment has bath osmolarity at the equilibrium state. -/
private theorem osm_eq (p : Parameters) (hBath : ∀ i, 0 < p.bath i) (hY : 0 < p.Y)
    (hOsmolarity : p.O = (∑ i, p.bath i) + p.Y) (hX : ∀ j, 0 < p.X j)
    (j : Fin 2) : osmolarity p (eqState p) j = p.O := by
  have hD0 : denominator p j ≠ 0 :=
    ne_of_gt (denominator_pos p hBath hY hOsmolarity j)
  have hXw : p.X j / (p.X j / xi p j) = xi p j := div_div_cancel₀ (hX j).ne'
  have hb := ion_balance p hBath hY hOsmolarity j hD0
  have hD : denominator p j = p.O + (p.z j - 1) * xi p j := rfl
  rw [hD] at hb
  simp only [osmolarity, Fin.sum_univ_three, eqState_conc0 p j, eqState_conc1 p j,
    eqState_conc2 p j, eqState_volume p j, hXw, hD]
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
  refine ⟨hCO, fun j => xi_pos p hBath hY hOsmolarity j, eqState p, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro j
        rw [eqState_volume p j]
        exact div_pos (hX j) (xi_pos p hBath hY hOsmolarity j)
      · intro j i
        fin_cases i
        · change 0 < concentration (eqState p) j 0
          rw [eqState_conc0 p j]
          exact div_pos (mul_pos (mul_pos two_pos (hBath 0)) (hBath 2))
            (denominator_pos p hBath hY hOsmolarity j)
        · change 0 < concentration (eqState p) j 1
          rw [eqState_conc1 p j]
          exact div_pos (mul_pos (mul_pos two_pos (hBath 1)) (hBath 2))
            (denominator_pos p hBath hY hOsmolarity j)
        · change 0 < concentration (eqState p) j 2
          rw [eqState_conc2 p j]
          exact div_pos (denominator_pos p hBath hY hOsmolarity j) two_pos
      · intro j
        have hD0 : denominator p j ≠ 0 :=
          ne_of_gt (denominator_pos p hBath hY hOsmolarity j)
        have hXw : p.X j / (p.X j / xi p j) = xi p j := div_div_cancel₀ (hX j).ne'
        have hb := ion_balance p hBath hY hOsmolarity j hD0
        simp only [Fin.sum_univ_three, ionValence_zero, ionValence_one,
          ionValence_two, eqState_conc0 p j, eqState_conc1 p j, eqState_conc2 p j,
          eqState_volume p j, hXw]
        linear_combination hb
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
    have hXw : p.X j / (p.X j / xi p j) = xi p j := div_div_cancel₀ (hX j).ne'
    refine ⟨denominator_pos p hBath hY hOsmolarity j, ?_, eqState_conc2 p j,
      eqState_conc0 p j, eqState_conc1 p j, eqState_volume p j,
      eqState_potential p j⟩
    rw [eqState_volume p j]
    exact hXw

end WantedExt.Biology.PassiveDonnanEquilibriumWanted
