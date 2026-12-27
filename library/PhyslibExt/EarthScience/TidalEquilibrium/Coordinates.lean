/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.EarthScience.TidalEquilibrium.Motion
public import PhyslibExt.EarthScience.TidalEquilibrium.Reduced
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Coordinates on a level set of angular momentum

The orbital vector, spin difference and eccentricity determine the whole state.

## i. Overview

A fixed total angular momentum determines the weighted sum of the two spins
once the orbital vector is given. At fixed eccentricity its length determines
the semi-major axis. Its direction is the unit normal. These formulas are
differentiable at all admissible states, including circular orbits.

## ii. Key results

`coordinates` and `recover` are inverse on the admissible level set.
Both maps are differentiable at the points used in the variational argument.

## iii. Table of contents

- A. Coordinate maps
- B. Admissible states
- C. Inverse laws
- D. Differentiability

## iv. References

- [P. Hut, *Stability of Tidal Equilibrium* (p. 167, (2.1)–(2.2))][hut1980tidal]
  gives the conserved vector and orbital momentum. The change of coordinates
  here follows by solving for the spins and the orbital elements.
-/

namespace PhyslibExt.EarthScience.TidalEquilibrium

open Matrix

noncomputable section

/-! ## A. Coordinate maps -/

/-- Extract the orbital vector, spin difference and eccentricity. -/
@[expose] public def coordinates (G m₁ m₂ : ℝ) (x : TidalState) : OrbitCoord :=
  (orbitalScale G m₁ m₂ x • x.2.2.1, x.1 - x.2.1, x.2.2.2.2)

/-- Reconstruct a physical state at total angular momentum `L`. -/
@[expose] public def recover (G m₁ m₂ C₁ C₂ : ℝ) (L : Fin 3 → ℝ) (z : OrbitCoord) :
    TidalState :=
  ((C₁ + C₂)⁻¹ • (L - z.1 + C₂ • z.2.1),
   (C₁ + C₂)⁻¹ • (L - z.1 - C₁ • z.2.1),
   (Real.sqrt (z.1 ⬝ᵥ z.1))⁻¹ • z.1,
   (z.1 ⬝ᵥ z.1) / ((m₁ * m₂ / (m₁ + m₂)) ^ 2 * (G * (m₁ + m₂)) * (1 - z.2.2 ^ 2)),
   z.2.2)

variable {G m₁ m₂ C₁ C₂ : ℝ} {L : Fin 3 → ℝ} {x : TidalState} {z : OrbitCoord}

/-! ## B. Admissible states -/

/-- For positive masses and gravitational constant, every admissible state has
positive orbital angular momentum magnitude. -/
public lemma orbitalScale_pos (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hx : TidalAdmissible x) : 0 < orbitalScale G m₁ m₂ x := by
  have ha := hx.1
  have he := sub_pos.mpr hx.2.1
  unfold orbitalScale
  positivity

/-- For positive masses and gravitational constant and an admissible state, the
squared orbital angular momentum is μ² GM a (1 − e²), where μ is the reduced mass. -/
public lemma orbitalScale_sq (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hx : TidalAdmissible x) :
    orbitalScale G m₁ m₂ x ^ 2 =
      (m₁ * m₂ / (m₁ + m₂)) ^ 2 * (G * (m₁ + m₂) * x.2.2.2.1 * (1 - x.2.2.2.2 ^ 2)) := by
  have ha := hx.1
  have he := sub_pos.mpr hx.2.1
  rw [orbitalScale, mul_pow, Real.sq_sqrt (by positivity)]

/-- For an admissible state, the squared length of the orbital vector is the square
of the orbital scale because the orbit normal is a unit vector. -/
public lemma coordinates_sq (G m₁ m₂ : ℝ) (hx : TidalAdmissible x) :
    (coordinates G m₁ m₂ x).1 ⬝ᵥ (coordinates G m₁ m₂ x).1 =
      orbitalScale G m₁ m₂ x ^ 2 := by
  simp only [coordinates, smul_dotProduct, dotProduct_smul, hx.2.2, smul_eq_mul, mul_one, sq]

/-- For positive masses and gravitational constant, every admissible state maps to
valid coordinates. -/
public lemma coordinates_valid (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hx : TidalAdmissible x) : (coordinates G m₁ m₂ x).Valid := by
  refine ⟨?_, hx.2.1⟩
  rw [coordinates_sq G m₁ m₂ hx]
  exact pow_pos (orbitalScale_pos hG hm₁ hm₂ hx) 2

/-- For positive masses and gravitational constant, reconstructing any valid
coordinates gives an admissible state for every choice of moments and total momentum. -/
public lemma recover_admissible (C₁ C₂ : ℝ) (L : Fin 3 → ℝ)
    (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hz : z.Valid) :
    TidalAdmissible (recover G m₁ m₂ C₁ C₂ L z) := by
  have hr := hz.1
  have he := sub_pos.mpr hz.2
  have hs := Real.sqrt_pos.mpr hr
  refine ⟨?_, hz.2, ?_⟩
  · simp only [recover]
    positivity
  · simp only [recover, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp
    exact (Real.sq_sqrt hr.le).symm

/-! ## C. Inverse laws -/

private lemma recover_scale (C₁ C₂ : ℝ) (L : Fin 3 → ℝ)
    (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hz : z.Valid) :
    orbitalScale G m₁ m₂ (recover G m₁ m₂ C₁ C₂ L z) = Real.sqrt (z.1 ⬝ᵥ z.1) := by
  have ha := recover_admissible C₁ C₂ L hG hm₁ hm₂ hz
  rw [← Real.sqrt_sq (orbitalScale_pos hG hm₁ hm₂ ha).le, orbitalScale_sq hG hm₁ hm₂ ha]
  congr 1
  have he := sub_pos.mpr hz.2
  simp only [recover]
  field_simp

/-- For positive masses, gravitational constant and sum of moments, the state
reconstructed from valid coordinates has the prescribed total angular momentum. -/
public lemma recover_momentum (G m₁ m₂ : ℝ) (L : Fin 3 → ℝ)
    (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hC : 0 < C₁ + C₂) (hz : z.Valid) :
    tidalAngMom G m₁ m₂ C₁ C₂ (recover G m₁ m₂ C₁ C₂ L z) = L := by
  let y := recover G m₁ m₂ C₁ C₂ L z
  change C₁ • y.1 + C₂ • y.2.1 + orbitalScale G m₁ m₂ y • y.2.2.1 = L
  rw [recover_scale C₁ C₂ L hG hm₁ hm₂ hz]
  have hs := Real.sqrt_pos.mpr hz.1
  funext i
  simp only [y, recover, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- For positive masses, gravitational constant and sum of moments, extracting
coordinates after reconstruction returns the original valid coordinates. -/
public lemma coordinates_recover (L : Fin 3 → ℝ)
    (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hC : 0 < C₁ + C₂) (hz : z.Valid) :
    coordinates G m₁ m₂ (recover G m₁ m₂ C₁ C₂ L z) = z := by
  rw [coordinates, recover_scale C₁ C₂ L hG hm₁ hm₂ hz]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change Real.sqrt (z.1 ⬝ᵥ z.1) • ((Real.sqrt (z.1 ⬝ᵥ z.1))⁻¹ • z.1) = z.1
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hz.1).ne', one_smul]
  · funext i
    simp only [recover, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- For positive masses, gravitational constant and sum of moments, reconstructing
an admissible state from its coordinates and total momentum returns that state. -/
public lemma recover_coordinates (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hC : 0 < C₁ + C₂) (hx : TidalAdmissible x) (hxL : tidalAngMom G m₁ m₂ C₁ C₂ x = L) :
    recover G m₁ m₂ C₁ C₂ L (coordinates G m₁ m₂ x) = x := by
  subst L
  rw [recover, coordinates_sq G m₁ m₂ hx, Real.sqrt_sq (orbitalScale_pos hG hm₁ hm₂ hx).le]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)))
  · funext i
    simp only [coordinates, tidalAngMom, orbitalScale, add_sub_cancel_right,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring
  · funext i
    simp only [coordinates, tidalAngMom, orbitalScale, add_sub_cancel_right,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring
  · exact inv_smul_smul₀ (orbitalScale_pos hG hm₁ hm₂ hx).ne' _
  · have he := sub_pos.mpr hx.2.1
    simp only [orbitalScale_sq hG hm₁ hm₂ hx, coordinates]
    field_simp

/-! ## D. Differentiability -/

/-- For positive masses and gravitational constant, orbital coordinates are
differentiable at every admissible state. -/
public lemma coordinates_differentiableAt (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hx : TidalAdmissible x) : DifferentiableAt ℝ (coordinates G m₁ m₂) x := by
  have ha := hx.1
  have he := sub_pos.mpr hx.2.1
  unfold coordinates orbitalScale
  fun_prop (disch := positivity)

/-- For positive masses and gravitational constant, reconstruction is differentiable
at every valid coordinate triple, for any moments and prescribed total momentum. -/
public lemma recover_differentiableAt (C₁ C₂ : ℝ) (L : Fin 3 → ℝ)
    (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hz : z.Valid) :
    DifferentiableAt ℝ (recover G m₁ m₂ C₁ C₂ L) z := by
  have hr := hz.1
  have he := sub_pos.mpr hz.2
  have hd : DifferentiableAt ℝ (fun y : OrbitCoord => y.1 ⬝ᵥ y.1) z := by
    unfold dotProduct
    fun_prop
  unfold recover
  fun_prop (disch := positivity)

end

end PhyslibExt.EarthScience.TidalEquilibrium
