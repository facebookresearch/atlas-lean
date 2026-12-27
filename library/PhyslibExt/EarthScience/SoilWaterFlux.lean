/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linearized CLM5 soil water flux on admissible inputs

An internal flux depends on the liquid fractions at the two adjacent soil nodes.

## i. Overview

In a column of `n + 2` active layers, interface `i : Fin (n + 1)` separates
`i.castSucc` above from `i.succ` below. Depth increases downwards in mm.
Flux is positive upwards in mm/s. Equal matric potentials therefore give
downward flow under gravity. Porosity, ice, saturated conductivity, saturated
matric potential and the soil exponent stay fixed as liquid content varies.

The initial state obeys both bounds in (7.53). Trial liquid fractions in
the derivative enter the raw power laws, with no clipping. This gives a
two-sided derivative even at the bounds. It assigns no physical meaning
to out-of-range trials.

## ii. Key results

* `linearizedFlux` is the prescribed affine approximation at one interface.
* `hasDerivAt_flux` identifies the two coefficients by a directional derivative.
* `shallowSlope_lt_deepSlope` compares the responses to equal increments at either node.

## iii. Table of contents

* A. Geometry and admissible initial data
* B. Hydraulic laws and linearized flux
* C. Directional derivative
* D. Ordering of the two responses

## iv. References

* [D. Lawrence et al., *Technical Description of version 5.0 of the Community Land Model (CLM)*
  (NCAR, 2018, PDF dated 23 March 2020, §2.2.1, pp. 17–18, Table 2.3, §§7.3–7.3.2,
  pp. 82–88, (7.41)–(7.53), (7.55)–(7.61), (7.63)–(7.66), Fig. 7.2, (7.71)–(7.72), (7.78)–(7.88),
  and §7.5, p. 90, after (7.110))][lawrence2018clm5].
-/

namespace PhyslibExt.EarthScience.SoilWaterFlux

noncomputable section

/-! ## A. Geometry and admissible initial data -/

/-- A column with at least two layers. Layer indices start at zero. The node inequalities
force each boundary to be deeper than the preceding one. Porosity and the hydraulic
parameters are inputs. The saturated potential is restricted to the negative sign of
the mineral-soil law. Liquid and ice together fit in the pores.

Source: [D. Lawrence et al., *Technical Description of version 5.0 of the Community
Land Model (CLM)* (§2.2.1, Table 2.3, pp. 17–18, §7.3.1, pp. 83–84, (7.47)–(7.53),
(7.55)–(7.61), (7.63), §7.3.2, pp. 85–86, (7.64)–(7.66), Fig. 7.2, and §7.5, p. 90,
after (7.110))][lawrence2018clm5]. -/
public structure Column (n : ℕ) where
  /-- Depths of the surface, interfaces and base in mm. -/
  boundary : Fin (n + 3) → ℝ
  /-- Depths of the layer nodes in mm. -/
  node : Fin (n + 2) → ℝ
  /-- Pore fraction of the layer volume. -/
  porosity : Fin (n + 2) → ℝ
  /-- Initial liquid fraction of the layer volume. -/
  liquid : Fin (n + 2) → ℝ
  /-- Ice fraction of the layer volume. -/
  ice : Fin (n + 2) → ℝ
  /-- Soil exponent at each node. -/
  exponent : Fin (n + 2) → ℝ
  /-- Matric potential at saturation in mm. -/
  satPotential : Fin (n + 2) → ℝ
  /-- Saturated conductivity of each internal interface in mm/s. -/
  satConductivity : Fin (n + 1) → ℝ
  /-- Depth is measured from the surface. -/
  surface : boundary 0 = 0
  /-- Each node lies strictly inside its layer. -/
  inside : ∀ j, boundary j.castSucc < node j ∧ node j < boundary j.succ
  /-- Every layer has pore space. -/
  pores : ∀ j, 0 < porosity j ∧ porosity j ≤ 1
  /-- Ice occupies nonnegative volume. -/
  ice_nonneg : ∀ j, 0 ≤ ice j
  /-- Liquid fits in the space left by ice. -/
  storage : ∀ j, 0 ≤ liquid j ∧ liquid j ≤ porosity j - ice j
  /-- The soil exponent is strictly positive. -/
  exponent_pos : ∀ j, 0 < exponent j
  /-- The potential at saturation is strictly negative. -/
  potential_neg : ∀ j, satPotential j < 0
  /-- Every saturated interface conducts. -/
  sat_pos : ∀ i, 0 < satConductivity i
  /-- The initial moisture ratios already lie in the prescribed interval. -/
  saturation : ∀ j, 1 / 100 ≤ liquid j / porosity j ∧ liquid j / porosity j ≤ 1
  /-- The initial matric potentials already meet the lower bound in mm. -/
  potential_bound : ∀ j, -(10 ^ 8) ≤ satPotential j * (liquid j / porosity j) ^ (-exponent j)

variable {n : ℕ} (c : Column n) (i : Fin (n + 1)) (j : Fin (n + 2))

/-- Layer thickness in mm. -/
@[expose] public def thickness : ℝ :=
  c.boundary j.succ - c.boundary j.castSucc

/-- Node separation in mm across the internal boundary. -/
@[expose] public def spacing : ℝ :=
  c.node i.succ - c.node i.castSucc

/-- Every layer has positive thickness. -/
public lemma thickness_pos : 0 < thickness c j :=
  sub_pos.mpr ((c.inside j).1.trans (c.inside j).2)

/-- The common boundary separates the two nodes strictly. -/
public lemma spacing_pos : 0 < spacing c i :=
  sub_pos.mpr ((c.inside i.castSucc).2.trans (c.inside i.succ).1)

private lemma saturation_pos : 0 < c.liquid j / c.porosity j :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 100) (c.saturation j).1

private lemma liquid_pos : 0 < c.liquid j := by
  simpa only [zero_mul] using (lt_div_iff₀ (c.pores j).1).mp (saturation_pos c j)

/-! ## B. Hydraulic laws and linearized flux -/

/-- Matric potential in mm at trial liquid content `a`, using the unclipped power law.

Source: [D. Lawrence et al., *Technical Description of version 5.0 of the Community
Land Model (CLM)* (§7.3.1, p. 84, (7.53))][lawrence2018clm5]. -/
@[expose] public def potential (a : ℝ) : ℝ :=
  c.satPotential j * (a / c.porosity j) ^ (-c.exponent j)

/-- Arithmetic mean of the two porosities. -/
@[expose] public def meanPorosity : ℝ :=
  (c.porosity i.castSucc + c.porosity i.succ) / 2

/-- Pore occupancy by ice, a ratio of means. -/
@[expose] public def iceFraction : ℝ :=
  ((c.ice i.castSucc + c.ice i.succ) / 2) / meanPorosity c i

/-- Moisture ratio for trial liquid contents `a` above and `b` below the interface. -/
@[expose] public def ratio (a b : ℝ) : ℝ :=
  ((a + b) / 2) / meanPorosity c i

/-- Interfacial conductivity in mm/s. The exponent uses the shallower layer's parameter.

Source: [D. Lawrence et al., *Technical Description of version 5.0 of the Community
Land Model (CLM)* (§7.3.1, p. 83, (7.47)–(7.48), and §7.3.2, p. 88,
(7.87)–(7.88))][lawrence2018clm5]. -/
@[expose] public def conductivity (a b : ℝ) : ℝ :=
  10 ^ (-6 * iceFraction c i) * c.satConductivity i *
    ratio c i a b ^ (2 * c.exponent i.castSucc + 3)

/-- Hydraulic head gradient for the two trial contents, including gravity. -/
@[expose] public def gradient (a b : ℝ) : ℝ :=
  (potential c i.castSucc a - potential c i.succ b + spacing c i) / spacing c i

/-- Upward Darcy flux in mm/s from the unclipped trial laws.

Source: [D. Lawrence et al., *Technical Description of version 5.0 of the Community
Land Model (CLM)* (§7.3, pp. 82–83, (7.41)–(7.45), and §7.3.2, p. 87,
(7.78)–(7.79))][lawrence2018clm5]. -/
@[expose] public def flux (a b : ℝ) : ℝ :=
  -conductivity c i a b * gradient c i a b

/-- Initial potential slope `P` with respect to local liquid content. -/
@[expose] public def potentialSlope : ℝ :=
  -c.exponent j * potential c j (c.liquid j) / c.liquid j

/-- Initial conductivity slope `D` with respect to either neighboring liquid content. -/
@[expose] public def conductivitySlope : ℝ :=
  (2 * c.exponent i.castSucc + 3) * 10 ^ (-6 * iceFraction c i) * c.satConductivity i *
    ratio c i (c.liquid i.castSucc) (c.liquid i.succ) ^ (2 * c.exponent i.castSucc + 2) /
    (2 * meanPorosity c i)

/-- Coefficient `L` of a liquid increment in the shallower layer. -/
@[expose] public def shallowSlope : ℝ :=
  -(conductivity c i (c.liquid i.castSucc) (c.liquid i.succ) / spacing c i) *
    potentialSlope c i.castSucc -
    conductivitySlope c i * gradient c i (c.liquid i.castSucc) (c.liquid i.succ)

/-- Coefficient `U` of a liquid increment in the deeper layer. -/
@[expose] public def deepSlope : ℝ :=
  conductivity c i (c.liquid i.castSucc) (c.liquid i.succ) / spacing c i *
    potentialSlope c i.succ -
    conductivitySlope c i * gradient c i (c.liquid i.castSucc) (c.liquid i.succ)

/-- **Linearized CLM5 soil water flux on admissible inputs.** In a `Column` of
`n + 2` layers, let `x, y` be arbitrary real liquid increments at the shallow and deep
nodes of interface `i`. Downward depths in mm give spacing `d > 0`. The initial liquid
and ice fractions fit in the pores. For porosity `0 < φ ≤ 1`, exponent `B > 0` and
saturation potential `ψₛ < 0`, each layer has `1/100 ≤ θ/φ ≤ 1` and
`ψ = ψₛ (θ/φ)^(-B) ≥ -10⁸` mm.

Use ratios of arithmetic means for moisture `R` and ice occupancy `F`, and the
shallower exponent for `K = 10^(-6F) Kₛ R^(2B+3)` with `Kₛ > 0`. Write
`G = (ψ₁ - ψ₂ + d)/d`, `P = -Bψ/θ` at each node and
`D = (2B+3) 10^(-6F) Kₛ R^(2B+2)/(2 φ̄)`. The upward flux in mm/s is
`-K G + (-(K/d) P₁ - D G) x + ((K/d) P₂ - D G) y`. The same slopes apply
at equality in the initial bounds, without differentiating any clipping operation.

Source: [D. Lawrence et al., *Technical Description of version 5.0 of the Community
Land Model (CLM)* (§§7.3–7.3.2, pp. 82–88, (7.41), (7.47)–(7.48), (7.53), (7.55),
(7.64)–(7.66), (7.71)–(7.72), (7.78)–(7.88), and §7.5, p. 90, after (7.110))][lawrence2018clm5]. -/
@[expose] public def linearizedFlux (x y : ℝ) : ℝ :=
  flux c i (c.liquid i.castSucc) (c.liquid i.succ) + shallowSlope c i * x + deepSlope c i * y

/-! ## C. Directional derivative -/

private lemma ratio_pos : 0 < ratio c i (c.liquid i.castSucc) (c.liquid i.succ) :=
  div_pos (half_pos (add_pos (liquid_pos c _) (liquid_pos c _)))
    (half_pos (add_pos (c.pores _).1 (c.pores _).1))

private lemma hasDerivAt_trial (a x : ℝ) : HasDerivAt (fun t : ℝ => a + t * x) x 0 := by
  simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const x).const_add a

private lemma hasDerivAt_potential (x : ℝ) :
    HasDerivAt (fun t => potential c j (c.liquid j + t * x)) (potentialSlope c j * x) 0 := by
  have h := (hasDerivAt_trial (c.liquid j) x).div_const (c.porosity j)
  have hpow := h.rpow_const (p := -c.exponent j)
    (Or.inl (by simpa only [zero_mul, add_zero] using (saturation_pos c j).ne'))
  have hd := hpow.const_mul (c.satPotential j)
  simp only [zero_mul, add_zero, Real.rpow_sub_one (saturation_pos c j).ne'] at hd
  unfold potentialSlope potential
  convert hd using 1
  have hp := (c.pores j).1.ne'
  have hl := (liquid_pos c j).ne'
  field_simp

private lemma hasDerivAt_conductivity (x y : ℝ) :
    HasDerivAt (fun t => conductivity c i (c.liquid i.castSucc + t * x)
      (c.liquid i.succ + t * y)) (conductivitySlope c i * (x + y)) 0 := by
  have hr := (((hasDerivAt_trial (c.liquid i.castSucc) x).add
    (hasDerivAt_trial (c.liquid i.succ) y)).div_const 2).div_const (meanPorosity c i)
  have hpow := hr.rpow_const (p := 2 * c.exponent i.castSucc + 3)
    (Or.inl (by
      simpa only [Pi.add_apply, zero_mul, add_zero, ratio] using (ratio_pos c i).ne'))
  have hd := hpow.const_mul (10 ^ (-6 * iceFraction c i) * c.satConductivity i)
  rw [show 2 * c.exponent i.castSucc + 3 - 1 = 2 * c.exponent i.castSucc + 2 by ring] at hd
  simp only [Pi.add_apply, zero_mul, add_zero] at hd
  unfold conductivitySlope conductivity ratio
  convert hd using 1
  ring

/-- The raw flux has the prescribed directional derivative along any pair of real
liquid increments. Only the initial column must be admissible. -/
public lemma hasDerivAt_flux (x y : ℝ) :
    HasDerivAt (fun t => flux c i (c.liquid i.castSucc + t * x) (c.liquid i.succ + t * y))
      (shallowSlope c i * x + deepSlope c i * y) 0 := by
  have hg := (((hasDerivAt_potential c i.castSucc x).sub
    (hasDerivAt_potential c i.succ y)).add_const (spacing c i)).div_const (spacing c i)
  have hd := (hasDerivAt_conductivity c i x y).neg.mul hg
  simp only [Pi.neg_apply, Pi.sub_apply, zero_mul, add_zero] at hd
  unfold flux shallowSlope deepSlope gradient
  convert hd using 1
  ring

/-- The affine law equals the initial flux plus the derivative along the increment. -/
public lemma linearizedFlux_eq (x y : ℝ) :
    linearizedFlux c i x y = flux c i (c.liquid i.castSucc) (c.liquid i.succ) +
      deriv (fun t => flux c i (c.liquid i.castSucc + t * x) (c.liquid i.succ + t * y)) 0 := by
  rw [(hasDerivAt_flux c i x y).deriv, linearizedFlux, add_assoc]

/-! ## D. Ordering of the two responses -/

/-- At the initial state both the conductivity prefactor and the moisture ratio are positive. -/
public lemma conductivity_pos :
    0 < conductivity c i (c.liquid i.castSucc) (c.liquid i.succ) :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (c.sat_pos i))
    (Real.rpow_pos_of_pos (ratio_pos c i) _)

/-- The raw matric potential has positive slope at each admissible initial content. -/
public lemma potentialSlope_pos : 0 < potentialSlope c j := by
  have hψ : potential c j (c.liquid j) < 0 :=
    mul_neg_of_neg_of_pos (c.potential_neg j) (Real.rpow_pos_of_pos (saturation_pos c j) _)
  exact div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr (c.exponent_pos j)) hψ) (liquid_pos c j)

/-- The deeper coefficient is strictly larger. The conductivity terms cancel in the
difference, and both potential slopes are positive, regardless of the initial gradient. -/
public lemma shallowSlope_lt_deepSlope : shallowSlope c i < deepSlope c i := by
  have hk := div_pos (conductivity_pos c i) (spacing_pos c i)
  unfold shallowSlope deepSlope
  exact (sub_lt_sub_iff_right _).mpr (lt_trans
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk) (potentialSlope_pos c i.castSucc))
    (mul_pos hk (potentialSlope_pos c i.succ)))

end

end PhyslibExt.EarthScience.SoilWaterFlux
