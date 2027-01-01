/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import MathlibExt.Analysis.Integration.LeibnizRectangle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Bjerknes's circulation theorem

## i. Overview

A material circuit moves with the fluid. Its circulation can change even when the body force
has a global potential: the pressure gradient is weighted by the reciprocal of the local
density, which need not be a function of pressure.

## ii. Key results

`Circulation.result` gives the rate of change of circulation around a piecewise `C¹` loop.

## iii. Table of contents

- A. A material circuit in an inviscid fluid
- B. The circulation balance on a single piece
- C. The closed circuit

## iv. References

- [H. Lamb, *Hydrodynamics* (6th ed., Arts. 5, 6, 32, 33 and 166a)][lamb1932hydrodynamics]
  (not read; unverified).
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace Circulation

/-! ## A. A material circuit in an inviscid fluid -/

/-- Three-dimensional Euclidean space in an inertial frame. -/
abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Time and spatial position, in that order. -/
abbrev S := ℝ × V

/-- A scalar field on space-time. -/
abbrev Field := S → ℝ

/-- A vector depending on time and then on the material label. -/
abbrev Path := ℝ → ℝ → V

/-- The space-time point occupied by label `s` at time `t`. -/
def point (x : Path) (t s : ℝ) : S := (t, x t s)

/-- Circulation integrand: velocity paired with the oriented tangent `v`. -/
def flux (u : S → V) (x v : Path) (t s : ℝ) : ℝ := ⟪u (point x t s), v t s⟫_ℝ

/-- Pressure differential along the tangent divided by density, without the force sign. -/
def work (ρ p : Field) (x v : Path) (t s : ℝ) : ℝ :=
  (ρ (point x t s))⁻¹ * fderiv ℝ p (point x t s) (0, v t s)

/-- Euler's momentum equation in `D`, tested against every spatial vector `d`.
The direction `(1, u)` gives the material derivative and `(0, d)` holds time fixed. -/
def law (D : Set S) (u : S → V) (ρ p φ : Field) : Prop :=
  ∀ z ∈ D, ∀ d : V, ⟪fderiv ℝ u z (1, u z), d⟫_ℝ =
    -fderiv ℝ φ z (0, d) - (ρ z)⁻¹ * fderiv ℝ p z (0, d)

/-- Material motion on one closed label interval. The tangent `v` and its time derivative `w`
are specific to this piece. Label derivatives at the two endpoints are one-sided. -/
structure Piece (a b : ℝ) (I : Set ℝ) (u : S → V) (x v w : Path) : Prop where
  /-- Position is jointly continuous in time and label. -/
  cx : ContinuousOn (Function.uncurry x) (I ×ˢ uIcc a b)
  /-- The tangent is jointly continuous up to the endpoints. -/
  cv : ContinuousOn (Function.uncurry v) (I ×ˢ uIcc a b)
  /-- The rate of change of the tangent is jointly continuous as well. -/
  cw : ContinuousOn (Function.uncurry w) (I ×ˢ uIcc a b)
  /-- The tangent differentiates position with respect to the label. -/
  label : ∀ t ∈ I, ∀ s ∈ uIcc a b, HasDerivWithinAt (x t) (v t s) (uIcc a b) s
  /-- Each particle follows the velocity field. -/
  move : ∀ t ∈ I, ∀ s ∈ uIcc a b, HasDerivAt (fun r => x r s) (u (point x t s)) t
  /-- The time derivative of the tangent is `w`. -/
  tangent : ∀ t ∈ I, ∀ s ∈ uIcc a b, HasDerivAt (fun r => v r s) (w t s) t
  /-- The same `w` differentiates velocity along the piece. -/
  mixed : ∀ t ∈ I, ∀ s ∈ uIcc a b,
    HasDerivWithinAt (fun y => u (point x t y)) (w t s) (uIcc a b) s

/-! ## B. The circulation balance on a single piece -/

/-- Kinetic energy per unit mass minus the body-force potential on the circuit. -/
private def potential (u : S → V) (φ : Field) (x : Path) (t s : ℝ) : ℝ :=
  ‖u (point x t s)‖ ^ 2 / 2 - φ (point x t s)

variable {I : Set ℝ} {U : Set V} {u : S → V} {ρ p φ : Field} {x : Path}

private lemma arc (hI : IsOpen I) (hU : IsOpen U)
    (hu : ContDiffOn ℝ 1 u (I ×ˢ U)) (hρ : ContDiffOn ℝ 1 ρ (I ×ˢ U))
    (hp : ContDiffOn ℝ 1 p (I ×ˢ U)) (hφ : ContDiffOn ℝ 1 φ (I ×ˢ U))
    (pos : ∀ z ∈ I ×ˢ U, 0 < ρ z) (eq : law (I ×ˢ U) u ρ p φ)
    {a b : ℝ} (hab : a ≤ b) {v w : Path} (h : Piece a b I u x v w)
    (m : ∀ t ∈ I, ∀ s ∈ uIcc a b, x t s ∈ U) (t : ℝ) (ht : t ∈ I) :
    HasDerivAt (fun r => ∫ s in a..b, flux u x v r s)
      (potential u φ x t b - potential u φ x t a - ∫ s in a..b, work ρ p x v t s) t := by
  let J := I ×ˢ uIcc a b
  let Z := Function.uncurry (point x)
  have cz : ContinuousOn Z J := continuousOn_fst.prodMk h.cx
  have maps : MapsTo Z J (I ×ˢ U) := fun _ hz => ⟨hz.1, m _ hz.1 _ hz.2⟩
  have cu := hu.continuousOn.comp cz maps
  have cp := (hp.continuousOn_fderiv_of_isOpen (hI.prod hU) le_rfl).comp cz maps
  have cφ := (hφ.continuousOn_fderiv_of_isOpen (hI.prod hU) le_rfl).comp cz maps
  have cv : ContinuousOn (fun z => ((0 : ℝ), Function.uncurry v z)) J :=
    continuousOn_const.prodMk h.cv
  let L (r s : ℝ) := ⟪u (point x r s), w r s⟫_ℝ - fderiv ℝ φ (point x r s) (0, v r s)
  let W := work ρ p x v
  have cl : ContinuousOn (Function.uncurry L) J := (cu.inner h.cw).sub (cφ.clm_apply cv)
  have cw : ContinuousOn (Function.uncurry W) J :=
    ((hρ.continuousOn.comp cz maps).inv₀ fun _ hz => (pos _ (maps hz)).ne').mul (cp.clm_apply cv)
  -- Time differentiation contributes both the acceleration and the change of tangent.
  have d : HasDerivAt (fun r => ∫ s in a..b, flux u x v r s) (∫ s in a..b, L t s - W t s) t := by
    obtain ⟨l, r, ht', hn, sub⟩ := exists_Icc_mem_subset_of_mem_nhds (hI.mem_nhds ht)
    have swap : MapsTo Prod.swap (Icc a b ×ˢ Icc l r) J :=
      fun _ hz => ⟨sub hz.2, (uIcc_of_le hab).symm ▸ hz.1⟩
    have flip {f : ℝ → ℝ → ℝ} (cf : ContinuousOn (Function.uncurry f) J) :
        ContinuousOn (Function.uncurry (fun s y => f y s)) (Icc a b ×ˢ Icc l r) :=
      cf.comp continuous_swap.continuousOn swap
    have cflux := flip (f := flux u x v) (cu.inner h.cv)
    have crate := flip (f := fun y s => L y s - W y s) (cl.sub cw)
    refine (intervalIntegral.hasDerivWithinAt_integral_on_rectangle hab
      cflux crate ?_ ht').hasDerivAt hn
    intro s hs y hy
    have hyI := sub hy
    have hs' : s ∈ uIcc a b := by rwa [uIcc_of_le hab]
    have mem : point x y s ∈ I ×ˢ U := ⟨hyI, m _ hyI _ hs'⟩
    have du := (hu.contDiffAt ((hI.prod hU).mem_nhds mem)).differentiableAt one_ne_zero
    have dz : HasDerivAt (fun t => point x t s) (1, u (point x y s)) y :=
      (hasDerivAt_id' y).prodMk (h.move y hyI s hs')
    apply HasDerivAt.hasDerivWithinAt
    apply ((du.hasFDerivAt.comp_hasDerivAt y dz).inner ℝ (h.tangent y hyI s hs')).congr_deriv
    rw [eq _ mem]
    unfold L W work
    simp only [Function.comp_apply]
    ring
  have sec : ContinuousOn (fun s => (t, s)) (uIcc a b) := continuousOn_const.prodMk continuousOn_id
  have inc : MapsTo (fun s => (t, s)) (uIcc a b) J := fun _ hs => ⟨ht, hs⟩
  have li : IntervalIntegrable (L t) volume a b := (cl.comp sec inc).intervalIntegrable
  have wi : IntervalIntegrable (W t) volume a b := (cw.comp sec inc).intervalIntegrable
  -- Integrate L as a label derivative, leaving the density inside the pressure integral.
  have dl (s : ℝ) (hs : s ∈ uIcc a b) :
      HasDerivWithinAt (potential u φ x t) (L t s) (uIcc a b) s := by
    have mem : point x t s ∈ I ×ˢ U := ⟨ht, m _ ht _ hs⟩
    have dφ := (hφ.contDiffAt ((hI.prod hU).mem_nhds mem)).differentiableAt one_ne_zero
    have dz : HasDerivWithinAt (point x t) (0, v t s) (uIcc a b) s :=
      (hasDerivWithinAt_const s _ t).prodMk (h.label t ht s hs)
    apply (((h.mixed t ht s hs).norm_sq.div_const 2).sub
      (dφ.hasFDerivAt.comp_hasDerivWithinAt s dz)).congr_deriv
    unfold L
    ring
  have endpoints : (∫ s in a..b, L t s) = potential u φ x t b - potential u φ x t a := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (fun s hs => (dl s hs).continuousWithinAt) _ li
    intro s hs
    exact ((dl s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt
  rw [intervalIntegral.integral_sub li wi, endpoints] at d
  exact d

/-! ## C. The closed circuit -/

/-- Sum of the oriented integrals of the piecewise integrands `f i t` over a fixed subdivision
with endpoints `a 0, …, a N`. -/
def line (N : ℕ) (a : ℕ → ℝ) (f : ℕ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, ∫ s in a i..a (i + 1), f i t s

/-- **Bjerknes's circulation theorem.** In an inertial frame let `u`, `ρ`, `p` and a single
body-force potential `φ` be jointly `C¹` on an open time interval `I` times an open fluid
region `U` in three dimensions. Assume `ρ > 0` and the inviscid momentum equation
`Dₜu = −∇φ − ρ⁻¹∇p` there. No barotropic relation is imposed.

Let `x t s` describe a continuous closed circuit in `U` following the fluid, oriented by the
increasing label `s` from 0 to 1. On each closed piece of a fixed finite subdivision, the
label tangent `v i` and its time derivative `w i` are jointly continuous, and `w i` is also
the label derivative of the velocity along the circuit. Label derivatives are one-sided at
piece endpoints, so the two tangents at a corner need not agree.

At every time in `I` the circulation `∮ u · dx` has derivative `−∮ ρ⁻¹ ∇p · dx`. Both line
integrals are sums over the pieces. The assumption `_interval` retains the physical time
interval, although the derivative at each time uses only an open neighborhood.

Source: [H. Lamb, *Hydrodynamics* (6th ed., 1932, Dover printing, 1945, Arts. 5 (1) and 6 (2),
pp. 3–4; Art. 32 (4), p. 35; Art. 33, line-element calculation before (2) and circulation
law (3), p. 36; Art. 166a (1)–(3), p. 247)][lamb1932hydrodynamics] (not read; unverified). -/
theorem result (hI : IsOpen I) (_interval : I.OrdConnected) (hU : IsOpen U)
    (hu : ContDiffOn ℝ 1 u (I ×ˢ U)) (hρ : ContDiffOn ℝ 1 ρ (I ×ˢ U))
    (hp : ContDiffOn ℝ 1 p (I ×ˢ U)) (hφ : ContDiffOn ℝ 1 φ (I ×ˢ U))
    (pos : ∀ z ∈ I ×ˢ U, 0 < ρ z) (eq : law (I ×ˢ U) u ρ p φ)
    (N : ℕ) (a : ℕ → ℝ) (ha : a 0 = 0) (hb : a N = 1) (mono : ∀ i < N, a i < a (i + 1))
    (v w : ℕ → Path) (pieces : ∀ i < N, Piece (a i) (a (i + 1)) I u x (v i) (w i))
    (m : ∀ i < N, ∀ t ∈ I, ∀ s ∈ uIcc (a i) (a (i + 1)), x t s ∈ U)
    (loop : ∀ t ∈ I, x t 1 = x t 0) :
    ∀ t ∈ I, HasDerivAt (line N a (fun i => flux u x (v i)))
      (-line N a (fun i => work ρ p x (v i)) t) t := by
  intro t ht
  let Γ i r := ∫ s in a i..a (i + 1), flux u x (v i) r s
  let K i := potential u φ x t (a i)
  let W i := ∫ s in a i..a (i + 1), work ρ p x (v i) t s
  have closed : K N = K 0 := by simp [K, potential, point, ha, hb, loop t ht]
  have total := HasDerivAt.fun_sum (u := Finset.range N) (A := Γ)
    (A' := fun i => K (i + 1) - K i - W i) (fun i hi =>
      let hi' := Finset.mem_range.mp hi
      arc hI hU hu hρ hp hφ pos eq (mono i hi').le (pieces i hi') (m i hi') t ht)
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub, closed, sub_self, zero_sub] at total
  exact total

end Circulation
