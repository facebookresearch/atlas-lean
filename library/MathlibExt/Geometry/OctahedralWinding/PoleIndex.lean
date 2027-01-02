/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OctahedralWinding.RotatingFiber
import Mathlib.Tactic

/-!
# The two pole contributions

Interpolate a positively transverse field with its negative and add a tangent
field in the middle. When the tangent field has two zeros and its derivative
on the tangent plane is a nonzero scalar at each, both crossings have
positive determinant. The scalar enters squared.
-/

noncomputable section

open Matrix renaming vecCons → put
open Fin renaming tail → rest
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding

private lemma bordered (a b c u v w p q r d : ℝ) :
    (!![0, a, b, c;
      -2 * u, d + a * p, b * p, c * p;
      -2 * v, a * q, d + b * q, c * q;
      -2 * w, a * r, b * r, d + c * r]).det =
      2 * d ^ 2 * (a * u + b * v + c * w) := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [Fin.succAbove, Fin.succ, Fin.castSucc, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  ring

private lemma det_of_tangent (A : Coord 4 →L[ℝ] Coord 4)
    (L : Coord 3 →L[ℝ] ℝ) (N : Coord 3) (d : ℝ)
    (hp : 0 < L N) (hd : d ≠ 0)
    (h : ∀ z, A z 0 = L (rest z))
    (h0 : ∀ z, L (rest z) = 0 →
      rest (A z) = (-2 * z 0) • N + d • rest z) :
    0 < A.det := by
  let t := (L N)⁻¹ • N
  have ht : L t = 1 := by simp [t, hp.ne']
  let y := put 0 t
  let P := rest (A y) - d • t
  have hD (z : Coord 4) :
      rest (A z) = (-2 * z 0) • N + d • rest z + L (rest z) • P := by
    have H := h0 (z - L (rest z) • y) (by
      change L (rest z - L (rest z) • rest y) = 0
      simp [y, ht])
    rw [map_sub, map_smul] at H
    change rest (A z) - L (rest z) • rest (A y) =
      (-2 * (z 0 - L (rest z) * y 0)) • N + d • (rest z - L (rest z) • rest y) at H
    simp only [y, Matrix.cons_val_zero, mul_zero, sub_zero, Fin.tail_vecCons] at H
    rw [sub_eq_iff_eq_add.mp H]
    unfold P y
    module
  let a := L (Pi.single 0 1)
  let b := L (Pi.single 1 1)
  let c := L (Pi.single 2 1)
  have he (z : Coord 3) : L z = a * z 0 + b * z 1 + c * z 2 := by
    have eq : z = z 0 • (Pi.single 0 1 : Coord 3) + z 1 • Pi.single 1 1 + z 2 • Pi.single 2 1 := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [eq]
    simp only [map_add, map_smul, smul_eq_mul, a, b, c]
    ring
  have hA : LinearMap.toMatrix' A.toLinearMap =
      !![0, a, b, c;
        -2 * N 0, d + a * P 0, b * P 0, c * P 0;
        -2 * N 1, a * P 1, d + b * P 1, c * P 1;
        -2 * N 2, a * P 2, b * P 2, d + c * P 2] := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change A _ i = _
    cases i using Fin.cases
    · rw [h, he]
      fin_cases j <;> simp [rest]
    · rename_i i
      change rest (A _) i = _
      rw [hD, he]
      fin_cases i <;> fin_cases j <;> simp [rest]
  change 0 < LinearMap.det A.toLinearMap
  rw [← LinearMap.det_toMatrix', hA, bordered, ← he]
  positivity

/-- The four-dimensional map with first component `φ`. Its vector component
interpolates from `N` to `-N` with a quadratic correction by `T`. -/
@[expose] public def poleMap (φ : Coord 3 → ℝ) (N T : Coord 3 → Coord 3) (z : Coord 4) :
    Coord 4 :=
  put (φ (rest z)) ((1 - 2 * z 0) • N (rest z) + (4 * z 0 * (1 - z 0)) • T (rest z))

variable {φ : Coord 3 → ℝ} {N T : Coord 3 → Coord 3}

/-- Data for the pole count. On the zero set of the smooth scalar function,
the smooth vector field `N` pairs positively with the differential and the
smooth field `T` is tangent. The common zeros of the scalar function and
`T` are precisely `p,q`, distinct, and the differential of `T` acts as a
nonzero scalar on the tangent plane at each. -/
public structure Poles (φ : Coord 3 → ℝ) (N T : Coord 3 → Coord 3) (p q : Coord 3) : Prop where
  scalar : ContDiff ℝ ∞ φ
  normal : ContDiff ℝ ∞ N
  tangent : ContDiff ℝ ∞ T
  positive : ∀ x, φ x = 0 → 0 < fderiv ℝ φ x (N x)
  along : ∀ x, φ x = 0 → fderiv ℝ φ x (T x) = 0
  distinct : p ≠ q
  zeros : ∀ x, φ x = 0 ∧ T x = 0 ↔ x = p ∨ x = q
  linear : ∀ x, φ x = 0 → T x = 0 → ∃ d : ℝ, d ≠ 0 ∧
    ∀ v, fderiv ℝ φ x v = 0 → fderiv ℝ T x v = d • v

variable {p q : Coord 3}

private lemma pole_smooth (H : Poles φ N T p q) (z : Coord 4) :
    ContDiffAt ℝ ∞ (poleMap φ N T) z := by
  have h := H.scalar
  have h' := H.normal
  have h'' := H.tangent
  unfold poleMap
  apply smooth_put
  · exact h.contDiffAt.comp z (smooth_rest contDiffAt_id)
  have hn := (h'.contDiffAt (x := rest z)).comp z (smooth_rest contDiffAt_id)
  have ht := (h''.contDiffAt (x := rest z)).comp z (smooth_rest contDiffAt_id)
  exact ((show ContDiffAt ℝ ∞ (fun z : Coord 4 => 1 - 2 * z 0) z by fun_prop).smul hn).add
    ((show ContDiffAt ℝ ∞ (fun z : Coord 4 => 4 * z 0 * (1 - z 0)) z by fun_prop).smul ht)

private lemma pole_zero (H : Poles φ N T p q) (z : Coord 4) :
    poleMap φ N T z = 0 ↔ z 0 = 1 / 2 ∧ (rest z = p ∨ rest z = q) := by
  rw [poleMap, Matrix.cons_eq_zero_iff, ← H.zeros]
  constructor
  · rintro ⟨he, h⟩
    have he' := congrArg (fderiv ℝ φ (rest z)) h
    rw [map_add, map_smul, map_smul, H.along _ he, smul_zero, add_zero, map_zero,
      smul_eq_mul] at he'
    have hz : z 0 = 1 / 2 := by
      linarith [(mul_eq_zero.mp he').resolve_right (H.positive _ he).ne']
    exact ⟨hz, he, by norm_num [hz] at h; exact h⟩
  rintro ⟨hz, he, ht⟩
  exact ⟨he, by norm_num [hz, ht]⟩

/-- For pole data, every zero of the four-dimensional interpolation is
regular with positive determinant. -/
public theorem pole_positive (H : Poles φ N T p q) (z : Coord 4) (he : poleMap φ N T z = 0) :
    0 < (fderiv ℝ (poleMap φ N T) z).det := by
  obtain ⟨hz, hφ, hT⟩ := (show z 0 = 1 / 2 ∧ φ (rest z) = 0 ∧ T (rest z) = 0 by
    rw [H.zeros]; exact (pole_zero H z).mp he)
  obtain ⟨d, hd, hlin⟩ := H.linear _ hφ hT
  have hM := (pole_smooth H z).differentiableAt (by simp)
  have hr (x : Coord 4) : DifferentiableAt ℝ rest x :=
    differentiableAt_pi.mpr fun i => differentiableAt_apply i.succ _
  apply det_of_tangent _ _ _ d (H.positive _ hφ) hd
  · intro v
    have e : (fun z => poleMap φ N T z 0) = fun z => φ (rest z) := by ext; simp [poleMap]
    have h := congrArg (fun u : Coord 4 → ℝ => fderiv ℝ u z v) e
    rw [fderiv_fun_comp z (differentiableAt_apply _ _) hM,
      (hasFDerivAt_apply ..).fderiv, fderiv_fun_comp z
        (H.scalar.differentiable (by simp) _) (hr _), ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, rest_deriv] at h
    exact h
  intro v hv
  let α := fun z : Coord 4 => 1 - 2 * z 0
  let β := fun z : Coord 4 => 4 * z 0 * (1 - z 0)
  have ha : DifferentiableAt ℝ α z := by unfold α; fun_prop
  have hb : DifferentiableAt ℝ β z := by unfold β; fun_prop
  have hn := H.normal.differentiable (by simp) (rest z)
  have ht := H.tangent.differentiable (by simp) (rest z)
  have e : (fun z => rest (poleMap φ N T z)) =
      α • (N ∘ rest) + β • (T ∘ rest) := funext fun _ => Fin.tail_vecCons _ _
  have h := congrArg (fun u : Coord 4 → Coord 3 => fderiv ℝ u z v) e
  rw [fderiv_fun_comp z (hr _) hM, ContinuousLinearMap.comp_apply, rest_deriv,
    fderiv_add (ha.smul (hn.comp z (hr _))) (hb.smul (ht.comp z (hr _))),
    fderiv_smul ha (hn.comp z (hr _)), fderiv_smul hb (ht.comp z (hr _)),
    show α z = 0 by norm_num [α, hz], show β z = 1 by norm_num [β, hz],
    show (T ∘ rest) z = 0 from hT,
    zero_smul, zero_add, one_smul] at h
  rw [h, add_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply, smul_zero,
    add_zero, fderiv_comp z ht (hr _), ContinuousLinearMap.comp_apply, rest_deriv, hlin _ hv]
  have hα : fderiv ℝ α z v = -2 * v 0 := by
    unfold α
    rw [fderiv_const_sub, fderiv_const_mul (differentiableAt_apply _ _),
      (hasFDerivAt_apply ..).fderiv]
    simp
  rw [hα, Function.comp_apply]


/-- If the two poles of the data lie in the interior of a box in three
coordinates, the mass of the interpolation on the unit interval times
that box, with constant positive cut, is eventually two for weights
localized at zero. -/
public theorem pole_mass (H : Poles φ N T p q) {a b : Coord 3}
    (hp : Icc a b ∈ 𝓝 p) (hq : Icc a b ∈ 𝓝 q) :
    ∀ᶠ ρ in localized (0 : Coord 4),
      mass (put 0 a) (put 1 b) ρ (poleMap φ N T) (fun _ => 1) = 2 := by
  obtain ⟨s, hs, hm⟩ := regular_mass (y := 0) (a := put 0 a) (b := put 1 b)
    (f := poleMap φ N T) (g := fun _ => 1) (fun z _ => pole_smooth H z)
    (fun _ _ => continuousAt_const) (by
      intro z _ _ he
      obtain ⟨hz, he'⟩ := (pole_zero H z).mp he
      refine ⟨box_insert (by rw [hz]; norm_num) ?_, zero_lt_one, (pole_positive H z he).ne'⟩
      rcases he' with e | e
      · rwa [e]
      · rwa [e])
  let u := put (1 / 2) p
  let v := put (1 / 2) q
  have hne : u ≠ v := by
    intro e
    exact H.distinct (by simpa [u, v] using congrArg rest e)
  have hu : poleMap φ N T u = 0 := (pole_zero H u).mpr (by simp [u])
  have hv : poleMap φ N T v = 0 := (pole_zero H v).mpr (by simp [v])
  have hset : s = {u, v} := by
    ext z
    rw [hs, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, -, he⟩
      obtain ⟨hz, h⟩ := (pole_zero H z).mp he
      rcases h with h | h
      · left; exact (Fin.cons_self_tail z).symm.trans (by simp only [hz, h, u, put])
      · right; exact (Fin.cons_self_tail z).symm.trans (by simp only [hz, h, v, put])
    rintro (rfl | rfl)
    · exact ⟨put_mem.mpr ⟨by norm_num, mem_of_mem_nhds hp⟩, zero_lt_one, hu⟩
    · exact ⟨put_mem.mpr ⟨by norm_num, mem_of_mem_nhds hq⟩, zero_lt_one, hv⟩
  filter_upwards [hm] with ρ hρ
  rw [hρ, hset, Finset.sum_pair hne]
  norm_num [jacSign, pole_positive H u hu, pole_positive H v hv]

end MathlibExt.Geometry.OctahedralWinding
