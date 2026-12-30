/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.InnerProductSpace.NormDerivative

/-!
# Spherical sound waves

In three dimensions, a radial acoustic potential splits into two waves divided by radius.

## i. Overview

Multiplication by the radius turns the scalar wave equation into a one-dimensional one.
The two characteristic coordinates range over `ξ < η`, not all of the plane. Each line of
constant `ξ` or `η` meets `r = c` once. This gives a global choice of traces without evaluating
the potential at the centre.

## ii. Key results

- `Acoustics.spherical_sound_waves`: outgoing and incoming parts of the potential.

## iii. Table of contents

- A. The radial wave equation
- B. Differentiation along characteristics
- C. The two profiles
- D. The acoustic potential

## iv. References

Credits from the ATLAS page *Incoming and outgoing spherical sound waves*:

- [H. Lamb, *Hydrodynamics*, 6th ed. (1932), Dover printing (1945)
  (Art. 285 (8)–(11), p. 490)][lamb1932hydrodynamics] (not read; unverified);
  [Art. 286 (21), p. 492][lamb1932hydrodynamics] (not read; unverified).
- D. Tong, *Fluid Mechanics*, Cambridge lecture notes, 10 June 2026, §4.4.4, p. 153,
  radial displays after (4.75) (not read; unverified).
-/

namespace Acoustics

open Filter Set Topology Laplacian InnerProductSpace
open MathlibExt.Analysis.InnerProductSpace.NormDerivative (hasStrictFDerivAt_norm_real)

/-! ## A. The radial wave equation -/

-- Write the first derivative as a scalar multiple of the inner product with the position.
-- Its derivative has a scalar part and a rank-one part, whose trace uses Parseval's identity.
private lemma radial_laplacian_three {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) => f ‖y‖) x =
      deriv (deriv f) ‖x‖ + 2 * deriv f ‖x‖ / ‖x‖ := by
  let a := fun r => deriv f r / r
  have he : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => f ‖y‖) =ᶠ[𝓝 x]
      (fun y => a ‖y‖ • innerSL ℝ y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    have hd := (hf.contDiffAt (Ioi_mem_nhds (norm_pos_iff.mpr hy))).differentiableAt (by simp)
    have h := hd.hasDerivAt.comp_hasFDerivAt y (hasStrictFDerivAt_norm_real hy).hasFDerivAt
    simpa only [Function.comp_def, smul_smul, a, div_eq_mul_inv] using h.fderiv
  have hr := norm_pos_iff.mpr hx
  have hd := ((hf.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).contDiffAt
    (Ioi_mem_nhds hr)).differentiableAt one_ne_zero
  have ha := hd.hasDerivAt.div (hasDerivAt_id' ‖x‖) hr.ne'
  have h := (ha.comp_hasFDerivAt x (hasStrictFDerivAt_norm_real hx).hasFDerivAt).smul
    (innerSL ℝ).hasFDerivAt
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  let k := (deriv (deriv f) ‖x‖ * ‖x‖ - deriv f ‖x‖) / ‖x‖ ^ 2 / ‖x‖
  calc
    _ = ∑ i, (a ‖x‖ + k * (inner ℝ x (b i)) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [iteratedFDeriv_two_apply, (h.congr_of_eventuallyEq he).fderiv]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        Function.comp_apply, Pi.div_apply, a, k, smul_eq_mul]
      have hdiag : inner ℝ (b i) (b i) = 1 := by
        rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
      change deriv f ‖x‖ / ‖x‖ * inner ℝ (b i) (b i) +
        ((deriv (deriv f) ‖x‖ * ‖x‖ - deriv f ‖x‖ * 1) / ‖x‖ ^ 2 *
          (‖x‖⁻¹ * inner ℝ x (b i))) * inner ℝ x (b i) = _
      rw [hdiag]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_sq_inner_left, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [a, k]
      field_simp
      ring

private lemma second_radius_mul {f : ℝ → ℝ} {r : ℝ} (hf : ContDiffAt ℝ 2 f r) :
    deriv (deriv fun s => s * f s) r = 2 * deriv f r + r * deriv (deriv f) r := by
  have he : (deriv fun s => s * f s) =ᶠ[𝓝 r] fun s => f s + s * deriv f s := by
    filter_upwards [hf.eventually (by simp)] with s hs
    simpa only [Pi.mul_def, one_mul] using
      ((hasDerivAt_id' s).mul (hs.differentiableAt (by simp)).hasDerivAt).deriv
  have hd := (hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h := (hf.differentiableAt (by simp)).hasDerivAt.add ((hasDerivAt_id' r).mul hd.hasDerivAt)
  rw [he.deriv_eq]
  exact h.deriv.trans (by ring)

private lemma reduced_wave {c : ℝ} {h : ℝ × ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h {p | 0 < p.1})
    (hw : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → ∀ t : ℝ,
      deriv (deriv fun s => h (‖x‖, s)) t =
        c ^ 2 * Δ (fun y : EuclideanSpace ℝ (Fin 3) => h (‖y‖, t)) x)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    deriv (deriv fun s => r * h (r, s)) t = c ^ 2 * deriv (deriv fun s => s * h (s, t)) r := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let x := r • b 0
  have hx : ‖x‖ = r := by rw [show x = r • b 0 from rfl, norm_smul, b.norm_eq_one,
    mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hx' : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hr)
  have hf : ContDiffOn ℝ 2 (fun s => h (s, t)) (Ioi 0) :=
    hh.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hs => hs)
  have he := hw x hx' t
  rw [radial_laplacian_three hf hx', hx] at he
  rw [deriv_const_mul_field', deriv_const_mul_field, he,
    second_radius_mul (hf.contDiffAt (Ioi_mem_nhds hr))]
  field_simp
  ring

/-! ## B. Differentiation along characteristics -/

-- Differentiate the derivative in the fixed direction w along a path of velocity v at s.
private lemma deriv_direction {u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s : ℝ}
    (hu : ContDiffAt ℝ 2 u (γ s)) (hγ : HasDerivAt γ v s) (w : ℝ × ℝ) :
    HasDerivAt (fun a => fderiv ℝ u (γ a) w) (fderiv ℝ (fderiv ℝ u) (γ s) v w) s := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w (γ s))
  simpa only [Function.comp_def, add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply] using
    h.comp_hasDerivAt s hγ

private lemma second_slice {u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s : ℝ}
    (hu : ContDiffAt ℝ 2 u (γ s)) (hγ : ∀ a, HasDerivAt γ v a) :
    deriv (deriv fun a => u (γ a)) s = fderiv ℝ (fderiv ℝ u) (γ s) v v := by
  have he : (deriv fun a => u (γ a)) =ᶠ[𝓝 s] fun a => fderiv ℝ u (γ a) v := by
    filter_upwards [(hγ s).continuousAt.eventually (hu.eventually (by simp))] with a ha
    exact ((ha.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a (hγ a)).deriv
  rw [he.deriv_eq, (deriv_direction hu (hγ s) v).deriv]

-- For ξ = t - r/c and η = t + r/c the velocities (-c,1) and (c,1) give twice the
-- coordinate derivatives. Symmetry cancels the two cross terms in their product.
private lemma mixed_characteristic {u : ℝ × ℝ → ℝ} {r t c : ℝ}
    (hu : ContDiffAt ℝ 2 u (r, t))
    (hw : deriv (deriv fun a => u (r, a)) t = c ^ 2 * deriv (deriv fun a => u (a, t)) r) :
    fderiv ℝ (fderiv ℝ u) (r, t) (c, 1) (-c, 1) = 0 := by
  have ht := second_slice (γ := fun a => (r, a)) (s := t) hu
    (fun a => (hasDerivAt_const a r).prodMk (hasDerivAt_id' a))
  have hr := second_slice (γ := fun a => (a, t)) (s := r) hu
    (fun a => (hasDerivAt_id' a).prodMk (hasDerivAt_const a t))
  rw [ht, hr] at hw
  have hs := hu.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  rw [show (c, (1 : ℝ)) = c • ((1, 0) : ℝ × ℝ) + (0, 1) by ext <;> simp,
    show (-c, (1 : ℝ)) = -c • ((1, 0) : ℝ × ℝ) + (0, 1) by ext <;> simp]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, hs, hw]
  ring

-- Every characteristic, parametrised by r/c, runs through the whole open positive ray.
private lemma trace_at_one {f : ℝ → ℝ} (hf : ∀ s : ℝ, 0 < s → HasDerivAt f 0 s)
    {a : ℝ} (ha : 0 < a) : f a = f 1 :=
  isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun s hs => (hf s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hf s hs).deriv) ha one_pos

/-! ## C. The two profiles -/

-- On the ray (c s, ξ + s) the derivative in the other characteristic direction is constant.
-- Integrate its trace at s = 1, with the factor 1/2 from the coordinate change.
private lemma outgoing_profile {u : ℝ × ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : ∀ r : ℝ, 0 < r → ∀ t : ℝ, ContDiffAt ℝ 2 u (r, t))
    (hw : ∀ r : ℝ, 0 < r → ∀ t : ℝ,
      deriv (deriv fun a => u (r, a)) t = c ^ 2 * deriv (deriv fun a => u (a, t)) r) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 2 F ∧ ∀ s : ℝ, 0 < s → ∀ ξ : ℝ,
      HasDerivAt F (fderiv ℝ u (c * s, ξ + s) (-c, 1) / 2) ξ := by
  let A := fun ξ => fderiv ℝ u (c, ξ + 1) (-c, 1) / 2
  have hA : ContDiff ℝ 1 A := by
    refine contDiff_iff_contDiffAt.mpr fun ξ => ?_
    have h := (hu c hc (ξ + 1)).fderiv_right (m := 1) (by norm_num)
    have hd := h.comp (f := fun a => (c, a + 1)) ξ (by fun_prop)
    exact (hd.clm_apply contDiffAt_const).div_const 2
  let F := fun ξ => ∫ a in (0 : ℝ)..ξ, A a
  have hF (ξ : ℝ) : HasDerivAt F (A ξ) ξ :=
    intervalIntegral.integral_hasDerivAt_right (hA.continuous.intervalIntegrable 0 ξ)
      hA.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hA.continuous.continuousAt
  refine ⟨F, ?_, ?_⟩
  · refine (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun ξ => (hF ξ).differentiableAt, by simp, ?_⟩
    rwa [show deriv F = A from funext fun ξ => (hF ξ).deriv]
  intro s hs ξ
  have he (a : ℝ) (ha : 0 < a) :
      HasDerivAt (fun b => fderiv ℝ u (c * b, ξ + b) (-c, 1)) 0 a := by
    have hγ : HasDerivAt (fun b => (c * b, ξ + b)) (c, 1) a := by
      simpa only [mul_one] using
        ((hasDerivAt_id' a).const_mul c).prodMk ((hasDerivAt_id' a).const_add ξ)
    have h := hu _ (mul_pos hc ha) (ξ + a)
    have hd := deriv_direction (γ := fun b => (c * b, ξ + b)) (s := a) h hγ (-c, 1)
    rw [mixed_characteristic h (hw _ (mul_pos hc ha) _)] at hd
    exact hd
  rw [trace_at_one he hs, mul_one]
  exact hF ξ

-- After subtracting F, the remainder is constant on (c s, η - s). Its trace gives G.
private lemma half_plane_profiles {u : ℝ × ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : ∀ r : ℝ, 0 < r → ∀ t : ℝ, ContDiffAt ℝ 2 u (r, t))
    (hw : ∀ r : ℝ, 0 < r → ∀ t : ℝ,
      deriv (deriv fun a => u (r, a)) t = c ^ 2 * deriv (deriv fun a => u (a, t)) r) :
    ∃ F G : ℝ → ℝ, ContDiff ℝ 2 F ∧ ContDiff ℝ 2 G ∧ ∀ r : ℝ, 0 < r → ∀ t : ℝ,
      u (r, t) = F (t - r / c) + G (t + r / c) := by
  obtain ⟨F, hF, hdF⟩ := outgoing_profile hc hu hw
  let G := fun η => u (c, η - 1) - F (η - 2)
  have hG : ContDiff ℝ 2 G := by
    refine contDiff_iff_contDiffAt.mpr fun η => ?_
    exact ((hu c hc (η - 1)).comp (f := fun a => (c, a - 1)) η (by fun_prop)).sub
      (hF.contDiffAt.comp (f := fun a => a - 2) η (by fun_prop))
  refine ⟨F, G, hF, hG, ?_⟩
  have he (η a : ℝ) (ha : 0 < a) :
      HasDerivAt (fun s => u (c * s, η - s) - F (η - 2 * s)) 0 a := by
    have hγ : HasDerivAt (fun s => (c * s, η - s)) (c, -1) a := by
      simpa only [mul_one] using
        ((hasDerivAt_id' a).const_mul c).prodMk ((hasDerivAt_id' a).const_sub η)
    have hd := ((hu _ (mul_pos hc ha) (η - a)).differentiableAt (by simp)).hasFDerivAt
    have hf := hdF a ha (η - 2 * a)
    rw [show η - 2 * a + a = η - a by ring] at hf
    have h := (hd.comp_hasDerivAt a hγ).sub
      (hf.comp a (((hasDerivAt_id' a).const_mul 2).const_sub η))
    rw [show (c, (-1 : ℝ)) = -((-c, 1) : ℝ × ℝ) by simp, map_neg] at h
    convert h using 1
    · rfl
    · ring
  intro r hr t
  have h := trace_at_one (he (t + r / c)) (div_pos hr hc)
  rw [mul_div_cancel₀ _ hc.ne', add_sub_cancel_right,
    show t + r / c - 2 * (r / c) = t - r / c by ring, mul_one, mul_one] at h
  change u (r, t) - F (t - r / c) = G (t + r / c) at h
  rw [← h]
  ring

/-! ## D. The acoustic potential -/

/-- **Incoming and outgoing spherical sound waves.** In the linear adiabatic inviscid model of a
uniform gas at rest, let `c > 0` be the constant sound speed. Suppose the radial potential
`φ(x,t) = h(‖x‖,t)` has a jointly `C²` profile on `r > 0` for all real times and satisfies
`φₜₜ = c² Δφ` there, with the Euclidean Laplacian taken at fixed time. Then `r φ` is the sum of
an outgoing profile at `t - r/c` and an incoming one at `t + r/c`, both `C²` on the entire line.
This is the result of the ATLAS page *Incoming and outgoing spherical sound waves*, derived here.

Lean's functions are total: values of `h` at nonpositive radii are arbitrary. Derivatives use
Mathlib's zero convention when they do not exist; joint regularity ensures the derivatives used
here exist. Division by zero is zero, but both denominators are positive in the conclusion.
No value or limiting condition at the centre is prescribed.

Source: [H. Lamb, *Hydrodynamics*, 6th ed. (1932), Dover printing (1945)
(Art. 285 (8)–(11), p. 490)][lamb1932hydrodynamics] (not read; unverified);
compare [Art. 286 (21), p. 492][lamb1932hydrodynamics] (not read; unverified).
The page absorbs the potential sign and the rescaling of `r ∓ ct` into the profiles.

Source: D. Tong, *Fluid Mechanics*, Cambridge lecture notes, 10 June 2026, §4.4.4, p. 153,
radial displays after (4.75) (not read; unverified). This is the page's density comparison only. -/
public theorem spherical_sound_waves {c : ℝ} (hc : 0 < c) {h : ℝ × ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h {p | 0 < p.1})
    (hw : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → ∀ t : ℝ,
      deriv (deriv fun s => h (‖x‖, s)) t =
        c ^ 2 * Δ (fun y : EuclideanSpace ℝ (Fin 3) => h (‖y‖, t)) x) :
    ∃ F G : ℝ → ℝ, ContDiff ℝ 2 F ∧ ContDiff ℝ 2 G ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → ∀ t : ℝ,
        h (‖x‖, t) = (F (t - ‖x‖ / c) + G (t + ‖x‖ / c)) / ‖x‖ := by
  let u := fun p : ℝ × ℝ => p.1 * h p
  have hu (r : ℝ) (hr : 0 < r) (t : ℝ) : ContDiffAt ℝ 2 u (r, t) :=
    contDiffAt_fst.mul (hh.contDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds hr))
  obtain ⟨F, G, hF, hG, he⟩ := half_plane_profiles hc hu (fun _ hr => reduced_wave hh hw hr)
  refine ⟨F, G, hF, hG, fun x hx t => ?_⟩
  have hr := norm_pos_iff.mpr hx
  rw [eq_div_iff hr.ne', mul_comm]
  exact he _ hr t

end Acoustics
