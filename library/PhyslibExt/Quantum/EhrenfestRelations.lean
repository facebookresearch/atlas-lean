/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PhyslibExt.Quantum.FiniteState

import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Ehrenfest relations for a particle on the line

Norm conservation and time derivatives of position and momentum expectations for 1D Schwartz
solutions of the Schrödinger equation.

## i. Overview

`WantedExt.Physics.ehrenfest_relations` proves conservation of the unnormalized norm and the
position and momentum derivative formulas for Schwartz solutions of the Schrödinger equation
with positive mass and Planck constant and a real potential of temperate growth. The proof uses
integration by parts and differentiation of the associated complex `L²` pairings.

## ii. Key results

- `WantedExt.Physics.ehrenfest_relations`: conservation of `‖ψ(t)‖²`, `d⟨x⟩/dt = ⟨p⟩ / m`,
  and `d⟨p⟩/dt = -⟨V'⟩`.

## iii. Table of contents

- A. Schwartz operators and pairings
- B. Commutators, expectations, and the Ehrenfest theorem

## iv. References

See the frozen theorem docstring of `WantedExt.Physics.ehrenfest_relations` for the source
attribution.
-/

public section

namespace WantedExt.Physics

open MeasureTheory Quantum.FiniteState

/-! ## A. Schwartz operators and pairings -/

/-- Spatial derivative operator on Schwartz functions on `ℝ`. -/
private noncomputable abbrev spatialDeriv := SchwartzMap.derivCLM ℂ ℂ

/-- Complex `L²` inner product pairing of two Schwartz functions on `ℝ`. -/
private noncomputable def bracket (f g : SchwartzMap ℝ ℂ) : ℂ :=
  inner ℂ (f.toLp 2 volume) (g.toLp 2 volume)

private lemma bracket_integral (f g : SchwartzMap ℝ ℂ) :
    bracket f g = ∫ x : ℝ, star (f x) * g x := by
  simp [bracket, RCLike.inner_apply, mul_comm]

private lemma bracket_add_left (f g h : SchwartzMap ℝ ℂ) :
    bracket (f + g) h = bracket f h + bracket g h := by
  change inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume (f + g)) _ = _
  rw [map_add, inner_add_left]
  rfl

private lemma bracket_add_right (f g h : SchwartzMap ℝ ℂ) :
    bracket f (g + h) = bracket f g + bracket f h := by
  change inner ℂ _ (SchwartzMap.toLpCLM ℂ ℂ 2 volume (g + h)) = _
  rw [map_add, inner_add_right]
  rfl

private lemma bracket_smul_left (c : ℂ) (f g : SchwartzMap ℝ ℂ) :
    bracket (c • f) g = star c * bracket f g := by
  change inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume (c • f)) _ = _
  rw [map_smul, inner_smul_left]
  rfl

private lemma bracket_smul_right (c : ℂ) (f g : SchwartzMap ℝ ℂ) :
    bracket f (c • g) = c * bracket f g := by
  change inner ℂ _ (SchwartzMap.toLpCLM ℂ ℂ 2 volume (c • g)) = _
  rw [map_smul, inner_smul_right]
  rfl

private lemma bracket_conj (f g : SchwartzMap ℝ ℂ) :
    star (bracket f g) = bracket g f := by
  exact inner_conj_symm _ _

private lemma bracket_deriv (f g : SchwartzMap ℝ ℂ) :
    bracket f (spatialDeriv g) = -bracket (spatialDeriv f) g := by
  simpa only [bracket_integral, SchwartzMap.derivCLM_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.star_def] using
    SchwartzMap.integral_bilinear_deriv_right_eq_neg_left f g
      ((ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap)

private lemma map_hasDerivAt {E F : Type*}
    [AddCommGroup E] [TopologicalSpace E] [Module ℝ E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [TopologicalSpace F] [Module ℝ F] [ContinuousSMul ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => L (f s)) (L f') t := by
  have h : HasFDerivAt (fun s => L (f s))
      (L.comp (ContinuousLinearMap.toSpanSingleton ℝ f')) t := by
    apply HasFDerivAt.of_isLittleOTVS
    simpa only [Function.comp_def, map_sub, ContinuousLinearMap.comp_apply] using
      L.isBigOTVS_comp.trans_isLittleOTVS hf.hasFDerivAt.isLittleOTVS
  simpa using h.hasDerivAt

private lemma bracket_hasDerivAt {f g : ℝ → SchwartzMap ℝ ℂ}
    {f' g' : SchwartzMap ℝ ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => bracket (f s) (g s))
      (bracket (f t) g' + bracket f' (g t)) t := by
  exact (map_hasDerivAt (SchwartzMap.toLpCLM ℝ ℂ 2 volume) hf).inner ℂ
    (map_hasDerivAt (SchwartzMap.toLpCLM ℝ ℂ 2 volume) hg)

/-- Pointwise multiplication operator by a real-valued function `w` on Schwartz space. -/
private noncomputable def multiplier (w : ℝ → ℝ) :
    SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x => (w x : ℂ))

private lemma multiplier_apply {w : ℝ → ℝ} (hw : w.HasTemperateGrowth)
    (f : SchwartzMap ℝ ℂ) (x : ℝ) : multiplier w f x = (w x : ℂ) * f x := by
  exact SchwartzMap.smulLeftCLM_apply_apply
    (Complex.hasTemperateGrowth_ofReal.comp hw) f x

private lemma bracket_multiplier {w : ℝ → ℝ} (hw : w.HasTemperateGrowth)
    (f g : SchwartzMap ℝ ℂ) : bracket (multiplier w f) g = bracket f (multiplier w g) := by
  simp only [bracket_integral, multiplier_apply hw, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  congr 1
  funext x
  ring

private lemma deriv_multiplier_apply {w : ℝ → ℝ} (hw : w.HasTemperateGrowth)
    (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    spatialDeriv (multiplier w f) x =
      ((deriv w x : ℝ) : ℂ) * f x + (w x : ℂ) * spatialDeriv f x := by
  have hd := ((hw.1.differentiable (by simp) x).hasDerivAt.ofReal_comp).mul
    (f.hasDerivAt x)
  change deriv (⇑(multiplier w f)) x = _
  rw [show (⇑(multiplier w f)) = (fun y => (w y : ℂ) * f y) from
    funext (multiplier_apply hw f)]
  exact hd.deriv

private lemma deriv_coordinate (f : SchwartzMap ℝ ℂ) :
    spatialDeriv (multiplier id f) = f + multiplier id (spatialDeriv f) := by
  ext x
  simp [deriv_multiplier_apply Function.HasTemperateGrowth.id,
    multiplier_apply Function.HasTemperateGrowth.id]

/-! ## B. Commutators, expectations, and the Ehrenfest theorem -/

/-- Schrödinger Hamiltonian `-c ∂ₓ² + V` acting on Schwartz functions. -/
private noncomputable def hamiltonian (c : ℝ) (V : ℝ → ℝ) :
    SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
  -(c : ℂ) • spatialDeriv.comp spatialDeriv + multiplier V

private lemma hamiltonian_apply (c : ℝ) (V : ℝ → ℝ) (f : SchwartzMap ℝ ℂ) :
    hamiltonian c V f = -(c : ℂ) • spatialDeriv (spatialDeriv f) + multiplier V f := rfl

private lemma hamiltonian_symmetric (c : ℝ) {V : ℝ → ℝ} (hV : V.HasTemperateGrowth)
    (f g : SchwartzMap ℝ ℂ) : bracket (hamiltonian c V f) g =
      bracket f (hamiltonian c V g) := by
  have hdd : bracket f (spatialDeriv (spatialDeriv g)) =
      bracket (spatialDeriv (spatialDeriv f)) g := by
    rw [bracket_deriv, bracket_deriv, neg_neg]
  simp only [hamiltonian_apply, bracket_add_left, bracket_add_right,
    bracket_smul_left, bracket_smul_right, star_neg, Complex.star_def,
    Complex.conj_ofReal, hdd, bracket_multiplier hV]

private lemma hamiltonian_coordinate (c : ℝ) {V : ℝ → ℝ}
    (hV : V.HasTemperateGrowth) (f : SchwartzMap ℝ ℂ) :
    hamiltonian c V (multiplier id f) =
      multiplier id (hamiltonian c V f) + (-2 * (c : ℂ)) • spatialDeriv f := by
  simp only [hamiltonian_apply, deriv_coordinate, map_add]
  ext x
  simp only [add_apply, smul_apply, multiplier_apply Function.HasTemperateGrowth.id,
    multiplier_apply hV, id_eq, smul_eq_mul]
  ring

/-- Commutator `[∂ₓ, V]` representing multiplication by the potential derivative `V'`. -/
private noncomputable def forceMap (V : ℝ → ℝ) :
    SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
  spatialDeriv.comp (multiplier V) - (multiplier V).comp spatialDeriv

private lemma forceMap_apply {V : ℝ → ℝ} (hV : V.HasTemperateGrowth)
    (f : SchwartzMap ℝ ℂ) (x : ℝ) : forceMap V f x = ((deriv V x : ℝ) : ℂ) * f x := by
  change spatialDeriv (multiplier V f) x - multiplier V (spatialDeriv f) x = _
  rw [deriv_multiplier_apply hV, multiplier_apply hV, add_sub_cancel_right]

private lemma hamiltonian_deriv (c : ℝ) (V : ℝ → ℝ) (f : SchwartzMap ℝ ℂ) :
    hamiltonian c V (spatialDeriv f) + forceMap V f =
      spatialDeriv (hamiltonian c V f) := by
  simp only [hamiltonian_apply, map_add, map_smul]
  change _ + (spatialDeriv (multiplier V f) - multiplier V (spatialDeriv f)) = _
  abel

private lemma expectation_hasDerivAt (H A : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ)
    (hH : ∀ f g, bracket (H f) g = bracket f (H g))
    (a : ℝ) {ψ : ℝ → SchwartzMap ℝ ℂ} (hψ : Differentiable ℝ ψ) (t : ℝ)
    (heq : deriv ψ t = (-Complex.I * (a : ℂ)) • H (ψ t)) :
    HasDerivAt (fun s => bracket (ψ s) (A (ψ s)))
      (Complex.I * (a : ℂ) *
        (bracket (ψ t) (H (A (ψ t))) - bracket (ψ t) (A (H (ψ t))))) t := by
  have hd := bracket_hasDerivAt (hψ t).hasFDerivAt.hasDerivAt
    (map_hasDerivAt (A.restrictScalars ℝ) (hψ t).hasFDerivAt.hasDerivAt)
  change HasDerivAt (fun s => bracket (ψ s) (A (ψ s)))
    (bracket (ψ t) (A (deriv ψ t)) + bracket (deriv ψ t) (A (ψ t))) t at hd
  rw [heq, map_smul, bracket_smul_left, bracket_smul_right, hH] at hd
  convert hd using 1
  simp only [star_mul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    Complex.conj_ofReal]
  ring

private lemma bracket_weight (f g : SchwartzMap ℝ ℂ) (w : ℝ → ℝ)
    (hg : ∀ x, g x = (w x : ℂ) * f x) :
    bracket f g = ((∫ x : ℝ, w x * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [bracket_integral, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [hg x, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [Complex.star_def]
  ring

private lemma bracket_norm (f : SchwartzMap ℝ ℂ) :
    bracket f f = ((∫ x : ℝ, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  simpa using bracket_weight f f (fun _ => 1) (by simp)

private lemma bracket_position (f : SchwartzMap ℝ ℂ) :
    bracket f (multiplier id f) = ((∫ x : ℝ, x * ‖f x‖ ^ 2 : ℝ) : ℂ) :=
  bracket_weight f (multiplier id f) id (multiplier_apply Function.HasTemperateGrowth.id f)

private lemma bracket_force {V : ℝ → ℝ} (hV : V.HasTemperateGrowth)
    (f : SchwartzMap ℝ ℂ) :
    bracket f (forceMap V f) = ((∫ x : ℝ, deriv V x * ‖f x‖ ^ 2 : ℝ) : ℂ) :=
  bracket_weight f (forceMap V f) (deriv V) (forceMap_apply hV f)

private lemma momentum_integral (h : ℝ) (f : SchwartzMap ℝ ℂ) :
    (∫ x : ℝ, star (f x) * ((h : ℂ) *
      momentumOperator.op ⟨(f : ℝ → ℂ), f.differentiable⟩ x)) =
      (-Complex.I * (h : ℂ)) * bracket f (spatialDeriv f) := by
  rw [bracket_integral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [momentumOperator, SchwartzMap.derivCLM_apply]
  ring

private lemma momentum_real (h : ℝ) (f : SchwartzMap ℝ ℂ) :
    ((-Complex.I * (h : ℂ)) * bracket f (spatialDeriv f)).im = 0 := by
  have hs : star ((-Complex.I * (h : ℂ)) * bracket f (spatialDeriv f)) =
      (-Complex.I * (h : ℂ)) * bracket f (spatialDeriv f) := by
    rw [star_mul, bracket_conj]
    have hb := bracket_deriv f f
    have hb' : bracket (spatialDeriv f) f = -bracket f (spatialDeriv f) := by
      rw [hb, neg_neg]
    rw [hb']
    simp only [star_mul, star_neg, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  have hi := congrArg Complex.im hs
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

/-- **Ehrenfest relations for a particle on the line, as a statement.**
For positive mass `m` and Planck constant `ℏ`, a Schwartz-valued solution of the
Schrödinger equation for a real smooth potential whose every derivative is polynomially bounded
has real, differentiable unnormalized norm, position and momentum integrals. Their derivatives
are respectively zero, momentum divided by mass, and the integral of the force `-V'` against
the squared modulus of the wavefunction.

`Differentiable ℝ ψ` uses the Fréchet topology of `SchwartzMap ℝ ℂ` itself, and
`Function.HasTemperateGrowth V` includes smoothness and polynomial bounds for every derivative.
The position integral agrees with the expectation of `positionOperator`; physical momentum
uses `ℏ` times `momentumOperator`, with its differentiability domain supplied by Schwartz
regularity. The momentum integral has zero imaginary part, so its real part loses no information.
No normalization or nonzero-state hypothesis is imposed.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, New Millennium Edition, California Institute of Technology, §20-7 with §7-4,
https://www.feynmanlectures.caltech.edu/III_20.html#Ch20-S7. -/
public theorem ehrenfest_relations
    (m ℏ : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (V : ℝ → ℝ) (hV : Function.HasTemperateGrowth V)
    (ψ : ℝ → SchwartzMap ℝ ℂ) (hψ : Differentiable ℝ ψ)
    (hSchrodinger : ∀ t x : ℝ,
      Complex.I * (ℏ : ℂ) * (deriv ψ t) x =
        -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) *
          deriv (deriv (fun y : ℝ => ψ t y)) x + (V x : ℂ) * ψ t x) :
    let N : ℝ → ℝ := fun t => ∫ x : ℝ, ‖ψ t x‖ ^ 2
    let X : ℝ → ℝ := fun t => ∫ x : ℝ, x * ‖ψ t x‖ ^ 2
    let P : ℝ → ℂ := fun t => ∫ x : ℝ, star (ψ t x) *
      ((ℏ : ℂ) * momentumOperator.op
        ⟨(ψ t : ℝ → ℂ), (ψ t).differentiable⟩ x)
    Differentiable ℝ N ∧ Differentiable ℝ X ∧ Differentiable ℝ P ∧
      ∀ t : ℝ,
        (P t).im = 0 ∧
        (∫ x : ℝ, star (ψ t x) * positionOperator.op
          ⟨(ψ t : ℝ → ℂ), Set.mem_univ _⟩ x) = (X t : ℂ) ∧
        HasDerivAt N 0 t ∧
        HasDerivAt X ((P t).re / m) t ∧
        HasDerivAt P (-((∫ x : ℝ, deriv V x * ‖ψ t x‖ ^ 2) : ℝ) : ℂ) t
    := by
  have hh : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hℏ)
  have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hm)
  let c : ℝ := ℏ ^ 2 / (2 * m)
  let H := hamiltonian c V
  have hflow (t : ℝ) : deriv ψ t = (-Complex.I * ((ℏ⁻¹ : ℝ) : ℂ)) • H (ψ t) := by
    ext x
    have heq : Complex.I * (ℏ : ℂ) * (deriv ψ t) x = H (ψ t) x := by
      have hD : (⇑(spatialDeriv (ψ t))) = deriv (fun y : ℝ => ψ t y) :=
        funext (SchwartzMap.derivCLM_apply ℂ (ψ t))
      simpa only [H, c, hamiltonian_apply, add_apply, smul_apply, smul_eq_mul,
        SchwartzMap.derivCLM_apply, hD, multiplier_apply hV] using hSchrodinger t x
    change (deriv ψ t) x = (-Complex.I * ((ℏ⁻¹ : ℝ) : ℂ)) * H (ψ t) x
    rw [← heq, Complex.ofReal_inv]
    have hi : (-Complex.I * (ℏ : ℂ)⁻¹) * (Complex.I * (ℏ : ℂ)) = 1 := by
      rw [mul_mul_mul_comm, neg_mul, Complex.I_mul_I, neg_neg, inv_mul_cancel₀ hh, one_mul]
    rw [← mul_assoc, hi, one_mul]
  have hN (t : ℝ) : HasDerivAt (fun s => ∫ x : ℝ, ‖ψ s x‖ ^ 2) 0 t := by
    have hd := expectation_hasDerivAt H (ContinuousLinearMap.id ℂ _)
      (hamiltonian_symmetric c hV) ℏ⁻¹ hψ t (hflow t)
    simp only [ContinuousLinearMap.id_apply, sub_self, mul_zero] at hd
    have hr := map_hasDerivAt Complex.reCLM hd
    simpa only [Complex.reCLM_apply, bracket_norm, Complex.ofReal_re, Complex.zero_re] using hr
  have hX (t : ℝ) : HasDerivAt (fun s => ∫ x : ℝ, x * ‖ψ s x‖ ^ 2)
      (((-Complex.I * (ℏ : ℂ)) * bracket (ψ t) (spatialDeriv (ψ t))).re / m) t := by
    have hd := expectation_hasDerivAt H (multiplier id)
      (hamiltonian_symmetric c hV) ℏ⁻¹ hψ t (hflow t)
    change HasDerivAt _ (Complex.I * ((ℏ⁻¹ : ℝ) : ℂ) *
      (bracket (ψ t) (hamiltonian c V (multiplier id (ψ t))) -
        bracket (ψ t) (multiplier id (H (ψ t))))) t at hd
    rw [hamiltonian_coordinate c hV, bracket_add_right, bracket_smul_right] at hd
    have hd' : HasDerivAt (fun s => bracket (ψ s) (multiplier id (ψ s)))
        (((-Complex.I * (ℏ : ℂ)) * bracket (ψ t) (spatialDeriv (ψ t))) / (m : ℂ)) t := by
      convert hd using 1
      dsimp [H, c]
      push_cast
      field_simp
      ring
    have hr := map_hasDerivAt Complex.reCLM hd'
    convert hr using 1
    · simp only [Complex.reCLM_apply, bracket_position, Complex.ofReal_re]
    · simp [Complex.div_re]
      field_simp
  have hP (t : ℝ) : HasDerivAt
      (fun s => (-Complex.I * (ℏ : ℂ)) * bracket (ψ s) (spatialDeriv (ψ s)))
      (-((∫ x : ℝ, deriv V x * ‖ψ t x‖ ^ 2 : ℝ) : ℂ)) t := by
    have hd := expectation_hasDerivAt H spatialDeriv
      (hamiltonian_symmetric c hV) ℏ⁻¹ hψ t (hflow t)
    have hb : bracket (ψ t) (H (spatialDeriv (ψ t))) -
        bracket (ψ t) (spatialDeriv (H (ψ t))) = -bracket (ψ t) (forceMap V (ψ t)) := by
      rw [← hamiltonian_deriv c V, bracket_add_right]
      ring
    rw [hb, bracket_force hV] at hd
    convert hd.const_mul (-Complex.I * (ℏ : ℂ)) using 1
    rw [Complex.ofReal_inv]
    field_simp
    simp [Complex.I_sq]
  dsimp only
  simp_rw [momentum_integral]
  refine ⟨fun t => (hN t).differentiableAt, fun t => (hX t).differentiableAt,
    fun t => (hP t).differentiableAt, fun t => ?_⟩
  refine ⟨momentum_real ℏ (ψ t), ?_, hN t, hX t, hP t⟩
  rw [← bracket_position, bracket_integral]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [positionOperator, multiplier_apply Function.HasTemperateGrowth.id, id_eq]

end WantedExt.Physics
