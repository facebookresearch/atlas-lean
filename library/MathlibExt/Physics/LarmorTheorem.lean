/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import MathlibExt.Analysis.InnerProductSpace.EuclideanCross
import MathlibExt.Analysis.Normed.Algebra.MatrixExponentialIntertwining

/-!
# Larmor's theorem

A charge `q ≠ 0` of mass `m > 0` moves in a constant magnetic field `B` and a force `F` that
commutes with the rotations about `B` on a domain invariant under them. In the frame rotating
with the Larmor angular velocity `ωL = -(q / (2 * m)) • B`, a trajectory whose rotating image
stays in that domain and, with its derivative, is differentiable on an open time domain obeys the
laboratory Lorentz equation exactly when the rotating image obeys the field-free equation plus the
correction `m ωL × (ωL × r)`, a force toward the field axis of second order in `B`.

## Main definitions

* `WantedExt.Physics.larmorRotation`: the rotation `x ↦ exp(t[ω]×) x` of Euclidean three-space.

## Main results

* `MathlibExt.Physics.larmor_theorem_of_equivariant`: Larmor's theorem for any rotation-invariant
  domain and any equivariant force, with the properties of the correction term.
* `WantedExt.Physics.larmor_theorem`: the same for a continuous force on an open domain.

## Implementation notes

The proof writes the rotation as an exponential (`Matrix.exp_to_clm`) and cancels it.
-/

open Set
open scoped Matrix InnerProductSpace

local notation "R3" => Fin 3 → ℝ
local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace WantedExt.Physics

/-- The rotation `x ↦ exp(t[ω]×) x` of Euclidean three-space, where `[ω]× y = ω × y`. -/
@[expose] public noncomputable def larmorRotation (ω : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (NormedSpace.exp (t • LinearMap.toMatrix'
      (crossProduct ((EuclideanSpace.equiv (Fin 3) ℝ) ω))) *ᵥ
        (EuclideanSpace.equiv (Fin 3) ℝ) x)

end WantedExt.Physics

namespace MathlibExt.Physics.LarmorTheorem

open WantedExt.Physics

private noncomputable def crossCLM (a : R3) : R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap (crossProduct a)

private theorem crossCLM_apply (a y : R3) : crossCLM a y = a ⨯₃ y := rfl

private theorem larmorRotation_eq_exp_clm (ω : E3) (t : ℝ) (x : E3) :
    larmorRotation ω t x = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (NormedSpace.exp (t • crossCLM ((EuclideanSpace.equiv (Fin 3) ℝ) ω))
        ((EuclideanSpace.equiv (Fin 3) ℝ) x)) := by
  rw [larmorRotation, ← Matrix.exp_to_clm, Matrix.toLin'_toMatrix']
  rfl

private theorem larmorRotation_smul (c : ℝ) (ω : E3) (t : ℝ) (x : E3) :
    larmorRotation (c • ω) t x = larmorRotation ω (c * t) x := by
  simp only [larmorRotation, map_smul, smul_smul, mul_comm]

private theorem crossCLM_smul (c : ℝ) (a : R3) : crossCLM (c • a) = c • crossCLM a := by
  ext y i
  simp [crossCLM_apply]

private theorem hasDerivAt_exp_smul_apply (C : R3 →L[ℝ] R3) {y : ℝ → R3} {y' : R3} {t : ℝ}
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => NormedSpace.exp (s • C) (y s))
      (NormedSpace.exp (t • C) (C (y t) + y')) t := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) C t).clm_apply hy
  have hc : Commute C (NormedSpace.exp (t • C)) := ((Commute.refl C).smul_right t).exp_right
  convert h using 1
  rw [hc.eq, map_add]
  rfl

private theorem exp_smul_apply_injective (C : R3 →L[ℝ] R3) (t : ℝ) :
    Function.Injective (NormedSpace.exp (t • C) : R3 →L[ℝ] R3) := by
  intro y z h
  let := NormedAlgebra.restrictScalars ℚ ℝ (R3 →L[ℝ] R3)
  have h1 : NormedSpace.exp (-(t • C)) * NormedSpace.exp (t • C) = (1 : R3 →L[ℝ] R3) := by
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl (t • C)).neg_left), neg_add_cancel,
      NormedSpace.exp_zero]
  have := congrArg (NormedSpace.exp (-(t • C)) : R3 →L[ℝ] R3) h
  have h2 := congrArg (fun T : R3 →L[ℝ] R3 => T y) h1
  have h3 := congrArg (fun T : R3 →L[ℝ] R3 => T z) h1
  simp only [one_apply_eq_self] at h2 h3
  rw [← h2, ← h3]
  exact this

private theorem exp_smul_apply_cross (b : R3) (c t : ℝ) (Y : R3) :
    (NormedSpace.exp (t • crossCLM (c • b)) : R3 →L[ℝ] R3) Y ⨯₃ b =
      (NormedSpace.exp (t • crossCLM (c • b)) : R3 →L[ℝ] R3) (Y ⨯₃ b) := by
  set R : R3 →L[ℝ] R3 := NormedSpace.exp (t • crossCLM (c • b)) with hR
  have hc : Commute (crossCLM b) R := by
    rw [hR, crossCLM_smul]
    exact (((Commute.refl _).smul_right c).smul_right t).exp_right
  calc R Y ⨯₃ b = -(b ⨯₃ R Y) := (cross_anticomm b (R Y)).symm
    _ = -((crossCLM b * R) Y) := rfl
    _ = -((R * crossCLM b) Y) := by rw [hc.eq]
    _ = -(R (b ⨯₃ Y)) := rfl
    _ = R (-(b ⨯₃ Y)) := (map_neg R _).symm
    _ = R (Y ⨯₃ b) := by rw [cross_anticomm]

private theorem rotatingFrame_identity (m c : ℝ) (b v v' v'' f : R3) :
    m • ((c • b) ⨯₃ ((c • b) ⨯₃ v + v') + ((c • b) ⨯₃ v' + v'')) -
        (f + (-(2 * m * c)) • (((c • b) ⨯₃ v + v') ⨯₃ b)) =
      m • v'' - (f + m • ((c • b) ⨯₃ ((c • b) ⨯₃ v))) := by
  ext i
  fin_cases i <;>
    simp [cross_apply, Matrix.vecHead, Matrix.vecTail, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two] <;>
    ring

private theorem deriv_continuousLinearEquiv_comp {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : F ≃L[ℝ] G) (f : ℝ → F) :
    deriv (fun s => e (f s)) = fun s => e (deriv f s) := by
  funext s
  change fderiv ℝ (⇑e ∘ f) s 1 = e (fderiv ℝ f s 1)
  rw [e.comp_fderiv]
  rfl

-- First and second derivatives of `s ↦ exp (s • C) (v s)` on an open set.
private theorem hasDerivAt_rotatingTrajectory (C : R3 →L[ℝ] R3) {I : Set ℝ} (hI : IsOpen I)
    {v : ℝ → R3} (hv : DifferentiableOn ℝ v I) (hv' : DifferentiableOn ℝ (deriv v) I) {t : ℝ}
    (ht : t ∈ I) :
    HasDerivAt (fun s => (NormedSpace.exp (s • C) : R3 →L[ℝ] R3) (v s))
        ((NormedSpace.exp (t • C) : R3 →L[ℝ] R3) (C (v t) + deriv v t)) t ∧
      HasDerivAt (deriv fun s => (NormedSpace.exp (s • C) : R3 →L[ℝ] R3) (v s))
        ((NormedSpace.exp (t • C) : R3 →L[ℝ] R3)
          (C (C (v t) + deriv v t) + (C (deriv v t) + deriv (deriv v) t))) t := by
  have hw : ∀ s ∈ I, HasDerivAt (fun s => (NormedSpace.exp (s • C) : R3 →L[ℝ] R3) (v s))
      ((NormedSpace.exp (s • C) : R3 →L[ℝ] R3) (C (v s) + deriv v s)) s := fun s hs =>
    hasDerivAt_exp_smul_apply C ((hv s hs).differentiableAt (hI.mem_nhds hs)).hasDerivAt
  refine ⟨hw t ht, ?_⟩
  have hvt : HasDerivAt v (deriv v t) t := ((hv t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  have hv't : HasDerivAt (deriv v) (deriv (deriv v) t) t :=
    ((hv' t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  have hy : HasDerivAt (fun s => C (v s) + deriv v s) (C (deriv v t) + deriv (deriv v) t) t :=
    HasDerivAt.add (HasFDerivAt.comp_hasDerivAt t C.hasFDerivAt hvt) hv't
  have hg := hasDerivAt_exp_smul_apply C hy
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hI.mem_nhds ht] with s hs
  exact (hw s hs).deriv

private theorem lorentz_iff_rotatingFrame (m c t : ℝ) (b v v' v'' f : R3) :
    (m • (NormedSpace.exp (t • crossCLM (c • b)) : R3 →L[ℝ] R3)
          ((c • b) ⨯₃ ((c • b) ⨯₃ v + v') + ((c • b) ⨯₃ v' + v'')) =
        (NormedSpace.exp (t • crossCLM (c • b)) : R3 →L[ℝ] R3) f +
          (-(2 * m * c)) • ((NormedSpace.exp (t • crossCLM (c • b)) : R3 →L[ℝ] R3)
            ((c • b) ⨯₃ v + v') ⨯₃ b) ↔
      m • v'' = f + m • ((c • b) ⨯₃ ((c • b) ⨯₃ v))) := by
  rw [exp_smul_apply_cross, ← map_smul, ← map_smul, ← map_add,
    (exp_smul_apply_injective _ t).eq_iff,
    ← sub_eq_zero, rotatingFrame_identity, sub_eq_zero]

open EuclideanSpace in
private theorem cross_cross_smul_eq_perp (c : ℝ) (B x : E3) :
    cross (c • B) (cross (c • B) x) =
      (-‖c • B‖ ^ 2) • (x - ((Submodule.span ℝ {B}).orthogonalProjectionOnto x : E3)) := by
  by_cases hB : B = 0
  · subst hB
    simp
  have hB2 : ‖B‖ ^ 2 ≠ 0 := by positivity
  have hcc : cross (c • B) (cross (c • B) x) = ⟪x, c • B⟫_ℝ • (c • B) - ‖c • B‖ ^ 2 • x := by
    rw [← EuclideanSpace.cross_anticomm (cross (c • B) x) (c • B), cross_cross_eq_smul_sub_smul,
      real_inner_self_eq_norm_sq]
    abel
  rw [hcc, ← Submodule.starProjection_apply,
    Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right, real_inner_comm]
  match_scalars
  · field_simp
  · rfl

open EuclideanSpace in
private theorem cross_cross_smul_eq_perp_right (c : ℝ) (B x : E3) :
    cross (cross (c • B) x) B =
      (c * ‖B‖ ^ 2) • (x - ((Submodule.span ℝ {B}).orthogonalProjectionOnto x : E3)) := by
  by_cases hB : B = 0
  · subst hB
    simp
  have hB2 : ‖B‖ ^ 2 ≠ 0 := by positivity
  rw [cross_cross_eq_smul_sub_smul, ← Submodule.starProjection_apply,
    Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm]
  match_scalars
  · rfl
  · field_simp

end MathlibExt.Physics.LarmorTheorem

namespace MathlibExt.Physics

open WantedExt.Physics LarmorTheorem

/-- **Larmor's theorem for an equivariant force.** Let `q ≠ 0`, `m > 0` and let `B` be a
constant magnetic field. Let `U` be invariant under the rotations `larmorRotation B θ` about `B`,
and let `F` commute with them on `U`; `U` need not be open and `F` need not be continuous. On an
open time domain `I`, let `rRot` map `I` into `U`, with `rRot` and its first derivative
differentiable on `I`. Set `ωL = -(q / (2 * m)) • B` and `r(t) = exp(t[ωL]×) rRot(t)`. Then `r`
maps `I` into `U`, `r` and its derivative are differentiable on `I`, and at each `t ∈ I` the
laboratory Lorentz equation `m r'' = F(r) + q r' × B` holds if and only if the rotating
trajectory satisfies the field-free equation plus the correction,
`m rRot'' = F(rRot) + m ωL × (ωL × rRot)`.

The correction is `-m ‖ωL‖² rRot⊥`, where `rRot⊥` is the orthogonal-projection remainder for
`ℝ B`. It points toward the field axis, vanishes exactly on that axis or at zero field, has
magnitude `q² ‖B‖² ‖rRot⊥‖ / (4m)`, and is the sum of the centrifugal force `m ‖ωL‖² rRot⊥` of
the rotating frame and the magnetic force `-2m ‖ωL‖² rRot⊥` on the frame's velocity. Under
`B ↦ ε B` it scales as `ε²`, so it has zero derivative at `ε = 0`. The rotation frequency is
`|q| ‖B‖ / (2m)`, and for `q = -qe` with `qe > 0` the angular velocity is `(qe / (2m)) • B`. -/
public theorem larmor_theorem_of_equivariant {q m : ℝ} (hq : q ≠ 0) (hm : 0 < m)
    (B : EuclideanSpace ℝ (Fin 3)) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (hUrot : ∀ (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), x ∈ U →
      larmorRotation B θ x ∈ U)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hFrot : ∀ (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), x ∈ U →
      F (larmorRotation B θ x) = larmorRotation B θ (F x))
    (I : Set ℝ) (hI : IsOpen I)
    (rRot : ℝ → EuclideanSpace ℝ (Fin 3)) (hrRot : MapsTo rRot I U)
    (hrDiff : DifferentiableOn ℝ rRot I)
    (hrDiff₂ : DifferentiableOn ℝ (deriv rRot) I) :
    let cross : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) := fun x y =>
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (crossProduct ((EuclideanSpace.equiv (Fin 3) ℝ) x)
          ((EuclideanSpace.equiv (Fin 3) ℝ) y))
    let ωL := -(q / (2 * m)) • B
    let r : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => larmorRotation ωL t (rRot t)
    let perp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
      x - (Submodule.span ℝ {B}).orthogonalProjectionOnto x
    let correction : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) := fun b x =>
      let ω := -(q / (2 * m)) • b
      m • cross ω (cross ω x)
    let centrifugal : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x => -(m • cross ωL (cross ωL x))
    let frameMagnetic : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x => q • cross (cross ωL x) B
    MapsTo r I U ∧ DifferentiableOn ℝ r I ∧ DifferentiableOn ℝ (deriv r) I ∧
    (∀ t ∈ I,
      (m • deriv (deriv r) t = F (r t) + q • cross (deriv r t) B ↔
        m • deriv (deriv rRot) t = F (rRot t) + correction B (rRot t))) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3),
      correction B x = (-m * ‖ωL‖ ^ 2) • perp x ∧
      ‖correction B x‖ = q ^ 2 * ‖B‖ ^ 2 * ‖perp x‖ / (4 * m) ∧
      ⟪correction B x, perp x⟫_ℝ ≤ 0 ∧
      (correction B x = 0 ↔ B = 0 ∨ x ∈ Submodule.span ℝ {B}) ∧
      centrifugal x = (m * ‖ωL‖ ^ 2) • perp x ∧
      frameMagnetic x = (-2 * m * ‖ωL‖ ^ 2) • perp x ∧
      correction B x = centrifugal x + frameMagnetic x) ∧
    (∀ (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      correction (ε • B) x = ε ^ 2 • correction B x) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), correction 0 x = 0 ∧
      HasDerivAt (fun ε : ℝ => correction (ε • B) x) 0 0) ∧
    ‖ωL‖ = |q| * ‖B‖ / (2 * m) ∧
    (∀ qe : ℝ, 0 < qe → q = -qe → ωL = (qe / (2 * m)) • B) := by
  intro cross ωL r perp correction centrifugal frameMagnetic
  set e := EuclideanSpace.equiv (Fin 3) ℝ with he
  set c : ℝ := -(q / (2 * m)) with hc
  have hm0 : m ≠ 0 := hm.ne'
  have hqc : q = -(2 * m * c) := by rw [hc]; field_simp
  have hc0 : c ≠ 0 := by rw [hc]; exact neg_ne_zero.mpr (div_ne_zero hq (by positivity))
  have hcross : ∀ x y, cross x y = EuclideanSpace.cross x y := fun _ _ => rfl
  have hecross : ∀ x y, e (cross x y) = e x ⨯₃ e y := fun _ _ => rfl
  have hωL : ωL = c • B := rfl
  have hnorm : ‖ωL‖ = |c| * ‖B‖ := by rw [hωL, norm_smul, Real.norm_eq_abs]
  have hnormsq : ‖ωL‖ ^ 2 = c ^ 2 * ‖B‖ ^ 2 := by rw [hnorm, mul_pow, sq_abs]
  have hrot : ∀ t x, larmorRotation ωL t x = larmorRotation B (c * t) x := fun t x =>
    larmorRotation_smul c B t x
  -- the rotating-frame computation, in coordinates
  set b : R3 := e B with hb
  have ha : e ωL = c • b := by rw [hωL, map_smul]
  set C : R3 →L[ℝ] R3 := crossCLM (c • b) with hC
  set v : ℝ → R3 := fun s => e (rRot s) with hv
  have hvD : DifferentiableOn ℝ v I :=
    (e : E3 →L[ℝ] R3).differentiable.comp_differentiableOn hrDiff
  have hdv : deriv v = fun s => e (deriv rRot s) := deriv_continuousLinearEquiv_comp e rRot
  have hvD' : DifferentiableOn ℝ (deriv v) I := by
    rw [hdv]
    exact (e : E3 →L[ℝ] R3).differentiable.comp_differentiableOn hrDiff₂
  have hddv : deriv (deriv v) = fun s => e (deriv (deriv rRot) s) := by
    rw [hdv]
    exact deriv_continuousLinearEquiv_comp e (deriv rRot)
  set w : ℝ → R3 := fun s => (NormedSpace.exp (s • C) : R3 →L[ℝ] R3) (v s) with hw
  have hrw : r = fun s => e.symm (w s) := by
    funext s
    simp only [r, hw, hv]
    rw [larmorRotation_eq_exp_clm, ha]
  have hdr : deriv r = fun s => e.symm (deriv w s) := by
    rw [hrw]
    exact deriv_continuousLinearEquiv_comp e.symm w
  have hddr : deriv (deriv r) = fun s => e.symm (deriv (deriv w) s) := by
    rw [hdr]
    exact deriv_continuousLinearEquiv_comp e.symm (deriv w)
  have htraj := fun t (ht : t ∈ I) => hasDerivAt_rotatingTrajectory C hI hvD hvD' ht
  -- the correction term and its pieces
  have hperp : ∀ x, perp x = x - ((Submodule.span ℝ {B}).orthogonalProjectionOnto x : E3) :=
    fun _ => rfl
  have hcorr : ∀ x, correction B x = (-m * ‖ωL‖ ^ 2) • perp x := by
    intro x
    change m • cross ωL (cross ωL x) = _
    rw [hcross, hcross, hωL, cross_cross_smul_eq_perp, smul_smul, hperp]
    congr 1
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    change larmorRotation ωL t (rRot t) ∈ U
    rw [hrot]
    exact hUrot _ _ (hrRot ht)
  · intro t ht
    rw [hrw]
    exact (e.symm.differentiableAt.comp t (htraj t ht).1.differentiableAt).differentiableWithinAt
  · intro t ht
    rw [hdr]
    exact (e.symm.differentiableAt.comp t (htraj t ht).2.differentiableAt).differentiableWithinAt
  · intro t ht
    obtain ⟨h1, h2⟩ := htraj t ht
    have hd1 : deriv r t = e.symm ((NormedSpace.exp (t • C) : R3 →L[ℝ] R3)
        (C (v t) + deriv v t)) := by rw [hdr]; exact congrArg e.symm h1.deriv
    have hd2 : deriv (deriv r) t = e.symm ((NormedSpace.exp (t • C) : R3 →L[ℝ] R3)
        (C (C (v t) + deriv v t) + (C (deriv v t) + deriv (deriv v) t))) := by
      rw [hddr]; exact congrArg e.symm h2.deriv
    have hFr : F (r t) = e.symm ((NormedSpace.exp (t • C) : R3 →L[ℝ] R3) (e (F (rRot t)))) := by
      change F (larmorRotation ωL t (rRot t)) = _
      rw [hrot, hFrot _ _ (hrRot ht), ← hrot, larmorRotation_eq_exp_clm, ha]
    have hcorr' : e (correction B (rRot t)) = m • ((c • b) ⨯₃ ((c • b) ⨯₃ v t)) := by
      change e (m • cross ωL (cross ωL (rRot t))) = _
      rw [map_smul, hecross, hecross, ha]
    rw [hd2, hd1, hFr, ← e.injective.eq_iff, ← e.injective.eq_iff (a := m • deriv (deriv rRot) t)]
    simp only [map_add e, map_smul e, ContinuousLinearEquiv.apply_symm_apply, hecross]
    rw [hcorr', hddv, hdv, hqc]
    exact lorentz_iff_rotatingFrame m c t b (v t) (e (deriv rRot t)) (e (deriv (deriv rRot) t))
      (e (F (rRot t)))
  · intro x
    have hcent : centrifugal x = (m * ‖ωL‖ ^ 2) • perp x := by
      change -(m • cross ωL (cross ωL x)) = _
      rw [hcross, hcross, hωL, cross_cross_smul_eq_perp, smul_smul, hperp, ← neg_smul]
      congr 1
      ring
    have hframe : frameMagnetic x = (-2 * m * ‖ωL‖ ^ 2) • perp x := by
      change q • cross (cross ωL x) B = _
      rw [hcross, hcross, hωL, cross_cross_smul_eq_perp_right, smul_smul, hperp, hnormsq, hqc]
      congr 1
      ring
    refine ⟨hcorr x, ?_, ?_, ?_, hcent, hframe, ?_⟩
    · rw [hcorr x, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by nlinarith [sq_nonneg ‖ωL‖]),
        hnormsq, hqc]
      field_simp
      ring
    · rw [hcorr x, real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖ωL‖]) (sq_nonneg _)
    · rw [hcorr x, smul_eq_zero]
      refine or_congr ?_ ?_
      · rw [hnormsq]
        constructor
        · intro h
          have : ‖B‖ ^ 2 = 0 := by
            have := mul_eq_zero.mp h
            rcases this with h' | h'
            · exact absurd h' (by nlinarith)
            · rcases mul_eq_zero.mp h' with h'' | h''
              · exact absurd h'' (pow_ne_zero 2 hc0)
              · exact h''
          exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
        · intro h
          simp [h]
      · rw [hperp, sub_eq_zero, eq_comm]
        exact Submodule.starProjection_eq_self_iff
    · rw [hcorr x, hcent, hframe, ← add_smul]
      congr 1
      ring
  · intro ε x
    change m • cross (c • (ε • B)) (cross (c • (ε • B)) x) =
      ε ^ 2 • (m • cross (c • B) (cross (c • B) x))
    simp only [hcross, map_smul, LinearMap.smul_apply, smul_smul]
    congr 1
    ring
  · intro x
    have hz : correction 0 x = 0 := by
      change m • cross (c • (0 : E3)) (cross (c • (0 : E3)) x) = 0
      simp [hcross]
    refine ⟨hz, ?_⟩
    have hfun : (fun ε : ℝ => correction (ε • B) x) = fun ε => ε ^ 2 • correction B x := by
      funext ε
      change m • cross (c • (ε • B)) (cross (c • (ε • B)) x) =
        ε ^ 2 • (m • cross (c • B) (cross (c • B) x))
      simp only [hcross, map_smul, LinearMap.smul_apply, smul_smul]
      congr 1
      ring
    rw [hfun]
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).smul_const (correction B x)
  · rw [hnorm, hc, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * m)]
    ring
  · intro qe _ hqe
    change -(q / (2 * m)) • B = _
    rw [hqe, neg_div, neg_neg]

end MathlibExt.Physics

namespace WantedExt.Physics

-- `MathlibExt.Physics.larmor_theorem_of_equivariant` proves this without `hU` and `hF`.
set_option linter.unusedVariables false in
/-- Larmor's theorem for a nonzero charge `q` of positive mass `m` in a constant magnetic
field `B` and a continuous, axially equivariant force on an open rotation-invariant domain `U`.
The ambient function `F` is used only on `U`. Rotations about `B` are parametrized by
`exp(θ[B]×)`; for `B = 0` this family is the identity and imposes no symmetry restriction.

On any open time domain `I`, `rRot` and its first derivative are differentiable; continuity
of the second derivative is not assumed. Set `ωL = -(q / (2 * m)) • B` and
`r(t) = exp(t[ωL]×) rRot(t)`. The laboratory Lorentz equation holds if and only if the
rotating trajectory satisfies the field-free equation plus `m ωL × (ωL × rRot)`.

The correction is `-m ‖ωL‖² rRot⊥`, points toward the field axis, vanishes on that axis,
and has magnitude `q² ‖B‖² ‖rRot⊥‖ / (4m)`. Here the perpendicular component is the
orthogonal-projection remainder for `ℝ B`, so at zero field it is the entire vector.
The correction combines outward centrifugal force with the inward magnetic force on the
frame's velocity. Under `B ↦ ε B` it scales exactly as `ε²` and has zero derivative at
`ε = 0`: this is the first-order field-free interpretation, with the quadratic correction
retained in the exact equation. The rotation frequency is `|q| ‖B‖ / (2m)`; for an electron
with `q = -qe`, its angular velocity is `(qe / (2m)) • B`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume II, New Millennium Edition, Basic Books (2010), Section 34-5, Eqs. (34.18)–(34.22),
https://www.feynmanlectures.caltech.edu/II_34.html. This section gives the weak-field
cancellation for a central force; it does not derive the exact quadratic remainder or state
the extension to an arbitrary axially equivariant force on an open domain. -/
@[nolint unusedArguments]
public theorem larmor_theorem {q m : ℝ} (hq : q ≠ 0) (hm : 0 < m)
    (B : EuclideanSpace ℝ (Fin 3)) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (hU : IsOpen U)
    (hUrot : ∀ (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), x ∈ U →
      larmorRotation B θ x ∈ U)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hF : ContinuousOn F U)
    (hFrot : ∀ (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), x ∈ U →
      F (larmorRotation B θ x) = larmorRotation B θ (F x))
    (I : Set ℝ) (hI : IsOpen I)
    (rRot : ℝ → EuclideanSpace ℝ (Fin 3)) (hrRot : MapsTo rRot I U)
    (hrDiff : DifferentiableOn ℝ rRot I)
    (hrDiff₂ : DifferentiableOn ℝ (deriv rRot) I) :
    let cross : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) := fun x y =>
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (crossProduct ((EuclideanSpace.equiv (Fin 3) ℝ) x)
          ((EuclideanSpace.equiv (Fin 3) ℝ) y))
    let ωL := -(q / (2 * m)) • B
    let r : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => larmorRotation ωL t (rRot t)
    let perp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
      x - (Submodule.span ℝ {B}).orthogonalProjectionOnto x
    let correction : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) := fun b x =>
      let ω := -(q / (2 * m)) • b
      m • cross ω (cross ω x)
    let centrifugal : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x => -(m • cross ωL (cross ωL x))
    let frameMagnetic : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x => q • cross (cross ωL x) B
    MapsTo r I U ∧ DifferentiableOn ℝ r I ∧ DifferentiableOn ℝ (deriv r) I ∧
    (∀ t ∈ I,
      (m • deriv (deriv r) t = F (r t) + q • cross (deriv r t) B ↔
        m • deriv (deriv rRot) t = F (rRot t) + correction B (rRot t))) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3),
      correction B x = (-m * ‖ωL‖ ^ 2) • perp x ∧
      ‖correction B x‖ = q ^ 2 * ‖B‖ ^ 2 * ‖perp x‖ / (4 * m) ∧
      ⟪correction B x, perp x⟫_ℝ ≤ 0 ∧
      (correction B x = 0 ↔ B = 0 ∨ x ∈ Submodule.span ℝ {B}) ∧
      centrifugal x = (m * ‖ωL‖ ^ 2) • perp x ∧
      frameMagnetic x = (-2 * m * ‖ωL‖ ^ 2) • perp x ∧
      correction B x = centrifugal x + frameMagnetic x) ∧
    (∀ (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      correction (ε • B) x = ε ^ 2 • correction B x) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), correction 0 x = 0 ∧
      HasDerivAt (fun ε : ℝ => correction (ε • B) x) 0 0) ∧
    ‖ωL‖ = |q| * ‖B‖ / (2 * m) ∧
    (∀ qe : ℝ, 0 < qe → q = -qe → ωL = (qe / (2 * m)) • B) :=
  MathlibExt.Physics.larmor_theorem_of_equivariant hq hm B U hUrot F hFrot I hI rRot hrRot hrDiff
    hrDiff₂

end WantedExt.Physics
