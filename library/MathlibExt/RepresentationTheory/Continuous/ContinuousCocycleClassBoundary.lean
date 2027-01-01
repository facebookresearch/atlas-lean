/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua
-/
module

public import MathlibExt.RepresentationTheory.Continuous.ContinuousCocycleRepresentative

/-!
# Extracting an inhomogeneous coboundary from a zero continuous class

For a continuous inhomogeneous one-cocycle, vanishing of the distinguished
rank-one class in continuous `H¹` produces an explicit coefficient whose
coboundary is that cocycle.  This is the elementwise form of
`rankOne_zeroClass_eq_boundary`.  The homogeneous-cycle corollary applies this
extraction directly to a zero class represented by a degree-one cycle.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory TopRep ContRepresentation

universe u v w

namespace ContinuousCohomology

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ContinuousAdd k] [ContinuousSMul k k]

/-- If the distinguished rank-one continuous cohomology class of an
inhomogeneous one-cocycle is zero, then the cocycle is the explicit
inhomogeneous coboundary of a coefficient element. -/
theorem exists_coefficient_of_oneCohomClassMor_apply_one_eq_zero
    (X : TopRep.{max v u w} k G) (c : G → X)
    (hcocycle : ∀ g h : G, c (g * h) = X.ρ g (c h) + c g)
    (hcont : Continuous (fun p : G × G => X.ρ p.1 (c (p.1⁻¹ * p.2))))
    (hzero : oneCohomClassMor.{u, v, w} X c hcocycle hcont
      (ULift.up (1 : k)) = 0) :
    ∃ x : X, ∀ g : G, c g = X.ρ g x - x := by
  let _ : ContinuousSMul k (ULift.{max v u w, u} k) :=
    ContinuousLinearEquiv.ulift.continuousSMul
  let K := TopRep.homogeneousCochains.{u, v, max u w} X
  let y := homOneCochain.{u, v, max u w} X c hcont
  let z : TopModuleCat.of k (ULift.{max v u w, u} k) ⟶ K.X 1 :=
    TopModuleCat.ofHom
      ((ContinuousLinearMap.toSpanSingleton k y).comp
        (ContinuousLinearEquiv.ulift :
          ULift.{max v u w, u} k ≃L[k] k).toContinuousLinearMap)
  have hz : z ≫ K.d 1 2 = 0 := by
    ext r
    change (K.d 1 2).hom (r.down • y) = 0
    rw [map_smul,
      homOneCochain_mem_ker.{u, v, max u w} X c hcocycle hcont, smul_zero]
  have hzeroMor : oneCohomClassMor.{u, v, w} X c hcocycle hcont = 0 := by
    ext r
    have hr : r.down •
        (ULift.up.{max v u w, u} (1 : k) : ULift.{max v u w, u} k) = r := by
      apply ULift.ext
      change r.down • (1 : k) = r.down
      rw [smul_eq_mul, mul_one]
    conv_lhs => rw [← hr]
    rw [map_smul, hzero, smul_zero]
    rfl
  have hzero' : K.liftCycles z 2 (by simp) hz ≫ K.homologyπ 1 = 0 := by
    simpa [oneCohomClassMor, oneCocycleMor, z, K, y] using hzeroMor
  obtain ⟨w, hw⟩ :=
    rankOne_zeroClass_eq_boundary.{u, v, w} X y hz hzero'
  let x0 : K.X 0 := w.hom (ULift.up (1 : k))
  let x : X := x0.val 1
  have hx0_orbit (g : G) : x0.val g = X.ρ g x := by
    have hinv := (mem_invariants x0.val).mp x0.property g
    have hvalue := DFunLike.congr_fun hinv g
    change X.ρ g (x0.val (g⁻¹ * g)) = x0.val g at hvalue
    simpa [x] using hvalue.symm
  have hy_boundary : y = (K.d 0 1).hom x0 := by
    have hvalue := ConcreteCategory.congr_hom hw (ULift.up (1 : k))
    change (1 : k) • y = (K.d 0 1).hom x0 at hvalue
    simpa using hvalue
  refine ⟨x, fun g => ?_⟩
  have hvalue := congrArg (fun t : K.X 1 => t.val 1 g) hy_boundary
  have hd : ((K.d 0 1).hom x0).val 1 g = x0.val g - x0.val 1 := by
    rw [TopRep.homogeneousCochains.d_apply]
    simp [TopRep.d_succ, TopRep.d_zero, TopRep.hom_sub,
      ContIntertwiningMap.sub_apply]
  rw [homOneCochain_val_apply.{u, v, max u w}, hd] at hvalue
  have hvalue' : c g = x0.val g - x0.val 1 := by
    simpa only [inv_one, one_mul, map_one, one_apply_eq_self]
      using hvalue
  calc
    c g = x0.val g - x0.val 1 := hvalue'
    _ = X.ρ g x - x := by rw [hx0_orbit]

/-- A zero degree-one class represented by a homogeneous continuous cycle
has an explicit inhomogeneous boundary coefficient. -/
theorem exists_coefficient_of_degreeOneπ_eq_zero
    [LocallyCompactSpace G]
    (X : TopRep.{max v u w} k G)
    (z : ContinuousCohomology.cocycles.{u, v, max u w} X 1)
    (hz : ContinuousCohomology.π.{u, v, max u w} X 1 z = 0) :
    ∃ x : X, ∀ g : G,
      inhomogeneousOneCocycle X z g = X.ρ g x - x := by
  let c := inhomogeneousOneCocycle X z
  have hcocycle : ∀ g h : G, c (g * h) = X.ρ g (c h) + c g :=
    inhomogeneousOneCocycle_cocycle X z
  have hcont : Continuous (fun p : G × G =>
      X.ρ p.1 (c (p.1⁻¹ * p.2))) := by
    let K := TopRep.homogeneousCochains.{u, v, max u w} X
    let f := (K.iCycles 1).hom z
    have heq : (fun p : G × G => X.ρ p.1 (c (p.1⁻¹ * p.2))) =
        (fun p : G × G => f.val p.1 p.2) := by
      funext p
      exact inhomogeneousOneCocycle_homogeneous_value X z p.1 p.2
    rw [heq]
    exact ContinuousMap.continuous_uncurry_of_continuous f.val
  have hcycle := oneCocycleMor_apply_one_eq_of_eq_inhomogeneousOneCocycle.{u, v, w}
    X z c hcocycle hcont (fun _ => rfl)
  have hclass : oneCohomClassMor.{u, v, w} X c hcocycle hcont
      (ULift.up (1 : k)) = 0 := by
    change ContinuousCohomology.π.{u, v, max u w} X 1
        (oneCocycleMor.{u, v, w} X c hcocycle hcont
          (ULift.up (1 : k))) = 0
    rw [hcycle]
    exact hz
  exact exists_coefficient_of_oneCohomClassMor_apply_one_eq_zero.{u, v, w}
    X c hcocycle hcont hclass

end ContinuousCohomology
