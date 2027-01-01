/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.AxisCircleHomology
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Product
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Tactic

/-! # Coordinate maps on the homology of the torus and its axes -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Function Topology ZeroObject
open GridComb (axis)
namespace AxisPowerTorus
local notation "axes" => CyclicWedgeCover.base (0 : UnitAddCircle)

private def round : UnitAddCircle ≃ₜ TopCat.sphere.{0} 1 := by
  let L := Complex.orthonormalBasisOneI.repr
  let e : Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    L.toHomeomorph.subtype (fun x ↦ by
      change x ∈ Metric.sphere (0:ℂ) 1 ↔ L x ∈ Metric.sphere 0 1
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, L.norm_map])
  exact ((AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).trans e).trans Homeomorph.ulift.symm
private def circleValue (k : ℕ) : singularHomologyℤ k (TopCat.of UnitAddCircle) ≅
    (if k = 0 ∨ k = 1 then AddCommGrpCat.of ℤ else 0) :=
  (singularHomologyℤFunctor k).mapIso (TopCat.isoOfHomeo round) ≪≫
    singularHomologySphereIntegralIso 1 k ≪≫ eqToIso (by simp)
private def torusSplit (k : ℕ) :
    singularHomologyℤ (1+k) (TopCat.of (UnitAddCircle × UnitAddCircle)) ≅
      singularHomologyℤ (1+k) (TopCat.of UnitAddCircle) ⊞ singularHomologyℤ k
        (TopCat.of UnitAddCircle) :=
  (singularHomologyℤFunctor _).mapIso (TopCat.isoOfHomeo
    ((Homeomorph.refl UnitAddCircle).prodCongr round)) ≪≫
    (SphereProduct.singularSplitting (AddCommGrpCat.of ℤ) 1 k).app (TopCat.of UnitAddCircle)
public theorem frame_high (k : ℕ) (hk : 2 ≤ k) : IsZero (singularHomologyℤ k (TopCat.of axes)) := by
  have hz : IsZero (singularHomologyℤ k (TopCat.of UnitAddCircle)) := by
    exact (isZero_zero _).of_iso ((circleValue k) ≪≫ eqToIso (ite_eq_right (by omega)))
  have iso := axes_homology k (by omega : 0 < k)
  let F := singularHomologyℤFunctor k
  let q := biprod.desc (F.map (TopCat.ofHom (axis false))) (F.map (TopCat.ofHom (axis true)))
  have iq : IsIso q := iso
  exact ((biprod_isZero_iff _ _).mpr ⟨hz, hz⟩).of_iso (asIso q).symm
public theorem torus_high (k : ℕ) (hk : 3 ≤ k) : IsZero (singularHomologyℤ k (TopCat.of
    (UnitAddCircle × UnitAddCircle))) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
  have c (i : ℕ) (h : 2 ≤ i) : IsZero (singularHomologyℤ i (TopCat.of UnitAddCircle)) :=
    (isZero_zero _).of_iso ((circleValue i) ≪≫ eqToIso (ite_eq_right (by omega)))
  exact ((biprod_isZero_iff _ _).mpr ⟨c _ (by omega), c _ (by omega)⟩).of_iso (torusSplit l)
public def torus_two : singularHomologyℤ 2 (TopCat.of
    (UnitAddCircle × UnitAddCircle)) ≅ AddCommGrpCat.of ℤ := by
  have z : IsZero (singularHomologyℤ 2 (TopCat.of UnitAddCircle)) :=
    (isZero_zero _).of_iso ((circleValue 2) ≪≫ eqToIso (ite_eq_right (by decide)))
  exact torusSplit 1 ≪≫ (isoZeroBiprod z).symm ≪≫ circleValue 1 ≪≫ eqToIso (ite_eq_left
    (Or.inr rfl))

private def circleOne :=
  (circleValue 1 ≪≫ eqToIso (ite_eq_left (Or.inr rfl))).addCommGroupIsoToAddEquiv
private def torusOne :=
  (torusSplit 0 ≪≫ biprod.mapIso (circleValue 1 ≪≫ eqToIso (ite_eq_left (Or.inr rfl)))
  (circleValue 0 ≪≫ eqToIso (ite_eq_left
    (Or.inl rfl))) ≪≫ AddCommGrpCat.biprodIsoProd _ _).addCommGroupIsoToAddEquiv

private def push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :=
  ((singularHomologyℤFunctor 1).map (TopCat.ofHom f)).hom
private lemma comp_push {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] (g : C(Y, B)) (f : C(X, Y)) (x) : push (g.comp f) x = push g (push f x) :=
  ConcreteCategory.congr_hom ((singularHomologyℤFunctor 1).map_comp (TopCat.ofHom f)
    (TopCat.ofHom g)) x
private lemma id_push {X : Type} [TopologicalSpace X] (x) : push (ContinuousMap.id X) x = x :=
  ConcreteCategory.congr_hom ((singularHomologyℤFunctor 1).map_id (TopCat.of X)) x
private lemma const_push (x) : push (ContinuousMap.const UnitAddCircle
    (0 : UnitAddCircle)) x = 0 := by
  let a := ContinuousMap.const UnitAddCircle PUnit.unit
  let b := ContinuousMap.const PUnit (0 : UnitAddCircle)
  change push (b.comp a) x = 0; rw [comp_push]
  have h := isZero_singularHomologyℤ_punit 1 one_ne_zero
  have z : push a x = 0 :=
    ConcreteCategory.congr_hom (h.eq_of_tgt ((singularHomologyℤFunctor 1).map (TopCat.ofHom a)) 0) x
  rw [z, map_zero]
private def incl (b : Bool) :=
  if b then (ContinuousMap.const UnitAddCircle (0 : UnitAddCircle)).prodMk
  (ContinuousMap.id UnitAddCircle) else (ContinuousMap.id UnitAddCircle).prodMk (.const _ 0)
private lemma incl_eq (b : Bool) : (ContinuousMap.subtypeVal axes).comp (axis b) = incl b := by
  cases b <;> apply ContinuousMap.ext <;> intro x
  · exact axis_false x
  · exact axis_true x
private def projections :=
  (push (ContinuousMap.fst : C(UnitAddCircle × UnitAddCircle, UnitAddCircle))).prod (push
    ContinuousMap.snd)
private lemma axes_pair (x y) : projections (push (incl false) x + push (incl true) y) =
    (x, y) := by
  apply Prod.ext <;> dsimp only [projections, AddMonoidHom.prod_apply] <;> rw
    [map_add, ← comp_push, ← comp_push]
  · exact (congrArg₂ (·+·) (id_push x) (const_push y)).trans (add_zero _)
  · exact (congrArg₂ (·+·) (const_push x) (id_push y)).trans (zero_add _)
-- Both axis projections together are split surjective between two copies of ℤ²,
-- hence injective. No naturality of an arbitrarily chosen generator is needed.
private lemma proj_inj : Injective projections := by
  let e := torusOne.trans (circleOne.prodCongr circleOne).symm
  let u := (projections.comp e.symm.toAddMonoidHom).toIntLinearMap
  have : IsNoetherianRing ℤ := PrincipalIdealRing.isNoetherianRing
  have :=
    (circleOne.prodCongr circleOne).toIntLinearEquiv.isNoetherian_iff.mpr
    (inferInstance : IsNoetherian ℤ (ℤ × ℤ))
  have sur : Surjective u := fun ⟨x, y⟩ ↦ ⟨e (push (incl false) x + push (incl true) y), by
    change projections (e.symm (e _)) = _; rw [e.symm_apply_apply, axes_pair]⟩
  intro a b h; apply e.injective; apply IsNoetherian.injective_of_surjective_endomorphism u sur
  change projections (e.symm (e a)) = projections (e.symm (e b))
  simpa using h
private def addTurns : C(UnitAddCircle × UnitAddCircle, UnitAddCircle) :=
  ⟨fun z ↦ z.1+z.2, continuous_add⟩
private def times (n : ℕ) : C(UnitAddCircle, UnitAddCircle) := ⟨fun x ↦ n • x, by fun_prop⟩
private lemma sum_push (a) : push addTurns a = (projections a).1 + (projections a).2 := by
  have eq := proj_inj (axes_pair (projections a).1 (projections a).2)
  conv_lhs => rw [← eq]
  rw [map_add, ← comp_push, ← comp_push]
  have l : addTurns.comp (incl false) = .id _ := by ext x; exact add_zero x
  have r : addTurns.comp (incl true) = .id _ := by ext x; exact zero_add x
  rw [l, r, id_push, id_push]
private lemma times_push (n : ℕ) (x) : push (times n) x = n • x := by
  induction n with
  | zero => rw [show times 0 = ContinuousMap.const _
    (0:UnitAddCircle) by ext; exact zero_smul .., const_push, zero_smul]
  | succ n ih =>
    let f := (times n).prodMk (ContinuousMap.id UnitAddCircle)
    have eq : times (n+1) = addTurns.comp f := by ext; exact succ_nsmul ..
    rw [eq, comp_push, sum_push]
    change push ContinuousMap.fst (push f x) + push ContinuousMap.snd (push f x) = _
    rw [← comp_push, ← comp_push]
    exact (congrArg₂ (·+·) ih (id_push x)).trans (succ_nsmul x n).symm

private def frameGenerators :=
  biprod.desc ((singularHomologyℤFunctor 1).map (TopCat.ofHom (axis false)))
  ((singularHomologyℤFunctor 1).map (TopCat.ofHom (axis true)))
private def generators := (AddCommGrpCat.biprodIsoProd _ _).inv ≫ frameGenerators
private lemma gen_eval (x y) : generators (x, y) = push (axis false) x + push (axis true) y :=
  ConcreteCategory.congr_hom (AddCommGrpCat.biprodIsoProd_inv_comp_desc _ _) (x, y)
private lemma generators_iso : IsIso generators := by
  have : IsIso frameGenerators := axes_homology 1 one_pos
  unfold generators; infer_instance
public theorem torus_frame_first : IsIso ((singularHomologyℤFunctor 1).map
    (TopCat.ofHom (ContinuousMap.subtypeVal axes))) := by
  have := generators_iso
  have sur := (ConcreteCategory.bijective_of_isIso generators).surjective
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro a b h; obtain ⟨⟨x, y⟩, rfl⟩ := sur a; obtain ⟨⟨u, v⟩, rfl⟩ := sur b
    change push (ContinuousMap.subtypeVal axes) _ = push (ContinuousMap.subtypeVal axes) _ at h
    rw [gen_eval, gen_eval, map_add, map_add, ← comp_push, ← comp_push, ← comp_push, ← comp_push,
      incl_eq, incl_eq] at h
    have eq := (axes_pair x y).symm.trans ((congrArg projections h).trans (axes_pair u v))
    exact congrArg generators eq
  · intro z; refine ⟨generators (projections z), ?_⟩
    change push (ContinuousMap.subtypeVal axes)
      (generators ((projections z).1, (projections z).2)) = z
    rw [gen_eval, map_add, ← comp_push, ← comp_push, incl_eq, incl_eq]
    exact proj_inj (axes_pair ..)

public def frameCoordinates : singularHomologyℤ 1 (TopCat.of axes) ≃+ ℤ × ℤ := by
  have := generators_iso
  exact (asIso generators).addCommGroupIsoToAddEquiv.symm.trans (circleOne.prodCongr circleOne)
/-- **The two axis circles specify the two integer coordinates of first homology.**
Under one identification of circle homology with the integers, the horizontal inclusion
sends $u$ to $(u, 0)$ and the vertical inclusion sends it to $(0, u)$.

Source: Derived for the quotient in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 9(d), p. 156. -/
public theorem axes_coordinates : ∃ c : singularHomologyℤ 1 (TopCat.of UnitAddCircle) ≃+ ℤ,
    ∀ u, frameCoordinates (((singularHomologyℤFunctor 1).map (TopCat.ofHom (axis false))) u) =
      (c u, 0) ∧
      frameCoordinates (((singularHomologyℤFunctor 1).map (TopCat.ofHom (axis true))) u) =
        (0, c u) := by
  have := generators_iso
  have ev (x y) : frameCoordinates (generators (x, y)) = (circleOne x, circleOne y) := by
    exact congrArg (circleOne.prodCongr circleOne)
      ((asIso generators).addCommGroupIsoToAddEquiv.symm_apply_apply (x, y))
  refine ⟨circleOne, fun u ↦ ?_⟩; have a := ev u 0; have b := ev 0 u
  rw [gen_eval, map_zero, add_zero, map_zero] at a
  rw [gen_eval, map_zero, zero_add, map_zero] at b
  exact ⟨a, b⟩

public theorem frame_powers (m n : ℕ) (v) : frameCoordinates (((singularHomologyℤFunctor 1).map
    (TopCat.ofHom (axesPower m n))) v) = (m • (frameCoordinates v).1, n •
      (frameCoordinates v).2) := by
  have := generators_iso
  obtain ⟨⟨x, y⟩, rfl⟩ := (ConcreteCategory.bijective_of_isIso generators).surjective v
  have ev (x y) : frameCoordinates (generators (x, y)) = (circleOne x, circleOne y) :=
    congrArg (circleOne.prodCongr circleOne)
      ((asIso generators).addCommGroupIsoToAddEquiv.symm_apply_apply (x, y))
  have l : (axesPower m n).comp (axis false) = (axis false).comp (times m) := by
    apply ContinuousMap.ext; intro x; apply Subtype.ext
    change (axesPower m n (axis false x)).val = (axis false (times m x)).val
    rw [axesPower_val, axis_false, axis_false]; exact Prod.ext rfl (smul_zero _)
  have r : (axesPower m n).comp (axis true) = (axis true).comp (times n) := by
    apply ContinuousMap.ext; intro x; apply Subtype.ext
    change (axesPower m n (axis true x)).val = (axis true (times n x)).val
    rw [axesPower_val, axis_true, axis_true]; exact Prod.ext (smul_zero _) rfl
  have step : push (axesPower m n) (generators (x, y)) = generators (m • x, n • y) := by
    rw [gen_eval, gen_eval, map_add, ← comp_push, ← comp_push, l, r, comp_push, comp_push,
      times_push, times_push]
  change frameCoordinates (push _ _) = _; rw [step, ev, ev]
  exact Prod.ext (map_nsmul ..) (map_nsmul ..)

end AxisPowerTorus
end
