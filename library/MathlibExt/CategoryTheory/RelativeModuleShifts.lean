/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleCone
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Lifting homogeneous cocycles of right DG modules

A simultaneous shift of complexes changes the sign of the Hom differential. Twisting
each action by the Koszul sign makes these shifts into right modules. We shift both
ends of a trivial fibration and use the ordinary lifting property of a cofibrant
source to lift action-compatible cocycles of any degree.
-/
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open CochainComplex CochainComplex.HomComplex

noncomputable section

namespace MathlibExt.CategoryTheory.RelativeModuleShifts

universe u

variable {k : Type u} [Field k] {C : DGCat k} {M N P : RightModule k C}

/-- Assemble a family of cochain maps of right DG module values over a field by
`DGNatTrans.ofDGApp` when the maps intertwine every homogeneous action in every degree. -/
public def assemble (f : ∀ x, M.toEnrichedFunctor.obj x ⟶ N.toEnrichedFunctor.obj x)
    (hf : ∀ {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y) (r s : ℤ) (h : r + p = s),
      (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h ≫ (f y).f s =
        (f x).f r ≫ (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h) : M ⟶ N :=
  DGNatTrans.ofDGApp (fun x => Cochain.ofHom (f x))
    (fun x => (mem_dgCycles k).2 ((dgDifferential_linearHomComplex k 0 _).trans (δ_ofHom _)))
    (by
      intro x y p a
      apply Cochain.ext
      intro r s h
      rw [dgComp_v k _ _ (add_zero p) r s s h (add_zero s),
        dgComp_v k _ _ (zero_add p) r r s (add_zero r) h]
      simpa only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul, Cochain.ofHom_v] using
        hf a r s h)

/-- The cochain map at each object of a family assembled from action-compatible maps
of right DG modules over a field is the given map. -/
public theorem component_assemble (f : ∀ x, M.toEnrichedFunctor.obj x ⟶ N.toEnrichedFunctor.obj x)
    (hf) (x : Cᵒᵖ) : moduleComponent (assemble (M := M) (N := N) f hf) x = f x := by
  ext i : 1
  rw [moduleComponent_f, assemble]
  generalize_proofs
  rw [DGNatTrans.dgApp_ofDGApp] <;> first | rfl | assumption

/-- Twist the simultaneous shift of a degree-`p` cochain of complexes over a field by
`(-1)^(n*p)`, using `Cochain.shiftLinearMap`. -/
@[expose] public def signedShift (X Y : Cochains k) (n p : ℤ) :
    DGHom k p X Y →ₗ[k] DGHom k p (X⟦n⟧) (Y⟦n⟧) :=
  (n * p).negOnePow • Cochain.shiftLinearMap k X Y p n

private theorem signedShift_apply (X Y : Cochains k) (n p : ℤ) (a : DGHom k p X Y) :
    signedShift X Y n p a = (n * p).negOnePow • (a : Cochain X Y p).shift n := rfl

/-- Shift every value of a right DG module over a field by `n`, using `Cochain.shiftLinearMap`
and the sign `(-1)^(n*p)` on arrows of degree `p`. -/
@[expose] public def regrade (M : RightModule k C) (n : ℤ) : RightModule k C :=
  ⟨EnrichedFunctor.ofDGMap (fun x => (M.toEnrichedFunctor.obj x)⟦n⟧)
    (fun {_ _} p => (signedShift _ _ n p).comp (M.toEnrichedFunctor.dgMap p))
    (by
      intro x y p a
      simp only [LinearMap.comp_apply, signedShift_apply, EnrichedFunctor.dgMap_dgDifferential,
        dgDifferential_linearHomComplex, δ_units_smul, Cochain.δ_shift,
        mul_add, mul_one, Int.negOnePow_add, mul_smul])
    (by
      intro x
      simp only [LinearMap.comp_apply, signedShift_apply, EnrichedFunctor.dgMap_dgId,
        dgId_linearHomComplex, mul_zero, Int.negOnePow_zero, one_smul]
      apply Cochain.ext
      intro i j h
      obtain rfl : i = j := by omega
      rw [Cochain.shift_v', Cochain.ofHom_v, Cochain.ofHom_v, HomologicalComplex.id_f,
        HomologicalComplex.id_f]
      rfl)
    (by
      intro x y z p q t a b h
      subst t
      simp only [LinearMap.comp_apply, signedShift_apply, EnrichedFunctor.dgMap_dgComp,
        dgComp_linearHomComplex, Cochain.shift_units_smul, Cochain.units_smul_comp,
        Cochain.comp_units_smul, mul_add, Int.negOnePow_add, mul_smul]
      rw [smul_comm (n * q).negOnePow (p * q).negOnePow,
        smul_comm (n * p).negOnePow (p * q).negOnePow,
        smul_comm (n * p).negOnePow (n * q).negOnePow]
      apply Cochain.ext
      intro r s hrs
      simp only [Cochain.units_smul_v, Cochain.shift_v',
        Cochain.comp_v _ _ (show p + q = p + q from rfl) r (r + p) s rfl (by omega),
        Cochain.comp_v _ _ (show p + q = p + q from rfl) (r + n) (r + p + n) (s + n)
          (by omega) (by omega)])⟩

/-- The degree-`p` action at degrees `r` and `s = r + p` on the shift by `n` of a right
DG module over a field is the action at `r + n` and `s + n`, times `(-1)^(n*p)`. -/
public theorem regrade_action (M : RightModule k C) (n : ℤ) {x y : Cᵒᵖ} {p : ℤ}
    (a : DGHom k p x y) (r s : ℤ) (h : r + p = s) :
    ((regrade M n).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h =
      (n * p).negOnePow • (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v
        (r + n) (s + n) (by omega) := by
  dsimp only [regrade]
  generalize_proofs
  rw [EnrichedFunctor.dgMap_ofDGMap, LinearMap.comp_apply, signedShift_apply,
    Cochain.units_smul_v, Cochain.shift_v'] <;> assumption

/-- The compatibility condition for a family of degree-`n` cochains of right DG modules
over a field. The components intertwine each degree-`p` arrow up to the sign `(-1)^(n*p)`. -/
@[expose] public def Compatible (M N : RightModule k C) (n : ℤ)
    (z : ∀ x, Cochain (M.toEnrichedFunctor.obj x) (N.toEnrichedFunctor.obj x) n) : Prop :=
  ∀ {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y) (r s : ℤ) (h : r + p = s),
    (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h ≫ (z y).v s (s + n) rfl =
      (n * p).negOnePow • ((z x).v r (r + n) rfl ≫
        (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v (r + n) (s + n) (by omega))

/-- Evaluate `Cocycle.equivHomShift_symm_apply` in the native shifted degree. -/
private theorem toShift_f {X Y : Cochains k} {n : ℤ} (z : Cocycle X Y n) (r : ℤ) :
    (Cocycle.equivHomShift.symm z).f r = z.val.v r (r + n) rfl := by
  simp [Cocycle.equivHomShift_symm_apply, Cochain.rightShift_v _ _ _ _ r r (add_zero r)
    (r + n) rfl, shiftFunctorObjXIso]

/-- Lift a compatible family of degree-`n` cocycles out of a cofibrant right DG module
over a field along any module trivial fibration, retaining compatibility at every object. -/
public theorem liftClosed (hM : IsCofibrantModule M) (q : N ⟶ P)
    (hq : IsModuleTrivialFibration q) (n : ℤ)
    (z : ∀ x, Cocycle (M.toEnrichedFunctor.obj x) (P.toEnrichedFunctor.obj x) n)
    (hz : Compatible M P n (fun x => (z x).val)) :
    ∃ w : ∀ x, Cocycle (M.toEnrichedFunctor.obj x) (N.toEnrichedFunctor.obj x) n,
      Compatible M N n (fun x => (w x).val) ∧
      ∀ x, (w x).postcomp (moduleComponent q x) = z x := by
  let q' : regrade N n ⟶ regrade P n := assemble
    (fun x => (moduleComponent q x)⟦n⟧') (by
      intro x y p a r s h
      rw [regrade_action, regrade_action, Linear.units_smul_comp, Linear.comp_units_smul,
        shiftFunctor_map_f', shiftFunctor_map_f', moduleComponent_dgMap])
  have eq (x : Cᵒᵖ) : moduleComponent q' x = (moduleComponent q x)⟦n⟧' :=
    component_assemble _ _ _
  have hq' : IsModuleTrivialFibration q' := by
    intro x
    rw [eq, quasiIso_shift_iff]
    exact ⟨(hq x).1, fun i => (hq x).2 (i + n)⟩
  let z' : M ⟶ regrade P n := assemble (fun x => Cocycle.equivHomShift.symm (z x)) (by
    intro x y p a r s h
    rw [regrade_action, toShift_f, toShift_f, Linear.comp_units_smul, hz])
  have ez (x : Cᵒᵖ) : moduleComponent z' x = Cocycle.equivHomShift.symm (z x) :=
    component_assemble _ _ _
  obtain ⟨g, hg⟩ := hM _ _ q' hq' z'
  let w (x : Cᵒᵖ) : Cocycle (M.toEnrichedFunctor.obj x) (N.toEnrichedFunctor.obj x) n :=
    Cocycle.equivHomShift (moduleComponent g x)
  have ew (x : Cᵒᵖ) : moduleComponent g x = Cocycle.equivHomShift.symm (w x) :=
    (Cocycle.equivHomShift.symm_apply_apply _).symm
  refine ⟨w, ?_, ?_⟩
  · intro x y p a r s h
    have hh := moduleComponent_dgMap g a r s h
    rw [regrade_action, ew, ew, toShift_f, toShift_f, Linear.comp_units_smul] at hh
    exact hh
  · intro x
    apply Cocycle.equivHomShift.symm.injective
    rw [Cocycle.equivHomShift_symm_postcomp, ← ew, ← eq, ← moduleComponent_comp, hg, ez]

end MathlibExt.CategoryTheory.RelativeModuleShifts
