/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.RelativeModuleShifts
import MathlibExt.Algebra.Homology.HomotopyCofiberQuasiIso
import MathlibExt.Algebra.Homology.KInjective.Enlargement

/-!
# Lifting a primitive with prescribed differential

For a trivial fibration `q : E ⟶ F`, the map from the cone of the identity of `E` to
the cone of `q` is again a trivial fibration. A degree-minus-one cocycle into the
second cone records a map into `E` and a null-homotopy of its composite with `q`.
Lifting this cocycle keeps the map into `E` fixed while lifting the null-homotopy.
-/
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.RelativeModuleShifts
open CochainComplex CochainComplex.HomComplex

noncomputable section

namespace MathlibExt.CategoryTheory.ConeDiskLifting

universe u

variable {k : Type u} [Field k] {C : DGCat k} {M E F : RightModule k C}

section

variable {X Y : Cochains k} (e : X ⟶ X) (p : X ⟶ Y)

/-- The square with horizontal maps the identity and the given map induces a comparison
by `mappingCone.map`. We allow the identity to be given by evaluation. -/
private def disk (he : e = 𝟙 X) : mappingCone e ⟶ mappingCone p :=
  mappingCone.map e p (𝟙 X) p (by rw [he])

/-- The inl component of the comparison, by `mappingCone.inl_v_desc_f`. -/
@[reassoc]
private theorem disk_inl (he : e = 𝟙 X) (i j : ℤ) (h : i + -1 = j) :
    (mappingCone.inl e).v i j h ≫ (disk e p he).f j = (mappingCone.inl p).v i j h := by
  simp [disk, mappingCone.map]

/-- The inr component of the comparison, by `mappingCone.inr_f_desc_f`. -/
@[reassoc]
private theorem disk_inr (he : e = 𝟙 X) (i : ℤ) :
    (mappingCone.inr e).f i ≫ (disk e p he).f i = p.f i ≫ (mappingCone.inr p).f i := by
  simp [disk, mappingCone.map]

/-- The first projection at arbitrary matching degrees, by `mappingConeMap_f_fst`. -/
@[reassoc]
private theorem disk_fst (he : e = 𝟙 X) (i j : ℤ) (h : i + 1 = j) :
    (disk e p he).f i ≫ (mappingCone.fst p).val.v i j h =
      (mappingCone.fst e).val.v i j h := by
  subst j
  simpa [disk] using mappingConeMap_f_fst e p (𝟙 X) p (by rw [he]) i

/-- The second projection of the comparison, by `mappingConeMap_f_snd`. -/
@[reassoc]
private theorem disk_snd (he : e = 𝟙 X) (i : ℤ) :
    (disk e p he).f i ≫ (mappingCone.snd p).v i i (add_zero i) =
      (mappingCone.snd e).v i i (add_zero i) ≫ p.f i :=
  mappingConeMap_f_snd e p (𝟙 X) p (by rw [he]) i

private theorem disk_surjective (he : e = 𝟙 X) (i : ℤ) (hp : Function.Surjective (p.f i)) :
    Function.Surjective ((disk e p he).f i) := by
  rw [← ModuleCat.epi_iff_surjective] at hp ⊢
  constructor
  intro Z f g h
  apply mappingCone.ext_from p (i + 1) i rfl
  · simpa only [disk_inl_assoc] using
      congrArg ((mappingCone.inl e).v (i + 1) i (by omega) ≫ ·) h
  · apply (cancel_epi (p.f i)).mp
    simpa only [disk_inr_assoc] using congrArg ((mappingCone.inr e).f i ≫ ·) h

end

/-- Assemble the valuewise comparisons by `RelativeModuleShifts.assemble`. -/
private def compareDisk (q : E ⟶ F) : coneModule (𝟙 E) ⟶ coneModule q :=
  assemble (fun x => disk _ (moduleComponent q x) ((moduleEvaluationFunctor x).map_id E)) (by
    intro x y p a r s h
    rw [coneModule_dgMap_v, coneModule_dgMap_v, coneAction, coneAction]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Linear.comp_units_smul,
      Linear.units_smul_comp, disk_inl, disk_inr, disk_fst_assoc, disk_snd_assoc,
      moduleComponent_dgMap_assoc])

/-- Evaluate the disk comparison by `RelativeModuleShifts.component_assemble`. -/
private theorem component_compareDisk (q : E ⟶ F) (x : Cᵒᵖ) :
    moduleComponent (compareDisk q) x =
      disk (moduleComponent (𝟙 E) x) (moduleComponent q x) ((moduleEvaluationFunctor x).map_id E) :=
  component_assemble _ _ _

/-- Use `mappingCone.quasiIso_map` on the identity and the component of `q`. -/
private theorem compareDisk_trivial (q : E ⟶ F) (hq : IsModuleTrivialFibration q) :
    IsModuleTrivialFibration (compareDisk q) := by
  intro x
  rw [component_compareDisk]
  refine ⟨?_, fun i => disk_surjective _ _ _ i ((hq x).2 i)⟩
  unfold disk
  exact mappingCone.quasiIso_map _ _ _ _ _ (by infer_instance) (hq x).1

/-- Evaluate `fst_isNatural` on the two matching pairs of degrees. -/
private theorem action_fst (q : E ⟶ F) {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y)
    (r s i j : ℤ) (h : r + p = s) (hi : r + 1 = i) (hj : s + 1 = j) :
    coneAction q x y p r s h a ≫ (mappingCone.fst (moduleComponent q y)).val.v s j hj =
      p.negOnePow • ((mappingCone.fst (moduleComponent q x)).val.v r i hi ≫
        (E.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j (by omega)) := by
  have hn := (fst_isNatural q).dgComp_dgMap a rfl (add_comm 1 p)
  have hv := Cochain.congr_v hn r j (by omega)
  rw [dgComp_v k _ _ rfl r s j h hj, Cochain.units_smul_v,
    dgComp_v k _ _ (add_comm 1 p) r i j hi (by omega), coneModule_dgMap_v] at hv
  simpa [smul_smul] using congrArg (p.negOnePow • ·) hv

private theorem action_snd (q : E ⟶ F) {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y)
    (r s : ℤ) (h : r + p = s) :
    coneAction q x y p r s h a ≫ (mappingCone.snd (moduleComponent q y)).v s s (add_zero s) =
      (mappingCone.snd (moduleComponent q x)).v r r (add_zero r) ≫
        (F.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h := by
  simp [coneAction, Linear.units_smul_comp]

section

variable (q : E ⟶ F) (a : M ⟶ E)
  (b : ∀ x, Cochain (M.toEnrichedFunctor.obj x) (F.toEnrichedFunctor.obj x) (-1))

/-- Pair the prescribed differential with the negative of its primitive using
`mappingCone.liftCocycle`. -/
private def pair (hδ : ∀ x, δ (-1) 0 (b x) =
    Cochain.ofHom (moduleComponent a x ≫ moduleComponent q x)) (x : Cᵒᵖ) :
    Cocycle (M.toEnrichedFunctor.obj x) ((coneModule q).toEnrichedFunctor.obj x) (-1) :=
  mappingCone.liftCocycle (moduleComponent q x) (Cocycle.ofHom (moduleComponent a x)) (-(b x))
    (neg_add_cancel 1) (by
      rw [δ_neg, hδ, Cochain.ofHom_comp]
      exact neg_add_cancel _)

private theorem compatible_pair (hδ : ∀ x, δ (-1) 0 (b x) =
    Cochain.ofHom (moduleComponent a x ≫ moduleComponent q x)) (hb : Compatible M F (-1) b) :
    Compatible M (coneModule q) (-1) (fun x => (pair q a b hδ x).val) := by
  intro x y p t r s h
  apply mappingCone.ext_to (moduleComponent q y) (s + -1) s (by omega)
  · rw [coneModule_dgMap_v, Linear.units_smul_comp, Category.assoc, Category.assoc,
      action_fst q t _ _ r s _ (by omega) (by omega)]
    simp [pair, Linear.comp_units_smul, neg_mul, smul_smul, moduleComponent_dgMap]
  · rw [coneModule_dgMap_v, Linear.units_smul_comp, Category.assoc, Category.assoc, action_snd]
    simpa [pair] using hb t r s h

end

/-- Lift a compatible family of degree-minus-one cochains out of a cofibrant right
DG module over a field along a trivial fibration `q`. If its differential is the
image of a module map `a`, the lift can be chosen compatible with differential `a`. -/
public theorem liftPrimitive (hM : IsCofibrantModule M) (q : E ⟶ F)
    (hq : IsModuleTrivialFibration q) (a : M ⟶ E)
    (b : ∀ x, Cochain (M.toEnrichedFunctor.obj x) (F.toEnrichedFunctor.obj x) (-1))
    (hb : Compatible M F (-1) b)
    (hδ : ∀ x, δ (-1) 0 (b x) = Cochain.ofHom (moduleComponent a x ≫ moduleComponent q x)) :
    ∃ c : ∀ x, Cochain (M.toEnrichedFunctor.obj x) (E.toEnrichedFunctor.obj x) (-1),
      Compatible M E (-1) c ∧ (∀ x, δ (-1) 0 (c x) = Cochain.ofHom (moduleComponent a x)) ∧
      ∀ x, (c x).comp (Cochain.ofHom (moduleComponent q x)) (add_zero _) = b x := by
  obtain ⟨w, hw, he⟩ := liftClosed hM (compareDisk q) (compareDisk_trivial q hq) (-1)
    (pair q a b hδ) (compatible_pair q a b hδ hb)
  let e (x : Cᵒᵖ) := moduleComponent (𝟙 E) x
  have h (x : Cᵒᵖ) (i j : ℤ) (hij : i + -1 = j) :
      (w x).val.v i j hij ≫ (disk (e x) (moduleComponent q x)
        ((moduleEvaluationFunctor x).map_id E)).f j =
          (pair q a b hδ x).val.v i j hij := by
    have hx := Cochain.congr_v (congrArg Subtype.val (he x)) i j hij
    rw [component_compareDisk] at hx
    simpa [Cocycle.postcomp, Cochain.comp_v _ _ (add_zero (-1)) i j j hij (add_zero j)] using hx
  refine ⟨fun x => -((w x).val.comp (mappingCone.snd (e x)) (add_zero _)), ?_, ?_, ?_⟩
  · intro x y p t r s hrs
    have ht := congrArg (· ≫ (mappingCone.snd (e y)).v (s + -1) (s + -1) (add_zero _))
      (hw t r s hrs)
    rw [coneModule_dgMap_v, Linear.units_smul_comp, Category.assoc, Category.assoc,
      action_snd] at ht
    simp only [Cochain.neg_v, Cochain.comp_v _ _ (add_zero (-1)) r (r + -1) (r + -1)
      rfl (add_zero _), Cochain.comp_v _ _ (add_zero (-1)) s (s + -1) (s + -1)
      rfl (add_zero _), Preadditive.comp_neg, Preadditive.neg_comp, smul_neg,
      Category.assoc, ht]
    rfl
  · intro x
    have hid : e x = 𝟙 _ := (moduleEvaluationFunctor x).map_id E
    rw [δ_neg, δ_comp _ _ _ 0 1 0 (by decide) (by decide) rfl, Cocycle.δ_eq_zero,
      Cochain.zero_comp, smul_zero, add_zero, mappingCone.δ_snd, Cochain.comp_neg, neg_neg]
    rw [congrArg Cochain.ofHom hid, Cochain.comp_id]
    apply Cochain.ext
    intro i j hij
    obtain rfl : i = j := by omega
    rw [Cochain.comp_v _ _ _ i (i + -1) i rfl (by omega)]
    have hh := congrArg (· ≫ (mappingCone.fst (moduleComponent q x)).val.v (i + -1) i (by omega))
      (h x i (i + -1) rfl)
    rw [Category.assoc, disk_fst] at hh
    simpa [pair] using hh
  · intro x
    apply Cochain.ext
    intro i j hij
    have hh := congrArg (· ≫ (mappingCone.snd (moduleComponent q x)).v j j (add_zero j))
      (h x i j hij)
    rw [Category.assoc, disk_snd] at hh
    simpa [pair, Cochain.comp_v _ _ (add_zero (-1)) i j j hij (add_zero j)] using
      congrArg Neg.neg hh

end MathlibExt.CategoryTheory.ConeDiskLifting
