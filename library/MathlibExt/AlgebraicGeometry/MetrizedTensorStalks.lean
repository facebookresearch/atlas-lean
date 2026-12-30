/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels
public import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Stalks of tensor products of module sheaves

On a common neighborhood, a pair of germs gives the germ of a pure tensor.
We first compare stalks for the presheaf tensor product, then apply the
sheafification unit on stalks.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TopCat.Presheaf PresheafOfModulesOfCommRing.Monoidal
open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels

set_option backward.isDefEq.respectTransparency false

section Presheaf

variable {X : TopCat.{0}} {R : X.Presheaf CommRingCat.{0}}
  (L M : PresheafOfModulesOfCommRing.{0} R) (x : X)

local notation "rawTensor" => tensorObj L M
local notation "germL" => germ L.presheaf
local notation "germM" => germ M.presheaf
local notation "germT" => germ (PresheafOfModules.presheaf rawTensor)

/-- Apply `exists_le_germ_eq` twice to represent two germs inside a given neighborhood. -/
private lemma exists_common_germs (l : ↑(stalk L.presheaf x)) (m : ↑(stalk M.presheaf x))
    {V : Opens X} (hx : x ∈ V) :
    ∃ U ≤ V, ∃ (h : x ∈ U) (s : L.obj (op U)) (t : M.obj (op U)),
      germL U x h s = l ∧ germM U x h t = m := by
  obtain ⟨W, i, hw, s, rfl⟩ := exists_le_germ_eq L.presheaf l hx
  obtain ⟨U, j, hu, t, rfl⟩ := exists_le_germ_eq M.presheaf m hw
  exact ⟨U, j.trans i, hu, L.map (homOfLE j).op s, t,
    germ_res_apply L.presheaf (homOfLE j) x hu s, rfl⟩

-- Equality of the two pairs of germs can be checked on a single smaller open.
private lemma exists_tensor_pairing :
    ∃ f : ↑(stalk L.presheaf x) → ↑(stalk M.presheaf x) → ↑(stalk (rawTensor).presheaf x),
      ∀ (U : Opens X) (h : x ∈ U) (s : L.obj (op U)) (t : M.obj (op U)),
        f (germL U x h s) (germM U x h t) = germT U x h (s ⊗ₜ[R.obj (op U)] t) := by
  have pair (l : ↑(stalk L.presheaf x)) (m : ↑(stalk M.presheaf x)) :
      ∃ z : ↑(stalk (rawTensor).presheaf x), ∀ (U : Opens X) (h : x ∈ U)
        (s : L.obj (op U)) (t : M.obj (op U)), germL U x h s = l → germM U x h t = m →
          z = germT U x h (s ⊗ₜ[R.obj (op U)] t) := by
    obtain ⟨V, _, hv, a, b, rfl, rfl⟩ := exists_common_germs L M x l m (V := ⊤) trivial
    refine ⟨germT V x hv (a ⊗ₜ[R.obj (op V)] b), ?_⟩
    intro U hu s t hs ht
    obtain ⟨W, hw, i, j, e⟩ := germ_eq L.presheaf x hv hu a s hs.symm
    obtain ⟨Z, hz, k, k', e'⟩ := germ_eq M.presheaf x hw hw
      (M.presheaf.map i.op b) (M.presheaf.map j.op t) (by rw [germ_res_apply, germ_res_apply, ht])
    have e₁ := congrArg (L.presheaf.map k.op) e
    have : k' = k := Subsingleton.elim _ _
    subst k'
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp] at e₁ e'
    apply germ_ext (rawTensor).presheaf Z hz (k ≫ i) (k ≫ j)
    exact congrArg₂ (fun u v ↦ u ⊗ₜ[R.obj (op Z)] v) e₁ e'
  choose f hf using pair
  exact ⟨f, fun U h s t ↦ hf _ _ U h s t rfl rfl⟩

local notation "stalkTensor" =>
  (ToType (stalk L.presheaf x) ⊗[R.stalk x] ToType (stalk M.presheaf x))

-- Restrict all three arguments to one open to check each bilinearity law.
private lemma exists_tensor_map :
    ∃ f : stalkTensor →ₗ[R.stalk x] ↑(stalk (rawTensor).presheaf x),
      ∀ (U : Opens X) (h : x ∈ U) (s : L.obj (op U)) (t : M.obj (op U)),
        f (germL U x h s ⊗ₜ[R.stalk x] germM U x h t) = germT U x h (s ⊗ₜ[R.obj (op U)] t) := by
  obtain ⟨f, hf⟩ := exists_tensor_pairing L M x
  refine ⟨TensorProduct.lift (LinearMap.mk₂ (R.stalk x) f ?_ ?_ ?_ ?_), ?_⟩
  · intro a b c
    obtain ⟨V, hv, r, rfl⟩ := exists_germ_eq L.presheaf a
    obtain ⟨U, i, hu, s, t, rfl, rfl⟩ := exists_common_germs L M x b c hv
    rw [← germ_res_apply L.presheaf (homOfLE i) x hu r, ← map_add, hf, hf, hf,
      TensorProduct.add_tmul, map_add]
  · intro a b c
    obtain ⟨V, hv, r, rfl⟩ := R.exists_germ_eq a
    obtain ⟨U, i, hu, s, t, rfl, rfl⟩ := exists_common_germs L M x b c hv
    rw [← R.germ_res_apply (homOfLE i) x hu r, ← PresheafOfModules.germ_smul L,
      hf, hf, ← TensorProduct.smul_tmul', PresheafOfModules.germ_smul rawTensor]
  · intro a b c
    obtain ⟨V, hv, r, rfl⟩ := exists_germ_eq M.presheaf c
    obtain ⟨U, i, hu, s, t, rfl, rfl⟩ := exists_common_germs L M x a b hv
    rw [← germ_res_apply M.presheaf (homOfLE i) x hu r, ← map_add, hf, hf, hf,
      TensorProduct.tmul_add, map_add]
  · intro a b c
    obtain ⟨V, hv, r, rfl⟩ := R.exists_germ_eq a
    obtain ⟨U, i, hu, s, t, rfl, rfl⟩ := exists_common_germs L M x b c hv
    rw [← R.germ_res_apply (homOfLE i) x hu r, ← PresheafOfModules.germ_smul M,
      hf, hf, TensorProduct.tmul_smul, PresheafOfModules.germ_smul rawTensor]
  · intro U h s t
    exact hf U h s t

/-- The semilinear germ map given by `PresheafOfModules.germ_smul`. -/
private def germLinear (U : Opens X) (h : x ∈ U) :
    L.obj (op U) →ₛₗ[(R.germ U x h).hom] ↑(stalk L.presheaf x) where
  toFun := germL U x h
  map_add' := map_add _
  map_smul' := PresheafOfModules.germ_smul L x U h

-- In the other direction, tensor the germ maps on each neighborhood and
-- descend the compatible additive maps to the colimit.
private lemma exists_map_to_tensor :
    ∃ g : ↑(stalk (rawTensor).presheaf x) →+ stalkTensor,
      ∀ (U : Opens X) (h : x ∈ U) (s : L.obj (op U)) (t : M.obj (op U)),
        g (germT U x h (s ⊗ₜ[R.obj (op U)] t)) = germL U x h s ⊗ₜ[R.stalk x] germM U x h t := by
  let d (U : Opens X) (h : x ∈ U) :
      (rawTensor).presheaf.obj (op U) ⟶ AddCommGrpCat.of stalkTensor :=
    AddCommGrpCat.ofHom
      (TensorProduct.map (germLinear L x U h) (germLinear M x U h)).toAddMonoidHom
  let c : Cocone ((OpenNhds.inclusion x).op ⋙ (rawTensor).presheaf) :=
    { pt := AddCommGrpCat.of stalkTensor
      ι :=
        { app := fun U ↦ d U.unop.1 U.unop.2
          naturality := by
            intro U V i
            apply ConcreteCategory.hom_ext
            intro z
            change L.obj (op U.unop.1) ⊗[R.obj (op U.unop.1)] M.obj (op U.unop.1) at z
            induction z using TensorProduct.inductionOn with
            | add _ _ ha hb => rw [map_add, map_add, ha, hb]
            | tmul s t =>
              let j : V.unop.1 ⟶ U.unop.1 := i.unop
              change germL _ x V.unop.2 (L.presheaf.map j.op s) ⊗ₜ[R.stalk x]
                germM _ x V.unop.2 (M.presheaf.map j.op t) =
                germL _ x U.unop.2 s ⊗ₜ[R.stalk x] germM _ x U.unop.2 t
              rw [germ_res_apply, germ_res_apply] } }
  refine ⟨(colimit.desc _ c).hom, ?_⟩
  intro U h s t
  exact ConcreteCategory.congr_hom (colimit.ι_desc c (op ⟨U, h⟩))
    (s ⊗ₜ[R.obj (op U)] t)

private lemma exists_presheaf_tensor_equiv :
    ∃ e : stalkTensor ≃ₗ[R.stalk x] ↑(stalk (rawTensor).presheaf x),
      ∀ (U : Opens X) (h : x ∈ U) (s : L.obj (op U)) (t : M.obj (op U)),
        e (germL U x h s ⊗ₜ[R.stalk x] germM U x h t) = germT U x h (s ⊗ₜ[R.obj (op U)] t) := by
  obtain ⟨f, hf⟩ := exists_tensor_map L M x
  obtain ⟨g, hg⟩ := exists_map_to_tensor L M x
  have left : Function.LeftInverse g f := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨U, _, h, s, t, rfl, rfl⟩ := exists_common_germs L M x a b (V := ⊤) trivial
      rw [hf, hg]
    | add _ _ ha hb => rw [map_add, map_add, ha, hb]
  have right : Function.RightInverse g f := by
    intro z
    obtain ⟨U, h, v, rfl⟩ := exists_germ_eq (rawTensor).presheaf z
    change L.obj (op U) ⊗[R.obj (op U)] M.obj (op U) at v
    induction v using TensorProduct.inductionOn with
    | tmul s t => rw [hg, hf]
    | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  exact ⟨LinearEquiv.ofBijective f ⟨left.injective, right.surjective⟩, hf⟩

/-- Package the additive stalk map as a linear map using
`stalkFunctor_map_germ_apply` and `PresheafOfModules.germ_smul`. -/
private def stalkLinear (u : L ⟶ M) :
    ↑(stalk L.presheaf x) →ₗ[R.stalk x] ↑(stalk M.presheaf x) where
  toAddHom := ((stalkFunctor Ab x).map ((PresheafOfModules.toPresheaf _).map u)).hom.toAddHom
  map_smul' := by
    intro r m
    obtain ⟨U, h, a, rfl⟩ := R.exists_germ_eq r
    obtain ⟨V, i, k, s, rfl⟩ := exists_le_germ_eq L.presheaf m h
    rw [← R.germ_res_apply (homOfLE i) x k a, ← PresheafOfModules.germ_smul L]
    let b := R.map (homOfLE i).op a
    let v := (PresheafOfModules.toPresheaf _).map u
    refine (stalkFunctor_map_germ_apply V x k v _).trans ?_
    refine Eq.trans ?_ (congrArg (fun z : ↑(stalk M.presheaf x) ↦ R.germ V x k b • z)
      (stalkFunctor_map_germ_apply V x k v s).symm)
    change L.obj (op V) at s
    change germM V x k (u.app (op V) (b • s)) =
      R.germ V x k b • germM V x k (u.app (op V) s)
    rw [map_smul, PresheafOfModules.germ_smul M]

end Presheaf

open _root_.AlgebraicGeometry SchemeModulesTensor

variable {X : Scheme.{0}} (L M : X.Modules) (x : X)

-- Only on stalks do we invert the sheafification unit.
private lemma exists_tensor_stalk_equiv :
    ∃ e : ↑(stalk L.val.presheaf x) ⊗[X.presheaf.stalk x] ↑(stalk M.val.presheaf x)
        ≃ₗ[X.presheaf.stalk x] ↑(stalk (moduleTensor X L M).val.presheaf x),
      ∀ (U : X.Opens) (h : x ∈ U) (s : Γ(L,U)) (t : Γ(M,U)),
        e (L.presheaf.germ U x h s ⊗ₜ[X.presheaf.stalk x] M.presheaf.germ U x h t) =
          (moduleTensor X L M).presheaf.germ U x h (tensorSectionAt L M U s t) := by
  let P := tensorObj (R := X.sheaf.obj) L.val M.val
  let u := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P
  let v := (PresheafOfModules.toPresheaf _).map u
  have : IsIso ((stalkFunctor Ab x).map v) := by
    unfold v u
    rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
    exact stalkFunctor_map_unit_toSheafify_isIso _ _ _
  obtain ⟨e, he⟩ := exists_presheaf_tensor_equiv (R := X.presheaf) L.val M.val x
  let f := stalkLinear (R := X.presheaf) P (moduleTensor X L M).val x u
  refine ⟨e.trans (LinearEquiv.ofBijective f (ConcreteCategory.bijective_of_isIso
    ((stalkFunctor Ab x).map v))), ?_⟩
  intro U h s t
  refine (congrArg f (he U h s t)).trans ?_
  exact stalkFunctor_map_germ_apply U x h v (s ⊗ₜ[X.presheaf.obj (op U)] t)

/-- For two module sheaves on a scheme in universe zero, the tensor product of
their stalks over the local ring at `x` is linearly equivalent to the stalk of
their sheaf tensor product at `x`. -/
public def tensorStalkEquiv :
    ↑(stalk L.val.presheaf x) ⊗[X.presheaf.stalk x] ↑(stalk M.val.presheaf x) ≃ₗ[X.presheaf.stalk x]
      ↑(stalk (moduleTensor X L M).val.presheaf x) :=
  (exists_tensor_stalk_equiv L M x).choose

/-- For any two module sheaves on a scheme in universe zero and any sections
on a common open containing `x`, the tensor of their germs at `x` maps to the
germ of `tensorSectionAt`. -/
public lemma tensorStalkEquiv_tmul (U : X.Opens) (h : x ∈ U) (s : Γ(L,U)) (t : Γ(M,U)) :
    tensorStalkEquiv L M x
      (germ L.val.presheaf U x h s ⊗ₜ[X.presheaf.stalk x] germ M.val.presheaf U x h t) =
        germ (moduleTensor X L M).val.presheaf U x h (tensorSectionAt L M U s t) :=
  (exists_tensor_stalk_equiv L M x).choose_spec U h s t

end MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels
