/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DivisorNativeOperations
import MathlibExt.AlgebraicGeometry.DivisorPullbackTensors
import MathlibExt.AlgebraicGeometry.LineBundlePullback
import MathlibExt.AlgebraicGeometry.LineBundleTensor
import MathlibExt.AlgebraicGeometry.SheafTensorSections

/-!
# Sections of tensor products and pullbacks of line bundles

The tensor section is characterized on each open by evaluating the two sections at one.
The same description identifies the action of the native coherence maps on these sections.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

noncomputable section

namespace MathlibExt.AlgebraicGeometry.DivisorNativeOperations

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory Opposite _root_.AlgebraicGeometry
open CoherentCurveLinearSeries AlgebraicLineBundleFamilies LineBundleTaskContracts
open DeligneFaltingsCategories ModuleTensorPullbackSections GeometricHiggsFamilies
open scoped TensorProduct

/-- Tensor and inverse image take line bundles to line bundles, and the pullback of the unit is
canonically isomorphic to the unit.

Sources: Borne–Vistoli (arXiv:1001.0466), Examples 2.5(a) and 2.8(a), for tensor products and
pullbacks of line bundles with sections. The claims about the underlying modules and the canonical
unit map are proved here. -/
public theorem lineLanding : Landing where
  tensor_line _ L M := L.line.moduleTensor M.line
  pullback_line f L := L.line.pullback f
  pullback_unit f := (pullbackStructureModuleIso f).isIso_hom

private def ev {X : Scheme.{0}} {L M : X.Modules} (a : L ⟶ M) (U : X.Opens) (s : Γ(L, U)) :
    Γ(M, U) := (a.val.app (op U)).hom s

private lemma ev_comp {X : Scheme.{0}} {L M N : X.Modules} (a : L ⟶ M) (b : M ⟶ N)
    (U : X.Opens) (s : Γ(L, U)) : ev (a ≫ b) U s = ev b U (ev a U s) := rfl

local instance (X : Scheme.{0}) (U : X.Opens) : One Γ(structureModule X, U) :=
  inferInstanceAs (One Γ(X, U))

private lemma section_ext {X : Scheme.{0}} {M : X.Modules} {s t : Section M}
    (h : ∀ U : X.Opens, ev s U 1 = ev t U 1) : s = t := by
  apply M.unitHomEquiv.injective
  ext U
  exact h U.unop

private lemma left_pure {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (r : Γ(X, U)) (m : Γ(M, U)) :
    ev (tensorLeftUnit X M).hom U (localTensor _ _ U r m) = r • m := by
  let adj := NativeTensorComparisons.moduleAdjunction X
  have h := (adj.homEquiv _ M).apply_symm_apply (λ_ ((forgetModules X).obj M)).hom
  exact congrArg (fun q ↦ q.app' (op U) (r ⊗ₜ[Γ(X, U)] m)) h

private lemma right_pure {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (m : Γ(M, U))
    (r : Γ(X, U)) : ev (tensorRightUnit X M).hom U (localTensor _ _ U m r) = r • m := by
  let adj := NativeTensorComparisons.moduleAdjunction X
  have h := (adj.homEquiv _ M).apply_symm_apply (ρ_ ((forgetModules X).obj M)).hom
  exact congrArg (fun q ↦ q.app' (op U) (m ⊗ₜ[Γ(X, U)] r)) h

private lemma swap_pure {X : Scheme.{0}} (L M : X.Modules) (U : X.Opens) (l : Γ(L, U))
    (m : Γ(M, U)) : ev (tensorSwap X L M).hom U (localTensor _ _ U l m) =
      localTensor _ _ U m l :=
  NativeTensorComparisons.unit_naturality_apply X
    (β_ ((forgetModules X).obj L) ((forgetModules X).obj M)).hom (op U) (l ⊗ₜ[Γ(X, U)] m)

private lemma diagonal_one (X : Scheme.{0}) (U : X.Opens) :
    ev (tensorLeftUnit X (structureModule X)).inv U 1 = localTensor (structureModule X)
      (structureModule X) U 1 1 := by
  have h := left_pure (structureModule X) U 1 1
  rw [one_smul] at h
  calc
    _ = ev (tensorLeftUnit X (structureModule X)).inv U
        (ev (tensorLeftUnit X (structureModule X)).hom U (localTensor (structureModule X)
          (structureModule X) U 1 1)) :=
      congrArg _ h.symm
    _ = _ := by rw [← ev_comp, Iso.hom_inv_id]; rfl

private lemma tensor_one {X : Scheme.{0}} (L M : DivisorObject X) (U : X.Opens) :
    ev (tensor lineLanding X L M).sectionMap U 1 =
      localTensor L.module M.module U (ev L.sectionMap U 1) (ev M.sectionMap U 1) := by
  change ev (tensorMap L.sectionMap M.sectionMap) U
    (ev (tensorLeftUnit X (structureModule X)).inv U 1) = _
  rw [diagonal_one]
  exact SheafTensorSections.tensorMap_tensorSection X _ _ U _ _ _ _

private lemma pull_map {X Y : Scheme.{0}} (f : X ⟶ Y) {M N : Y.Modules} (a : M ⟶ N)
    (U : Y.Opens) (s : Γ(M, U)) :
    ev ((Scheme.Modules.pullback f).map a) (f ⁻¹ᵁ U) (localPullback f M U s) =
      localPullback f N U (ev a U s) :=
  (congrArg (fun b ↦ ev b U s)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality a)).symm

private lemma pull_unit {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens) (r : Γ(Y, U)) :
    ev (pullbackStructureModuleIso f).hom (f ⁻¹ᵁ U) (localPullback f _ U r) = f.app U r := by
  have h := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    f.toRingCatSheafHom
  exact congrArg (fun a : structureModule Y ⟶ (Scheme.Modules.pushforward f).obj
    (structureModule X) ↦ ev a U r) h

private lemma pull_one {X Y : Scheme.{0}} (f : X ⟶ Y) (L : DivisorObject Y) (U : Y.Opens) :
    ev (pullback lineLanding f L).sectionMap (f ⁻¹ᵁ U) 1 =
      localPullback f L.module U (ev L.sectionMap U 1) := by
  have h := pull_unit f U 1
  rw [map_one] at h
  have hi : ev (pullbackStructureModuleIso f).inv (f ⁻¹ᵁ U) 1 =
      localPullback f (structureModule Y) U 1 := by
    refine (congrArg (ev (pullbackStructureModuleIso f).inv (f ⁻¹ᵁ U)) h.symm).trans ?_
    exact congrArg (fun k ↦ ev k (f ⁻¹ᵁ U) (localPullback f (structureModule Y) U 1))
      (pullbackStructureModuleIso f).hom_inv_id
  exact (congrArg (ev ((Scheme.Modules.pullback f).map L.sectionMap) (f ⁻¹ᵁ U)) hi).trans
    (pull_map f L.sectionMap U 1)

private lemma section_ext_preimage {X Y : Scheme.{0}} (f : X ⟶ Y) {M : X.Modules}
    {s t : Section M} (h : ∀ U : Y.Opens, ev s (f ⁻¹ᵁ U) 1 = ev t (f ⁻¹ᵁ U) 1) : s = t := by
  apply M.unitHomEquiv.injective
  apply (SheafOfModules.bijective_pushforwardSections f.toRingCatSheafHom M).injective
  ext U
  exact h U.unop

private lemma compare_preimage {X Y : Scheme.{0}} (f : X ⟶ Y) (P : PullbackTensorData f)
    (M N : Y.Modules) (U : Y.Opens) (s : Γ(M, U)) (t : Γ(N, U)) :
    ev (P.comparison M N).hom (f ⁻¹ᵁ U) (localPullback f _ U (localTensor M N U s t)) =
      localTensor _ _ _ (localPullback f M U s) (localPullback f N U t) := by
  have h := P.local_normalization M N U (f ⁻¹ᵁ U) le_rfl s t
  simpa [ev, localPullbackOn] using! h

set_option maxHeartbeats 1400000 in
-- The associativity comparison expands two different bracketings of tensor sections.
/-- The canonical unit, swap, associativity and pullback comparison isomorphisms preserve the
chosen sections on invertible sheaves.

Sources: Borne–Vistoli (arXiv:1001.0466), Examples 2.5(a) and 2.8(a), for the symmetric monoidal
groupoid of line bundles with sections and its pullbacks. The section-preservation identities for
the specified module isomorphisms are proved here. -/
public theorem sectionCoherence : Coherence lineLanding where
  left_unit X L := by
    apply section_ext; intro U
    rw [ev_comp, tensor_one]
    exact (left_pure L.module U 1 (ev L.sectionMap U 1)).trans (one_smul _ _)
  right_unit X L := by
    apply section_ext; intro U
    rw [ev_comp, tensor_one]
    exact (right_pure L.module U (ev L.sectionMap U 1) 1).trans (one_smul _ _)
  symmetry X L M := by
    apply section_ext; intro U
    rw [ev_comp, tensor_one, swap_pure, tensor_one]
  tripleLeft_iso _ _ _ _ := inferInstance
  tripleRight_iso _ _ _ _ := inferInstance
  associativity X L M N := by
    apply section_ext; intro U
    change ev (NativeTensorComparisons.tensorAssociator X L.module M.module N.module).hom U
      (ev (tensor lineLanding X (tensor lineLanding X L M) N).sectionMap U 1) = _
    rw [tensor_one, tensor_one]
    erw [tensor_one L (tensor lineLanding X M N), tensor_one M N]
    exact NativeTensorComparisons.tensorAssociator_hom_apply_tmul X L.module M.module N.module
      (op U) (ev L.sectionMap U 1) (ev M.sectionMap U 1) (ev N.sectionMap U 1)
  pullbackTensor f P L M := by
    apply (Iso.comp_inv_eq _).2
    apply section_ext_preimage f; intro U
    rw [ev_comp, tensor_one, pull_one, pull_one, pull_one, tensor_one]
    exact (compare_preimage f P L.module M.module U _ _).symm

/- A bracketed product of sheafified tensors is generated by local pure tensors of its leaves:
sheafifying the corresponding product of presheaves only once gives the same object. -/
private inductive Bracket (X : Scheme.{0}) where
  | leaf (M : X.Modules)
  | pair (a b : Bracket X)

namespace Bracket

variable {X : Scheme.{0}}

@[reducible] private def sheaf : Bracket X → X.Modules
  | .leaf M => M
  | .pair a b => moduleTensor X a.sheaf b.sheaf

private def pre : Bracket X → ModulePresheaves X
  | .leaf M => (forgetModules X).obj M
  | .pair a b => a.pre ⊗ b.pre

private def unit : (a : Bracket X) → a.pre ⟶ (forgetModules X).obj a.sheaf
  | .leaf _ => 𝟙 _
  | .pair a b => (a.unit ⊗ₘ b.unit) ≫ (NativeTensorComparisons.moduleAdjunction X).unit.app _

private theorem unit_local : ∀ a : Bracket X, NativeTensorComparisons.localIso X a.unit
  | .leaf _ => (NativeTensorComparisons.localIso X).id_mem _
  | .pair a b => (NativeTensorComparisons.localIso X).comp_mem _ _
      ((NativeTensorComparisons.localIso X).tensorHom_mem _ _ a.unit_local b.unit_local)
      (NativeTensorComparisons.unit_localIso X _)

@[reducible] private def Family (U : X.Opens) : Bracket X → Type
  | .leaf M => Γ(M, U)
  | .pair a b => Family U a × Family U b

private def raw (U : X.Opens) : (a : Bracket X) → Family U a → a.pre.obj (op U)
  | .leaf _, s => s
  | .pair a b, (s, t) => raw U a s ⊗ₜ[Γ(X, U)] raw U b t

private def pure (U : X.Opens) : (a : Bracket X) → Family U a → Γ(a.sheaf, U)
  | .leaf _, s => s
  | .pair a b, (s, t) => localTensor _ _ U (pure U a s) (pure U b t)

private lemma unit_raw (U : X.Opens) (a : Bracket X) (p : Family U a) :
    a.unit.app' (op U) (raw U a p) = pure U a p := by
  induction a with
  | leaf => rfl
  | pair a b ha hb =>
    obtain ⟨s, t⟩ := p
    change localTensor _ _ U (a.unit.app' (op U) (raw U a s)) (b.unit.app' (op U) (raw U b t)) = _
    rw [ha, hb]
    rfl

private lemma induction_raw (U : X.Opens) (a : Bracket X) (P : a.pre.obj (op U) → Prop)
    (zero : P 0) (pure : ∀ p, P (raw U a p)) (add : ∀ x y, P x → P y → P (x + y)) : ∀ x, P x := by
  induction a with
  | leaf => exact pure
  | pair a b ha hb =>
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => exact add x y hx hy
    | tmul x y =>
      refine ha (fun x ↦ P (x ⊗ₜ[Γ(X, U)] y)) (by simpa using zero) (fun p ↦ ?_)
        (fun a b h k ↦ by simpa only [TensorProduct.add_tmul] using add _ _ h k) x
      refine hb (fun y ↦ P (raw U a p ⊗ₜ[Γ(X, U)] y)) (by simpa using zero)
        (fun q ↦ pure (p, q)) (fun a b h k ↦ ?_) y
      simpa only [TensorProduct.tmul_add] using add _ _ h k

private lemma hom_ext (a : Bracket X) {M : X.Modules} {f g : a.sheaf ⟶ M}
    (h : ∀ U p, ev f U (pure U a p) = ev g U (pure U a p)) : f = g := by
  let adj := NativeTensorComparisons.moduleAdjunction X
  let k := (adj.homEquiv _ _).symm a.unit
  have : IsIso ((sheafifyModules X).map a.unit) :=
    (NativeTensorComparisons.localIso_iff X _).1 a.unit_local
  have : IsIso adj.counit := by
    change IsIso (PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj)).counit
    infer_instance
  have : IsIso k := by
    change IsIso ((sheafifyModules X).map a.unit ≫ adj.counit.app _)
    infer_instance
  apply (cancel_epi k).1
  apply (adj.homEquiv _ M).injective
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right]
  simp only [k, Equiv.apply_symm_apply]
  ext1 U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  apply induction_raw U.unop a
  · simp
  · intro p
    change ev f U.unop (a.unit.app' U (raw U.unop a p)) = ev g U.unop (a.unit.app' U
      (raw U.unop a p))
    rw [unit_raw]; exact h _ _
  · intro x y hx hy
    simp only [map_add, hx, hy]

end Bracket

private lemma mod_comp {X : Scheme.{0}} {L M N : DivisorObject X} (k : L ⟶ M) (h : M ⟶ N) :
    (k ≫ h).iso.hom = k.iso.hom ≫ h.iso.hom := rfl

private lemma mod_id {X : Scheme.{0}} (L : DivisorObject X) : (𝟙 L :
    DivisorObject.Hom L L).iso.hom = 𝟙 L.module := rfl

private lemma mod_inv {X : Scheme.{0}} {L M : DivisorObject X} (e : L ≅ M) :
    e.inv.iso.hom = e.hom.iso.inv :=
  congrArg Iso.inv (show DivisorObject.forget.mapIso e = e.hom.iso from Iso.ext rfl)

private lemma mod_tensor {X : Scheme.{0}} {A B C D : DivisorObject X} (a : A ⟶ B) (b : C ⟶ D) :
    (tensorHom lineLanding a b).iso.hom = tensorMap a.iso.hom b.iso.hom := rfl

private lemma ev_id {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (s : Γ(M, U)) :
    ev (𝟙 M) U s = s := rfl

private lemma ev_tensor {X : Scheme.{0}} {A B C D : X.Modules} (a : A ⟶ B) (b : C ⟶ D)
    (U : X.Opens) (s : Γ(A, U)) (t : Γ(C, U)) :
    ev (tensorMap a b) U (localTensor A C U s t) = localTensor B D U (ev a U s) (ev b U t) :=
  SheafTensorSections.tensorMap_tensorSection X A C U a b s t

private lemma ev_assoc {X : Scheme.{0}} (A B C : DivisorObject X) (U : X.Opens) (s t u) :
    ev (associator lineLanding sectionCoherence X A B C).hom.iso.hom U
      (localTensor _ _ U (localTensor _ _ U s t) u) = localTensor _ _ U s (localTensor _ _ U t u) :=
  NativeTensorComparisons.tensorAssociator_hom_apply_tmul X _ _ _ (op U) s t u

private lemma ev_assoc_inv {X : Scheme.{0}} (A B C : DivisorObject X) (U : X.Opens) (s t u) :
    ev (associator lineLanding sectionCoherence X A B C).inv.iso.hom U
      (localTensor _ _ U s (localTensor _ _ U t u)) = localTensor _ _ U (localTensor _ _
        U s t) u := by
  rw [mod_inv]
  exact NativeTensorComparisons.tensorAssociator_inv_apply_tmul X _ _ _ (op U) s t u

private lemma ev_left {X : Scheme.{0}} (M : DivisorObject X) (U : X.Opens) (r : Γ(X, U)) (t) :
    ev (leftUnitor lineLanding sectionCoherence X M).hom.iso.hom U (localTensor _ _ U r t) =
      r • t :=
  left_pure M.module U r t

private lemma ev_right {X : Scheme.{0}} (M : DivisorObject X) (U : X.Opens) (s) (r : Γ(X, U)) :
    ev (rightUnitor lineLanding sectionCoherence X M).hom.iso.hom U (localTensor _ _ U s r) =
      r • s :=
  right_pure M.module U s r

private lemma ev_swap {X : Scheme.{0}} (A B : DivisorObject X) (U : X.Opens) (s t) :
    ev (symmetry lineLanding sectionCoherence X A B).hom.iso.hom U (localTensor _ _ U s t) =
      localTensor _ _ U t s := swap_pure A.module B.module U s t

private lemma ev_smul {X : Scheme.{0}} {M N : X.Modules} (a : M ⟶ N) (U : X.Opens) (r : Γ(X, U))
    (s : Γ(M, U)) : ev a U (r • s) = r • ev a U s := (a.val.app (op U)).hom.map_smul r s

private lemma balance {X : Scheme.{0}} (M N : X.Modules) (U : X.Opens) (r : Γ(X, U))
    (s : Γ(M, U)) (t : Γ(N, U)) : localTensor M N U s (r • t) = localTensor M N U (r • s) t :=
  (SheafTensorSections.tensorSection_smul_right X M N U r s t).trans
    (SheafTensorSections.tensorSection_smul_left X M N U r s t).symm

private abbrev atom {X : Scheme.{0}} (L : DivisorObject X) : Bracket X := .leaf L.module

local infixr:68 " ⊞ " => Bracket.pair

-- Reduce a divisor diagram to its value on the local pure tensors of the indicated bracketing.
local macro "on_pure " t:term : tactic => `(tactic|
  (apply DivisorObject.Hom.ext; apply Iso.ext; apply Bracket.hom_ext $t))

section
local instance (X : Scheme.{0}) : MonoidalCategoryStruct (DivisorObject X) :=
  monoidalStruct lineLanding sectionCoherence X

variable {X : Scheme.{0}} {L L' M M' : DivisorObject X}

private lemma rawTensor (a : L ⟶ L') (b : M ⟶ M') : a ⊗ₘ b = tensorHom lineLanding a b := rfl
private lemma rawWhiskerLeft (L : DivisorObject X) (b : M ⟶ M') :
    L ◁ b = tensorHom lineLanding (𝟙 L) b := rfl
private lemma rawWhiskerRight (a : L ⟶ L') (M : DivisorObject X) :
    a ▷ M = tensorHom lineLanding a (𝟙 M) := rfl
private lemma rawLeft (L : DivisorObject X) : λ_ L =
    leftUnitor lineLanding sectionCoherence X L := rfl
private lemma rawRight (L : DivisorObject X) : ρ_ L =
    rightUnitor lineLanding sectionCoherence X L := rfl
private lemma rawAssoc (L M N : DivisorObject X) :
    α_ L M N = associator lineLanding sectionCoherence X L M N := rfl

end

private lemma chain {X : Scheme.{0}} {A B C : X.Modules} {f : A ⟶ B} {g : B ⟶ C}
    {U : X.Opens} {x : Γ(A, U)} {y : Γ(B, U)} {z : Γ(C, U)}
    (h : ev f U x = y) (k : ev g U y = z) : ev (f ≫ g) U x = z :=
  (congrArg (ev g U) h).trans k

private lemma pairStep {X : Scheme.{0}} {A B C D : X.Modules} {f : A ⟶ B} {g : C ⟶ D}
    {U : X.Opens} {s : Γ(A, U)} {s' : Γ(B, U)} {t : Γ(C, U)} {t' : Γ(D, U)}
    (h : ev f U s = s') (k : ev g U t = t') :
    ev (tensorMap f g) U (localTensor A C U s t) = localTensor B D U s' t' :=
  (ev_tensor f g U s t).trans (congrArg₂ (localTensor B D U) h k)

local macro "diagram" : tactic => `(tactic|
  simp only [Bracket.pure, atom, Bracket.sheaf, rawTensor, rawLeft, rawRight, rawAssoc,
    rawWhiskerLeft, rawWhiskerRight, mod_comp, mod_tensor, mod_id])

set_option maxHeartbeats 3000000 in
-- Check the pentagon and triangle on the generators of the iterated sheaf tensor.
@[instance_reducible] private def fiberMonoidal (X : Scheme.{0}) : MonoidalCategory
    (DivisorObject X) := by
  letI := monoidalStruct lineLanding sectionCoherence X
  apply MonoidalCategory.ofTensorHom
  · intro A B; apply DivisorObject.Hom.ext; apply Iso.ext
    exact tensorMap_id X _ _
  · intro X Y Z k; rfl
  · intro X Y k Z; rfl
  · intro A B C D E F a b c d; apply DivisorObject.Hom.ext; apply Iso.ext
    exact (tensorMap_comp _ _ _ _).symm
  · intro A B C A' B' C' a b c
    on_pure ((atom A ⊞ atom B) ⊞ atom C)
    rintro U ⟨⟨s, t⟩, u⟩; diagram
    exact (chain (pairStep (pairStep rfl rfl) rfl) (ev_assoc A' B' C' U _ _ _)).trans
      (chain (ev_assoc A B C U s t u) (pairStep rfl (pairStep rfl rfl))).symm
  · intro A B a; on_pure (atom (.unitObject X) ⊞ atom A)
    rintro U ⟨r, s⟩; diagram
    exact (chain (pairStep rfl rfl) (ev_left B U r _)).trans
      (chain (ev_left A U r s) (ev_smul a.iso.hom U r s)).symm
  · intro A B a; on_pure (atom A ⊞ atom (.unitObject X))
    rintro U ⟨s, r⟩; diagram
    exact (chain (pairStep rfl rfl) (ev_right B U _ r)).trans
      (chain (ev_right A U s r) (ev_smul a.iso.hom U r s)).symm
  · intro A B C D; on_pure (((atom A ⊞ atom B) ⊞ atom C) ⊞ atom D)
    rintro U ⟨⟨⟨s, t⟩, u⟩, v⟩; diagram
    exact (chain (pairStep (ev_assoc A B C U s t u) rfl)
      (chain (ev_assoc A (tensor lineLanding X B C) D U _ _ _) (pairStep rfl (ev_assoc B C D
        U t u v)))).trans
        (chain (ev_assoc (tensor lineLanding X A B) C D U _ u v) (ev_assoc A B
          (tensor lineLanding X C D) U s t _)).symm
  · intro A B; on_pure ((atom A ⊞ atom (.unitObject X)) ⊞ atom B)
    rintro U ⟨⟨s, r⟩, t⟩; diagram
    exact (chain (ev_assoc A (.unitObject X) B U s r t) (pairStep rfl (ev_left B U r t))).trans
      ((balance A.module B.module U r s t).trans (pairStep (ev_right A U s r) (ev_id B.module
        U t)).symm)

local instance (X : Scheme.{0}) : MonoidalCategory (DivisorObject X) := fiberMonoidal X

set_option maxHeartbeats 3000000 in
-- Both hexagons compare maps involving the nested sheafification adjunctions.
@[instance_reducible] private def fiberSymmetric (X : Scheme.{0}) : SymmetricCategory
    (DivisorObject X) where
  braiding := symmetry lineLanding sectionCoherence X
  braiding_naturality_right A {B C} k := by
    on_pure (atom A ⊞ atom B); rintro U ⟨s, t⟩; diagram
    exact (chain (pairStep rfl rfl) (ev_swap A C U _ _)).trans
      (chain (ev_swap A B U s t) (pairStep rfl rfl)).symm
  braiding_naturality_left {A B} k C := by
    on_pure (atom A ⊞ atom C); rintro U ⟨s, t⟩; diagram
    exact (chain (pairStep rfl rfl) (ev_swap B C U _ _)).trans
      (chain (ev_swap A C U s t) (pairStep rfl rfl)).symm
  hexagon_forward A B C := by
    on_pure ((atom A ⊞ atom B) ⊞ atom C); rintro U ⟨⟨s, t⟩, u⟩; diagram
    exact (chain (ev_assoc A B C U s t u)
      (chain (ev_swap A (B ⊗ C) U _ _) (ev_assoc B C A U t u s))).trans
        (chain (pairStep (ev_swap A B U s t) (ev_id C.module U u))
          (chain (ev_assoc B A C U t s u) (pairStep (ev_id B.module U t) (ev_swap A C U s u)))).symm
  hexagon_reverse A B C := by
    on_pure (atom A ⊞ atom B ⊞ atom C); rintro U ⟨s, t, u⟩; diagram
    exact (chain (ev_assoc_inv A B C U s t u)
      (chain (ev_swap (A ⊗ B) C U _ _) (ev_assoc_inv C A B U u s t))).trans
        (chain (pairStep (ev_id A.module U s) (ev_swap B C U t u))
          (chain (ev_assoc_inv A C B U s u t) (pairStep (ev_swap A C U s u) (ev_id B.module
            U t)))).symm
  symmetry A B := by
    on_pure (atom A ⊞ atom B); rintro U ⟨s, t⟩; diagram
    exact chain (ev_swap A B U s t) (ev_swap B A U t s)

private lemma ev_left_inv {X : Scheme.{0}} (A : DivisorObject X) (U : X.Opens) (s :
    Γ(A.module, U)) :
    ev (leftUnitor lineLanding sectionCoherence X A).inv.iso.hom U s = localTensor
      (structureModule X) A.module U 1 s := by
  rw [mod_inv]
  have h := left_pure A.module U 1 s
  rw [one_smul] at h
  calc
    _ = ev (tensorLeftUnit X A.module).inv U
        (ev (tensorLeftUnit X A.module).hom U (localTensor (structureModule X) A.module U 1 s)) :=
          congrArg _ h.symm
    _ = _ := by rw [← ev_comp, Iso.hom_inv_id]; rfl

private lemma ev_right_inv {X : Scheme.{0}} (A : DivisorObject X) (U : X.Opens) (s :
    Γ(A.module, U)) :
    ev (rightUnitor lineLanding sectionCoherence X A).inv.iso.hom U s = localTensor A.module
      (structureModule X) U s 1 := by
  rw [mod_inv]
  have h := right_pure A.module U s 1
  rw [one_smul] at h
  calc
    _ = ev (tensorRightUnit X A.module).inv U
        (ev (tensorRightUnit X A.module).hom U (localTensor A.module (structureModule X)
          U s 1)) := congrArg _ h.symm
    _ = _ := by rw [← ev_comp, Iso.hom_inv_id]; rfl

private lemma pulled_ext {X Y : Scheme.{0}} (f : X ⟶ Y) (a : Bracket Y) {M : X.Modules}
    {k l : (Scheme.Modules.pullback f).obj a.sheaf ⟶ M}
    (h : ∀ U p, ev k (f ⁻¹ᵁ U) (localPullback f _ U (Bracket.pure U a p)) =
      ev l (f ⁻¹ᵁ U) (localPullback f _ U (Bracket.pure U a p))) : k = l := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  exact Bracket.hom_ext a h

private abbrev unitIso {X Y : Scheme.{0}} (f : X ⟶ Y) := asIso (pullbackUnit lineLanding f)
private abbrev tensorIso' {X Y : Scheme.{0}} (f : X ⟶ Y) (L M : DivisorObject Y) :=
  asIso (pullbackTensor lineLanding sectionCoherence f (nativePullbackTensor f) L M)

private lemma mod_δ {X Y : Scheme.{0}} (f : X ⟶ Y) (A B : DivisorObject Y) :
    (tensorIso' f A B).inv.iso.hom =
      ((nativePullbackTensor f).comparison A.module B.module).hom := by
  rw [mod_inv]; rfl

private lemma mod_η {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (unitIso f).inv.iso.hom = (pullbackStructureModuleIso f).hom := by rw [mod_inv]; rfl

private lemma mod_pull {X Y : Scheme.{0}} (f : X ⟶ Y) {A B : DivisorObject Y} (a : A ⟶ B) :
    ((pullbackFunctor lineLanding f).map a).iso.hom = (Scheme.Modules.pullback f).map a.iso.hom :=
      rfl

local macro "on_pulled " f:term:max t:term : tactic => `(tactic|
  (apply DivisorObject.Hom.ext; apply Iso.ext; apply pulled_ext $f $t))

private lemma pullStep {X Y : Scheme.{0}} (f : X ⟶ Y) {M N : Y.Modules} {a : M ⟶ N}
    {U : Y.Opens} {s : Γ(M, U)} {t : Γ(N, U)} (h : ev a U s = t) :
    ev ((Scheme.Modules.pullback f).map a) (f ⁻¹ᵁ U) (localPullback f M U s) =
      localPullback f N U t := (pull_map f a U s).trans (congrArg (localPullback f N U) h)

set_option maxHeartbeats 3000000 in
-- The coherence fields compare iterated tensors on both sides of the adjunction.
@[instance_reducible] private def inverseImageMonoidal {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (pullbackFunctor lineLanding f).Monoidal := by
  let P := nativePullbackTensor f
  let F := pullback lineLanding f
  refine (Functor.CoreMonoidal.mk' (F := pullbackFunctor lineLanding f)
    (unitIso f) (tensorIso' f) ?_ ?_ ?_ ?_ ?_).toMonoidal
  · intro A B k C
    apply DivisorObject.Hom.ext; apply Iso.ext
    have h := P.naturality k.iso.hom (𝟙 C.module)
    rw [(Scheme.Modules.pullback f).map_id C.module] at h
    simp only [mod_comp, rawWhiskerRight, mod_tensor, mod_pull, mod_δ, mod_id]
    exact h.symm
  · intro A B C k
    apply DivisorObject.Hom.ext; apply Iso.ext
    have h := P.naturality (𝟙 C.module) k.iso.hom
    rw [(Scheme.Modules.pullback f).map_id C.module] at h
    simp only [mod_comp, rawWhiskerLeft, mod_tensor, mod_pull, mod_δ, mod_id]
    exact h.symm
  · intro A B C; on_pulled f ((atom A ⊞ atom B) ⊞ atom C); rintro U ⟨⟨s, t⟩, u⟩
    diagram
    simp only [mod_δ, mod_pull]
    let V := f ⁻¹ᵁ U
    let ps := localPullback f A.module U s
    let pt := localPullback f B.module U t
    let pu := localPullback f C.module U u
    exact (chain (compare_preimage f P (A ⊗ B).module C.module U (localTensor _ _ U s t) u)
      (chain (pairStep (compare_preimage f P A.module B.module U s t) (ev_id (F C).module V pu))
        (ev_assoc (F A) (F B) (F C) V ps pt pu))).trans
      (chain (pullStep f (ev_assoc A B C U s t u))
        (chain (compare_preimage f P A.module (B ⊗ C).module U s (localTensor _ _ U t u))
          (pairStep (ev_id (F A).module V ps) (compare_preimage f P B.module C.module U t u)))).symm
  · intro A; on_pulled f (atom A); intro U s
    diagram
    simp only [mod_δ, mod_η, mod_pull]
    let ps := localPullback f A.module U s
    have h := (pull_unit f U 1).trans (map_one (f.app U).hom)
    exact (ev_left_inv (F A) (f ⁻¹ᵁ U) ps).trans
      (chain (pullStep f (ev_left_inv A U s))
        (chain (compare_preimage f P (structureModule Y) A.module U 1 s)
          (pairStep h (ev_id (F A).module _ ps)))).symm
  · intro A; on_pulled f (atom A); intro U s
    diagram
    simp only [mod_δ, mod_η, mod_pull]
    let ps := localPullback f A.module U s
    have h := (pull_unit f U 1).trans (map_one (f.app U).hom)
    exact (ev_right_inv (F A) (f ⁻¹ᵁ U) ps).trans
      (chain (pullStep f (ev_right_inv A U s))
        (chain (compare_preimage f P A.module (structureModule Y) U s 1)
          (pairStep (ev_id (F A).module _ ps) h))).symm

private lemma id_apply {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (s : Γ(M, U)) :
    ev ((Scheme.Modules.pullbackId X).hom.app M) U (localPullback (𝟙 X) M U s) = s := by
  have h := CategoryTheory.unit_conjugateEquiv Adjunction.id
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)) (Scheme.Modules.pullbackId X).hom M
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at h
  exact (congrArg (fun k ↦ ev k U s) h).symm

private lemma comp_apply {X Y Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X) (M : X.Modules)
    (U : X.Opens) (s : Γ(M, U)) :
    ev ((Scheme.Modules.pullbackComp f g).inv.app M) ((f ≫ g) ⁻¹ᵁ U) (localPullback (f ≫ g) M U s) =
      localPullback f _ (g ⁻¹ᵁ U) (localPullback g M U s) := by
  have h := CategoryTheory.unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)) (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at h
  exact (congrArg (fun k ↦ ev k U s) h).symm

private def identityComparison (X : Scheme.{0}) : pullbackFunctor lineLanding (𝟙 X) ≅ 𝟭
    (DivisorObject X) :=
  NatIso.ofComponents (fun M ↦ asIso (show pullback lineLanding (𝟙 X) M ⟶ M from
    ⟨(Scheme.Modules.pullbackId X).app M.module, by
      apply section_ext_preimage (𝟙 X); intro U
      rw [ev_comp, pull_one]; exact id_apply M.module U _⟩)) fun k ↦ by
    apply DivisorObject.Hom.ext; apply Iso.ext
    exact (Scheme.Modules.pullbackId X).hom.naturality k.iso.hom

private def compositeComparison {X Y Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X) :
    pullbackFunctor lineLanding g ⋙ pullbackFunctor lineLanding f ≅ pullbackFunctor lineLanding
      (f ≫ g) :=
  NatIso.ofComponents (fun M ↦ asIso (show pullback lineLanding f (pullback lineLanding g M) ⟶
      pullback lineLanding (f ≫ g) M from
    ⟨(Scheme.Modules.pullbackComp f g).app M.module, by
      apply (Iso.eq_comp_inv _).1
      apply section_ext_preimage (f ≫ g); intro U
      change ev (pullback lineLanding f (pullback lineLanding g M)).sectionMap (f ⁻¹ᵁ
        (g ⁻¹ᵁ U)) 1 = _
      rw [pull_one, pull_one, ev_comp, pull_one]
      exact (comp_apply f g M.module U _).symm⟩)) fun k ↦ by
    apply DivisorObject.Hom.ext; apply Iso.ext
    exact (Scheme.Modules.pullbackComp f g).hom.naturality k.iso.hom

private def nativeRealization : Realization lineLanding sectionCoherence where
  monoidal := fiberMonoidal
  data_eq _ := rfl
  symmetric := fiberSymmetric
  unit_eq _ := rfl
  tensor_eq _ _ _ := rfl
  symmetry_eq _ _ _ := by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
  pullbackTensorData := nativePullbackTensor
  pullbackMonoidal := inverseImageMonoidal
  pullback_unit f := by
    simp only [eqToHom_refl, Category.id_comp,
      (pullbackFunctor lineLanding f).map_id]
    rfl
  pullback_tensor f _ _ := by
    simp only [eqToHom_refl, Category.id_comp,
      (pullbackFunctor lineLanding f).map_id]
    rfl
  pullbackIdentity := identityComparison
  identity_module _ _ := rfl
  pullbackComposition := compositeComparison
  composition_module _ _ _ := rfl

end MathlibExt.AlgebraicGeometry.DivisorNativeOperations

namespace WantedExt.AlgebraicGeometry.DivisorNativeOperations

open MathlibExt.AlgebraicGeometry.DivisorNativeOperations

/-- **Tensor products and pullbacks of line bundles with sections.** For a scheme $X$, let
`DivisorObject X` be the groupoid of line bundles on $X$ with a section, with section-preserving
isomorphisms (Borne–Vistoli, Examples 2.5(a)). The data consist of: the facts that tensor products
of such line bundles, and their pullbacks along morphisms of schemes, are line bundles, and that
the canonical map from the pullback of the structure sheaf to the structure sheaf is an
isomorphism (`Landing`); the facts that the unitors, symmetry and associator of tensor products of
modules, and the comparisons of pullback with tensor products, preserve the sections
(`Coherence`); and (`Realization`) for every scheme $X$ a symmetric monoidal structure on
`DivisorObject X` whose tensor product, unit, unitors, associator and symmetry are the tensor
product of modules with the tensor product of the sections, the structure sheaf with its unit
section, and these module isomorphisms, and for every morphism $f$ of schemes a monoidal structure
on pullback along $f$ whose unit and tensor maps are the canonical ones, with pullback along
identities and along composites identified through the corresponding isomorphisms of module
pullbacks. -/
public noncomputable def nativeDivisors : NativeDivisors :=
  ⟨lineLanding, sectionCoherence, nativeRealization⟩

end WantedExt.AlgebraicGeometry.DivisorNativeOperations
