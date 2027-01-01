/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Realization

/-!
# Clearing a common factor on local sections

For a fraction realization in a Deligne–Faltings chart, clearing after a common multiplication of
numerator and denominator is compatible with multiplication of local sections, including two
successive refinements.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory Algebra AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries AlgebraicLineBundleFamilies LineBundleTaskContracts
open NativeTensorComparisons
open DeligneFaltingsCategories ParabolicSheafCategories
open Scheme.Modules
open scoped TensorProduct
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies (localTensor)
universe u

namespace FractionDescent
noncomputable section
variable {X : Scheme.{u}} {P : CommMonCat.{u}} {U : X.Opens}

/-- Morphisms from the native module tensor are determined on pure local tensors. -/
lemma tensor_ext {L M T : X.Modules} {f g : moduleTensor X L M ⟶ T}
    (h : ∀ (V : X.Opens) (l : Γ(L, V)) (m : Γ(M, V)), f.app V (localTensor _ _ _ l m) = g.app V
      (localTensor _ _ _ l m)) : f = g := by
  apply ((moduleAdjunction X).homEquiv _ _).injective
  apply PresheafOfModules.hom_ext
  rintro ⟨V⟩
  exact ModuleCat.MonoidalCategory.tensor_ext (h V)

/-- Tensoring two maps applies each map to its own factor of a pure section. -/
lemma tensorMap_elem {B C M N : X.Modules} (f : B ⟶ C) (g : M ⟶ N) (b : Γ(B, U)) (m : Γ(M, U)) :
    (tensorMap f g).app U (localTensor _ _ _ b m) = localTensor _ _ _ (f.app U b) (g.app U m) := by
  rw [tensorMap_eq]
  exact unit_naturality_apply X ((forgetModules X).map f ⊗ₘ (forgetModules X).map g) _ (b ⊗ₜ[Γ(X,
    U)] m)

/-- Maps from `L ⊗ (B ⊗ C)` are equal if they agree on `a ⊗ (b ⊗ c)` on every open. -/
lemma right_pair_ext {L B C T : X.Modules} {f g : moduleTensor X L (moduleTensor X B C) ⟶ T}
    (h : ∀ (V : X.Opens) (a : Γ(L, V)) (b : Γ(B, V)) (c : Γ(C, V)),
      f.app V (localTensor _ _ _ a (localTensor _ _ _ b c)) = g.app V (localTensor _ _ _ a
        (localTensor _ _ _ b c))) : f
        = g := by
  apply (cancel_epi (tripleRight X L B C)).mp
  apply ((moduleAdjunction X).homEquiv _ _).injective
  apply PresheafOfModules.hom_ext
  rintro ⟨V⟩
  apply ModuleCat.hom_ext
  apply TensorProduct.ext_threefold (R := Γ(X, V)) (M := Γ(L, V)) (N := Γ(B, V)) (P := Γ(C, V))
  intro a b c
  let η := (moduleAdjunction X).unit
  let triple := ((L.val ⊗ B.val) ⊗ C.val)
  let z := (η.app triple).app' (op V) ((a ⊗ₜ[Γ(X, V)] b) ⊗ₜ[Γ(X, V)] c)
  have hz : (tripleRight X L B C).app V z = localTensor _ _ _ a (localTensor _ _ _ b c) :=
    unit_naturality_apply X ((α_ L.val B.val C.val).hom ≫ (L.val ◁ η.app (B.val ⊗ C.val))) _
      ((a ⊗ₜ[Γ(X, V)] b) ⊗ₜ[Γ(X, V)] c)
  change f.app V ((tripleRight X L B C).app V z) = g.app V ((tripleRight X L B C).app V z)
  rw [hz]; exact h V a b c

/-- The product of two local sections in their labelled chart lines. -/
def mulElem (D : DeligneFaltingsChart X P) {a b : P} (s : Γ(D.module a, U)) (t : Γ(D.module b, U)) :
    Γ(D.module (a * b), U) := (D.multiplication a b).hom.app U (localTensor _ _ _ s t)

/-- Transport a local chart section along equality of its label. -/
def transport (D : DeligneFaltingsChart X P) {a b : P} (h : a = b) (s : Γ(D.module a,
    U)) : Γ(D.module b, U) :=
  (eqToHom (congrArg D.module h)).app U s

/-- Transport followed by transport along the reverse label equality fixes the section. -/
lemma untransport (D : DeligneFaltingsChart X P) {a b : P} (h : a = b) (s : Γ(D.module a, U)) :
    transport D h.symm (transport D h s) = s := by subst b; rfl

/-- The two products of three sections agree after transporting the label. -/
lemma mulElem_assoc (D : DeligneFaltingsChart X P) {a b c : P}
    (x : Γ(D.module a, U)) (y : Γ(D.module b, U)) (z : Γ(D.module c, U)) :
    mulElem D (mulElem D x y) z = transport D (mul_assoc a b c).symm (mulElem D x (mulElem D y
      z)) := by
  let A := D.module a
  let B := D.module b
  let C := D.module c
  let t := ((moduleAdjunction X).unit.app ((A.val ⊗ B.val) ⊗ C.val)).app' (op U)
    ((x ⊗ₜ[Γ(X, U)] y) ⊗ₜ[Γ(X, U)] z)
  have l : (tripleLeft X A B C).app U t = localTensor _ _ _ (localTensor _ _ _ x y) z :=
    unit_naturality_apply X (((moduleAdjunction X).unit.app (A.val ⊗ B.val)) ▷ C.val) _ _
  have r : (tripleRight X A B C).app U t = localTensor _ _ _ x (localTensor _ _ _ y z) :=
    unit_naturality_apply X ((α_ A.val B.val C.val).hom ≫ A.val ◁ (moduleAdjunction X).unit.app
      (B.val ⊗ C.val)) _ _
  have h := congrArg (fun m : tripleTensor X A B C ⟶ D.module ((a * b) * c) ↦ m.app U t)
    (D.associativity a b c)
  change (D.multiplication (a * b) c).hom.app U ((tensorMap (D.multiplication a b).hom (𝟙 C)).app U
    ((tripleLeft X A B C).app U t)) = transport D (mul_assoc a b c).symm ((D.multiplication a
      (b * c)).hom.app U
      ((tensorMap (𝟙 A) (D.multiplication b c).hom).app U ((tripleRight X A B C).app U t))) at h
  rw [l, r, tensorMap_elem, tensorMap_elem, Hom.id_app, ConcreteCategory.id_apply, Hom.id_app,
    ConcreteCategory.id_apply] at h
  exact h

variable {D : DeligneFaltingsChart X P} {w : Groupification P}

/-- Multiply two local chart sections with the result transported to a specified label. -/
def push {a b c : P} (h : a * b = c) (x : Γ(D.module a, U)) (y : Γ(D.module b, U)) : Γ(D.module c,
    U) :=
  transport D h (mulElem D x y)

/-- Rebracketing transported section products agrees with transport of their common result. -/
lemma push_assoc {a b c ab abc : P} (hab : a * b = ab) (h : ab * c = abc) (h' : a * (b * c) = abc)
    (x : Γ(D.module a, U)) (y : Γ(D.module b, U)) (z : Γ(D.module c, U)) :
    push h (push hab x y) z = push h' x (mulElem D y z) := by
  cases hab; cases h
  exact mulElem_assoc D x y z

/-- Evaluate the clearing isomorphism on a section of the line and a denominator section. -/
def Realization.act {r : Rep w} (H : Realization D r) (x : Γ(H.line, U)) (b : Γ(D.module r.den,
    U)) : Γ(D.module r.num, U) :=
  H.clear.hom.app U (localTensor _ _ _ x b)

/-- Clearing a stabilized fraction multiplies the original cleared section by the stabilizing
section. -/
lemma Realization.act_along {r s : Rep w} (H : Realization D r) (f : r ⟶ s) (x : Γ(H.line, U))
    (b : Γ(D.module r.den, U)) (z : Γ(D.module f.factor, U)) :
    (H.along f).act x (push f.den b z) = transport D f.num (mulElem D (H.act x b) z) := by
  dsimp only [Realization.act, Realization.along, Iso.trans_hom,
    NativeTensorComparisons.tensorIso, Iso.refl_hom,
    Iso.symm_hom, eqToIso.hom, push, Hom.comp_app, ConcreteCategory.comp_apply]
  simp only [tensorMap_elem, Hom.id_app, ConcreteCategory.id_apply, Hom.comp_app,
    ConcreteCategory.comp_apply]
  rw [show (eqToHom (congrArg D.module f.den.symm)).app U (transport D f.den (mulElem D b z))
    = _ from
    untransport D f.den (mulElem D b z)]
  have cancel : (D.multiplication r.den f.factor).inv.app U (mulElem D b z) = localTensor _ _ _ b
    z :=
    congrArg (fun m : moduleTensor X (D.module r.den) (D.module f.factor) ⟶ _ ↦ m.app U
      (localTensor _ _ _ b z))
      (D.multiplication r.den f.factor).hom_inv_id
  rw [cancel]
  have rotate : (tensorAssociator X H.line (D.module r.den) (D.module f.factor)).inv.app U
      (localTensor _ _ U x (localTensor _ _ U b z)) = localTensor _ _ U (localTensor _ _ U x b) z :=
    tensorAssociator_inv_apply_tmul X H.line (D.module r.den) (D.module f.factor) (op U) x b z
  rw [rotate, tensorMap_elem, Hom.id_app, ConcreteCategory.id_apply]
  rfl

/-- Consecutive and composite refinements clear the same local test sections. -/
lemma Realization.act_along_comp {r s t : Rep w} (H : Realization D r) (f : r ⟶ s) (g : s ⟶ t)
    (x : Γ(H.line, U)) (b : Γ(D.module r.den, U)) (y : Γ(D.module f.factor, U)) (z : Γ(D.module
      g.factor, U)) :
    ((H.along f).along g).act x (push g.den (push f.den b y) z) = (H.along (f ≫ g)).act x
      (push g.den
      (push f.den b y) z) := by
  refine ((H.along f).act_along g x (push f.den b y) z).trans ?_
  refine (congrArg (fun s ↦ push g.num s z) (H.act_along f x b y)).trans ?_
  refine (push_assoc f.num g.num (f ≫ g).num (H.act x b) y z).trans ?_
  exact ((H.act_along (f ≫ g) x b (mulElem D y z)).symm.trans
    (congrArg ((H.along (f ≫ g)).act x) (push_assoc f.den g.den (f ≫ g).den b y z).symm))

end
end FractionDescent

end
