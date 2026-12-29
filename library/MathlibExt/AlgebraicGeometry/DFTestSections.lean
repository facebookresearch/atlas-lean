/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFPullbackFrames
public import MathlibExt.AlgebraicGeometry.DFEtaleFunctions
import MathlibExt.AlgebraicGeometry.RootStackArtin.PullbackAssociativity

/-!
# Sections of a pulled module on test schemes

Use the canonical comparison for a composite of scheme maps to transport a section
along a map of tests. The transport is independent of the factorization.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X Y Z W : Scheme.{u}}

/-- A global section on a test scheme of the native pullback of a module. -/
abbrev TestSection (L : X.Modules) (p : Y ⟶ X) := Γ((pullback p).obj L, ⊤)

namespace TestSection

variable {L M : X.Modules} {p : Y ⟶ X} {q : Z ⟶ X} {r : W ⟶ X} {U : X.Opens}

/-- Evaluate a section over an open set at a test map landing in that open set. -/
def eval (p : Y ⟶ X) (h : ⊤ ≤ p ⁻¹ᵁ U) (s : Γ(L, U)) : TestSection L p :=
  localPullbackOn p L U ⊤ h s

/-- The comparison for a given factorization of a test map. -/
def compare (L : X.Modules) (f : Z ⟶ Y) (e : f ≫ p = q) :
    (pullback f).obj ((pullback p).obj L) ≅ (pullback q).obj L :=
  (pullbackComp f p).app L ≪≫ (pullbackCongr e).app L

/-- Transport of a section along a map of tests over the same base. -/
def res (f : Z ⟶ Y) (e : f ≫ p = q) (s : TestSection L p) : TestSection L q :=
  (compare L f e).hom.app ⊤ (eval f (U := ⊤) le_rfl s)

/-- Action of a module morphism on a test. -/
def map (p : Y ⟶ X) (φ : L ⟶ M) (s : TestSection L p) : TestSection M p :=
  ((pullback p).map φ).app ⊤ s

variable (f : Z ⟶ Y) (e : f ≫ p = q) (g : W ⟶ Z) (d : g ≫ q = r)

/-- For a test `p` landing in `U` and `f ≫ p = q`, restricting the evaluation of a section on
`U` along `f` gives its evaluation at `q`. -/
theorem res_eval (h : ⊤ ≤ p ⁻¹ᵁ U) (s : Γ(L, U)) :
    res f e (eval p h s) = eval q (by rw [← e]; exact fun _ _ => h trivial) s := by
  subst q
  exact comp_hom_localPullbackOn p h f (W := ⊤) le_rfl s

/-- Restriction along a map `f` of tests is semilinear for `f.appTop` on global functions. -/
theorem res_smul (a : Γ(Y, ⊤)) (s : TestSection L p) :
    res f e (a • s) = f.appTop a • res f e s := by
  unfold res eval
  rw [localPullbackOn_smul, Hom.app_smul]
  exact congrArg (fun b : Γ(Z, ⊤) => b • _) (ConcreteCategory.congr_hom
    (f.appLE_eq_app (U := ⊤)) a)

/-- Evaluation commutes with module maps by `map_localPullbackOn` on the whole test. -/
theorem map_eval (p : Y ⟶ X) (φ : L ⟶ M) (h : ⊤ ≤ p ⁻¹ᵁ U) (s : Γ(L, U)) :
    map p φ (eval p h s) = eval p h (φ.app U s) := map_localPullbackOn p h φ s

/-- Evaluation respects scalar multiplication by `localPullbackOn_smul` on the whole test. -/
theorem eval_smul (p : Y ⟶ X) (h : ⊤ ≤ p ⁻¹ᵁ U) (a : Γ(X, U)) (s : Γ(L, U)) :
    eval p h (a • s) = p.evalOn U h a • eval p h s := localPullbackOn_smul p h a s

/-- Applying a module morphism to a test section commutes with restriction along a map of tests. -/
theorem map_res (φ : L ⟶ M) (s : TestSection L p) :
    map q φ (res f e s) = res f e (map p φ s) := by
  subst q
  have he : (compare L f rfl (p := p)).hom ≫ (pullback (f ≫ p)).map φ =
      (pullback f).map ((pullback p).map φ) ≫ (compare M f rfl (p := p)).hom := by
    simpa [compare, pullbackCongr] using ((pullbackComp f p).hom.naturality φ).symm
  unfold map res eval
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, he, Hom.comp_app,
    ConcreteCategory.comp_apply, map_localPullbackOn]

/-- For `f ≫ p = q` and `g ≫ q = r`, the two successive test comparisons agree with
comparison along `g ≫ f` via `RootStackArtin.BaseFrames.pbOver_coherence`. -/
theorem compare_assoc (L : X.Modules) :
    (pullback g).map (compare L f e).hom ≫ (compare L g d).hom =
      (pullbackComp g f).hom.app ((pullback p).obj L) ≫
        (compare L (g ≫ f) (by rw [Category.assoc, e, d])).hom := by
  simpa only [compare, Iso.trans_hom, Iso.app_hom, Category.assoc] using
    (RootStackArtin.BaseFrames.pbOver_coherence g f p q r e d L).symm

/-- Restricting a test section along `f` and then `g` gives its restriction along `g ≫ f`. -/
theorem res_res (s : TestSection L p) :
    res g d (res f e s) = res (g ≫ f) (by rw [Category.assoc, e, d]) s := by
  unfold res eval
  rw [← map_localPullbackOn, ← ConcreteCategory.comp_apply, ← Hom.comp_app,
    compare_assoc, Hom.comp_app, ConcreteCategory.comp_apply]
  exact congrArg ((compare L (g ≫ f) (by rw [Category.assoc, e, d])).hom.app ⊤)
    (comp_hom_localPullbackOn f (U := ⊤) (V := ⊤) le_rfl g (W := ⊤) le_rfl s)

/-- Restricting a test section along the identity of its test scheme leaves it unchanged. -/
theorem res_id (s : TestSection L p) :
    res (𝟙 Y) (Category.id_comp p) s = s := by
  have h := NatTrans.congr_app (pseudofunctor_right_unitality p) L
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    eqToHom_app] at h
  erw [Category.comp_id] at h
  have e : (compare L (𝟙 Y) (Category.id_comp p)).hom =
      (pullbackId Y).hom.app ((pullback p).obj L) := by
    apply (cancel_epi ((pullbackComp (𝟙 Y) p).inv.app L)).mp
    erw [h]
    simp [compare, pullbackCongr]
  unfold res eval
  rw [e]
  refine (id_localPullbackOn (U := ⊤) (U' := ⊤) (L := (pullback p).obj L) le_rfl s).trans ?_
  simp

end TestSection
end AlgebraicGeometry.Scheme.Modules
