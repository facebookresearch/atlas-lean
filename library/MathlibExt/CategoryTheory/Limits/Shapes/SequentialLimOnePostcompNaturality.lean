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

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOnePostcomp
public import Mathlib.CategoryTheory.Whiskering

/-!
# Naturality of the sequential lim-one comparison

The product and cokernel comparisons are natural in a transformation between
the postcomposing functors.
-/

public noncomputable section

set_option autoImplicit false
set_option warningAsError true

open CategoryTheory Opposite

namespace CategoryTheory.Limits

universe v u v' u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable [HasCountableProducts C] [HasCountableProducts D]
variable {F G : C ⥤ D} [PreservesLimitsOfShape (Discrete ℕ) F]
  [PreservesLimitsOfShape (Discrete ℕ) G]

/-- A natural transformation of postcomposing functors commutes with the product comparison. -/
@[reassoc]
theorem sequentialProductFunctorIso_naturality_functor (A : ℕᵒᵖ ⥤ C) (α : F ⟶ G) :
    α.app (sequentialProduct A) ≫ (sequentialProductFunctorIso G A).hom =
      (sequentialProductFunctorIso F A).hom ≫ sequentialProductMap (Functor.whiskerLeft A α) := by
  apply Pi.hom_ext
  intro n
  let P := sequentialProduct A
  let X := A.obj (op n)
  let p : P ⟶ X := Pi.π (fun i : ℕ => A.obj (op i)) n
  let pF : sequentialProduct (A ⋙ F) ⟶ F.obj X := Pi.π (fun i : ℕ => F.obj (A.obj (op i))) n
  let pG : sequentialProduct (A ⋙ G) ⟶ G.obj X := Pi.π (fun i : ℕ => G.obj (A.obj (op i))) n
  let e := sequentialProductFunctorIso F A
  let d := sequentialProductFunctorIso G A
  let a := sequentialProductMap (Functor.whiskerLeft A α)
  change (α.app P ≫ d.hom) ≫ pG = (e.hom ≫ a) ≫ pG
  have hF : e.hom ≫ pF = F.map p := by
    simp only [e, pF, p, sequentialProductFunctorIso, PreservesProduct.iso_hom, piComparison_comp_π]
  have hG : d.hom ≫ pG = G.map p := by
    simp only [d, pG, p, sequentialProductFunctorIso, PreservesProduct.iso_hom, piComparison_comp_π]
  have ha : a ≫ pG = pF ≫ α.app X := sequentialProductMap_π (Functor.whiskerLeft A α) n
  have hL : (α.app P ≫ d.hom) ≫ pG = α.app P ≫ G.map p :=
    (Category.assoc (α.app P) d.hom pG).trans
      (congrArg (fun g : G.obj P ⟶ G.obj X => α.app P ≫ g) hG)
  have hR : (e.hom ≫ a) ≫ pG = F.map p ≫ α.app X :=
    (Category.assoc e.hom a pG).trans
      ((congrArg (fun g : sequentialProduct (A ⋙ F) ⟶ G.obj X => e.hom ≫ g) ha).trans
        ((Category.assoc e.hom pF (α.app X)).symm.trans
          (congrArg (fun g : F.obj P ⟶ F.obj X => g ≫ α.app X) hF)))
  exact hL.trans ((α.naturality p).symm.trans hR.symm)

variable [Preadditive C] [Preadditive D] [HasCokernels C] [HasCokernels D]
  [F.Additive] [G.Additive] [PreservesColimitsOfShape WalkingParallelPair F]
  [PreservesColimitsOfShape WalkingParallelPair G]

/-- The corresponding square on the concrete sequential lim-one quotients. -/
@[reassoc]
theorem sequentialLimOnePostcompIso_hom_naturality (A : ℕᵒᵖ ⥤ C) (α : F ⟶ G) :
    α.app (sequentialLimOne A) ≫ (sequentialLimOnePostcompIso G A).hom =
      (sequentialLimOnePostcompIso F A).hom ≫ sequentialLimOneMap (Functor.whiskerLeft A α) := by
  let P := sequentialProduct A
  let L := sequentialLimOne A
  let p : P ⟶ L := sequentialLimOneπ A
  let f : F.obj P ⟶ F.obj L := F.map p
  let g : G.obj P ⟶ G.obj L := G.map p
  let e := sequentialLimOnePostcompIso F A
  let d := sequentialLimOnePostcompIso G A
  let j := sequentialProductFunctorIso F A
  let k := sequentialProductFunctorIso G A
  let pF := sequentialLimOneπ (A ⋙ F)
  let pG := sequentialLimOneπ (A ⋙ G)
  let β := Functor.whiskerLeft A α
  let a := sequentialProductMap β
  let b := sequentialLimOneMap β
  have hF : f ≫ e.hom = j.hom ≫ pF := map_sequentialLimOneπ_postcompIso_hom F A
  have hG : g ≫ d.hom = k.hom ≫ pG := map_sequentialLimOneπ_postcompIso_hom G A
  have hf : (j.hom ≫ pF) ≫ e.inv = f :=
    (congrArg (fun x : F.obj P ⟶ sequentialLimOne (A ⋙ F) => x ≫ e.inv) hF.symm).trans
      ((Category.assoc f e.hom e.inv).trans
        ((congrArg (fun x : F.obj L ⟶ F.obj L => f ≫ x) e.hom_inv_id).trans (Category.comp_id f)))
  let _ : Epi f := hf ▸ (inferInstance : Epi ((j.hom ≫ pF) ≫ e.inv))
  change α.app L ≫ d.hom = e.hom ≫ b
  apply (cancel_epi f).1
  have hNat : f ≫ α.app L = α.app P ≫ g := α.naturality p
  have hL : f ≫ (α.app L ≫ d.hom) = (α.app P ≫ k.hom) ≫ pG :=
    (Category.assoc f (α.app L) d.hom).symm.trans
      ((congrArg (fun x : F.obj P ⟶ G.obj L => x ≫ d.hom) hNat).trans
        ((Category.assoc (α.app P) g d.hom).trans
          ((congrArg (fun x : G.obj P ⟶ sequentialLimOne (A ⋙ G) => α.app P ≫ x) hG).trans
            (Category.assoc (α.app P) k.hom pG).symm)))
  have hb : pF ≫ b = a ≫ pG := sequentialLimOneπ_comp_map β
  have hR : f ≫ (e.hom ≫ b) = (j.hom ≫ a) ≫ pG :=
    (Category.assoc f e.hom b).symm.trans
      ((congrArg (fun x : F.obj P ⟶ sequentialLimOne (A ⋙ F) => x ≫ b) hF).trans
        ((Category.assoc j.hom pF b).trans
          ((congrArg (fun x : sequentialProduct (A ⋙ F) ⟶ sequentialLimOne (A ⋙ G) =>
              j.hom ≫ x) hb).trans
            (Category.assoc j.hom a pG).symm)))
  have hP : α.app P ≫ k.hom = j.hom ≫ a := sequentialProductFunctorIso_naturality_functor A α
  exact hL.trans
    ((congrArg (fun x : F.obj P ⟶ sequentialProduct (A ⋙ G) => x ≫ pG) hP).trans hR.symm)

end CategoryTheory.Limits
