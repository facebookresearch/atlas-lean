/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.CategoryTheory.Abelian.Injective.FunctorialCokernelResolution
public import MathlibExt.CategoryTheory.Abelian.Injective.OpDuality
public import MathlibExt.Algebra.Homology.CartanEilenberg.Int
public import MathlibExt.Algebra.Homology.ExactCoefficientBoundaries
public meta import Mathlib.Tactic.Ext
public meta import Lean.Elab.Tactic.Omega

/-!
# Cartan–Eilenberg resolutions from exact functorial injective steps

Apply the exact functors in a functorial injective resolution to every term
of an integer cochain complex. The resulting bicomplex resolves both its
horizontal boundaries and homology. The construction below records the
actual opposite bicomplex, its augmentation, and the two native resolution
augmentations on the full integer grid.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe v u

namespace CategoryTheory.FunctorialInjectiveStep

variable {C : Type u} [Category.{v} C] [Abelian C] (M : FunctorialInjectiveStep C)

/-- The exact coefficient functor in opposite resolution degree `n`. -/
def opTermFunctor (n : ℕ) : Cᵒᵖ ⥤ Cᵒᵖ := (M.termFunctor n).op

instance opTermFunctor_additive (n : ℕ) : (M.opTermFunctor n).Additive := by
  dsimp only [opTermFunctor]
  infer_instance

theorem opTermFunctor_map_shortExact (n : ℕ) (S : ShortComplex Cᵒᵖ)
    (hS : S.ShortExact) : (S.map (M.opTermFunctor n)).ShortExact := by
  change ((S.unop.map (M.termFunctor n)).op).ShortExact
  exact (hS.unop.map_of_exact (M.termFunctor n)).op

instance opTermFunctor_preservesHomology (n : ℕ) : (M.opTermFunctor n).PreservesHomology :=
  (Functor.exact_tfae (M.opTermFunctor n)).out 1 3 |>.mp (M.opTermFunctor_map_shortExact n)

/-- The actual opposite natural resolution differential. -/
def opDifferential (n : ℕ) : M.opTermFunctor (n + 1) ⟶ M.opTermFunctor n :=
  NatTrans.op (M.differentialNatTrans n)

/-- The functor of actual opposite resolution complexes. -/
def opResolutionFunctor : Cᵒᵖ ⥤ ChainComplex Cᵒᵖ ℕ :=
  M.resolutionFunctor.op ⋙ HomologicalComplex.opFunctor C (ComplexShape.up ℕ)

instance opResolutionFunctor_additive : M.opResolutionFunctor.Additive where
  map_add {_ _ f g} := by
    apply HomologicalComplex.hom_ext
    intro n
    change (M.opTermFunctor n).map (f + g) =
      (M.opTermFunctor n).map f + (M.opTermFunctor n).map g
    exact (M.opTermFunctor n).map_add

@[simp]
theorem opResolutionFunctor_X (Z : Cᵒᵖ) (n : ℕ) :
    (M.opResolutionFunctor.obj Z).X n = (M.opTermFunctor n).obj Z := rfl

@[simp]
theorem opResolutionFunctor_map_f {Z Z' : Cᵒᵖ} (f : Z ⟶ Z') (n : ℕ) :
    (M.opResolutionFunctor.map f).f n = (M.opTermFunctor n).map f := rfl

@[simp]
theorem opResolutionFunctor_d (Z : Cᵒᵖ) (n : ℕ) :
    (M.opResolutionFunctor.obj Z).d (n + 1) n = (M.opDifferential n).app Z := by
  change ((M.cocomplex Z.unop).d n (n + 1)).op = (M.differential Z.unop n).op
  exact congrArg
    (fun f : (M.cocomplex Z.unop).X n ⟶ (M.cocomplex Z.unop).X (n + 1) => f.op)
    (M.cocomplex_d Z.unop n)

theorem opResolutionFunctor_map_shortExact (S : ShortComplex Cᵒᵖ) (hS : S.ShortExact) :
    (S.map M.opResolutionFunctor).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  change (S.map (M.opTermFunctor n)).ShortExact
  exact M.opTermFunctor_map_shortExact n S hS

instance opResolutionFunctor_preservesHomology : M.opResolutionFunctor.PreservesHomology :=
  (Functor.exact_tfae M.opResolutionFunctor).out 1 3 |>.mp M.opResolutionFunctor_map_shortExact

/-- The supplied opposite resolution, retaining its actual augmentation. -/
def resolutionOp (Z : Cᵒᵖ) : ProjectiveResolution Z :=
  injectiveResolutionOpProj (M.injectiveResolution Z.unop)

@[simp] theorem resolutionOp_complex (Z : Cᵒᵖ) :
    (M.resolutionOp Z).complex = M.opResolutionFunctor.obj Z := rfl

@[simp]
theorem resolutionOp_π_f_zero (Z : Cᵒᵖ) :
    (M.resolutionOp Z).π.f 0 = (M.eta.app Z.unop).op := by
  let f := (HomologicalComplex.opFunctor C (ComplexShape.up ℕ)).map (M.augmentation Z.unop).op
  let g := (single₀OpIso Z.unop).hom
  change f.f 0 ≫ g.f 0 = _
  have hf : f.f 0 = (M.eta.app Z.unop).op :=
    congrArg (fun u : Z.unop ⟶ (M.cocomplex Z.unop).X 0 => u.op)
      (M.augmentation_f_zero Z.unop)
  have hg : g.f 0 = 𝟙 _ := single₀OpIso_hom_f_zero Z.unop
  exact (congrArg (fun u => f.f 0 ≫ u) hg).trans ((Category.comp_id (f.f 0)).trans hf)

/-- The integer-grid bicomplex of the original opposite resolution functor. -/
def ceBicomplex (A : ChainComplex Cᵒᵖ ℤ) :
    HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  (Functor.mapHomologicalComplex
    (M.opResolutionFunctor ⋙ ComplexShape.embeddingDownNatToInt.extendFunctor Cᵒᵖ)
    (ComplexShape.down ℤ)).obj A

/-- The native extension coordinate comparison on the original row. -/
def ceRowIso (A : ChainComplex Cᵒᵖ ℤ) (n : ℕ) :
    (M.ceBicomplex A).flip.X (n : ℤ) ≅
      ((M.opTermFunctor n).mapHomologicalComplex (ComplexShape.down ℤ)).obj A :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => (M.opResolutionFunctor.obj (A.X p)).extendXIso
      ComplexShape.embeddingDownNatToInt rfl)
    (fun p q _ => by
      symm
      let e := ComplexShape.embeddingDownNatToInt
      let K := M.opResolutionFunctor.obj (A.X p)
      let L := M.opResolutionFunctor.obj (A.X q)
      let f : K ⟶ L := M.opResolutionFunctor.map (A.d p q)
      let a := K.extendXIso e (i := n) rfl
      let b := L.extendXIso e (i := n) rfl
      let g := (HomologicalComplex.extendMap f e).f (e.f n)
      have hg : g = a.hom ≫ f.f n ≫ b.inv :=
        HomologicalComplex.extendMap_f f e (i := n) rfl
      have hf : f.f n = (M.opTermFunctor n).map (A.d p q) :=
        M.opResolutionFunctor_map_f (A.d p q) n
      change g ≫ b.hom = a.hom ≫ (M.opTermFunctor n).map (A.d p q)
      exact (b.eq_comp_inv.1 (hg.trans (Category.assoc a.hom (f.f n) b.inv).symm)).trans
        (congrArg (fun u => a.hom ≫ u) hf))

@[simp]
theorem ceRowIso_hom_f (A : ChainComplex Cᵒᵖ ℤ) (n : ℕ) (p : ℤ) :
    (M.ceRowIso A n).hom.f p =
      ((M.opResolutionFunctor.obj (A.X p)).extendXIso
        ComplexShape.embeddingDownNatToInt rfl).hom := rfl

/-- The row comparison preserves the actual opposite resolution differential. -/
@[reassoc]
theorem ceRowIso_transition (A : ChainComplex Cᵒᵖ ℤ) (n : ℕ) :
    (M.ceBicomplex A).flip.d ((n + 1 : ℕ) : ℤ) (n : ℤ) ≫ (M.ceRowIso A n).hom =
      (M.ceRowIso A (n + 1)).hom ≫
        (((M.opDifferential n).mapHomologicalComplex (ComplexShape.down ℤ)).app A) := by
  apply HomologicalComplex.hom_ext
  intro p
  let e := ComplexShape.embeddingDownNatToInt
  let K := M.opResolutionFunctor.obj (A.X p)
  let a := K.extendXIso e (i := n + 1) rfl
  let b := K.extendXIso e (i := n) rfl
  let d := (K.extend e).d (e.f (n + 1)) (e.f n)
  have hd : d = a.hom ≫ K.d (n + 1) n ≫ b.inv :=
    HomologicalComplex.extend_d_eq K e (i := n + 1) (j := n) rfl rfl
  have hδ : K.d (n + 1) n = (M.opDifferential n).app (A.X p) :=
    M.opResolutionFunctor_d (A.X p) n
  change d ≫ b.hom = a.hom ≫ (M.opDifferential n).app (A.X p)
  exact (b.eq_comp_inv.1 (hd.trans (Category.assoc a.hom (K.d (n + 1) n) b.inv).symm)).trans
    (congrArg (fun u => a.hom ≫ u) hδ)

/-- The augmentation is the original row comparison followed by the actual natural eta. -/
def ceAug (A : ChainComplex Cᵒᵖ ℤ) : (M.ceBicomplex A).flip.X 0 ⟶ A :=
  let η : M.opTermFunctor 0 ⟶ 𝟭 Cᵒᵖ := NatTrans.op M.eta
  (M.ceRowIso A 0).hom ≫ (η.mapHomologicalComplex (ComplexShape.down ℤ)).app A

@[simp]
theorem ceAug_f (A : ChainComplex Cᵒᵖ ℤ) (p : ℤ) :
    (M.ceAug A).f p =
      ((M.opResolutionFunctor.obj (A.X p)).extendXIso
        ComplexShape.embeddingDownNatToInt rfl).hom ≫ (M.eta.app (A.X p).unop).op := rfl

@[reassoc]
theorem ceVerticalMap_aug (A : ChainComplex Cᵒᵖ ℤ) :
    (M.ceBicomplex A).flip.d 1 0 ≫ M.ceAug A = 0 := by
  let η : M.opTermFunctor 0 ⟶ 𝟭 Cᵒᵖ := NatTrans.op M.eta
  let a := (η.mapHomologicalComplex (ComplexShape.down ℤ)).app A
  let d := (M.ceBicomplex A).flip.d 1 0
  let r := (M.ceRowIso A 0).hom
  let s := (M.ceRowIso A 1).hom
  let δ := ((M.opDifferential 0).mapHomologicalComplex (ComplexShape.down ℤ)).app A
  have hrow : d ≫ r = s ≫ δ := M.ceRowIso_transition A 0
  have h : δ ≫ a = 0 := by
    apply HomologicalComplex.hom_ext
    intro p
    change (M.differential (A.X p).unop 0).op ≫ (M.eta.app (A.X p).unop).op = 0
    exact congrArg (fun f : (A.X p).unop ⟶ (M.termFunctor 1).obj (A.X p).unop => f.op)
      (M.eta_differential (A.X p).unop)
  change d ≫ (r ≫ a) = 0
  have hcomp : (d ≫ r) ≫ a = s ≫ (δ ≫ a) :=
    (congrArg (fun f => f ≫ a) hrow).trans (Category.assoc s δ a)
  exact (Category.assoc d r a).symm.trans
    (hcomp.trans ((congrArg (fun f => s ≫ f) h).trans comp_zero))

/-- The native boundary complex is identified with the supplied boundary-object resolution. -/
def ceBoundaryComplexIso (A : ChainComplex Cᵒᵖ ℤ) (p : ℤ) :
    hBoundaries (M.ceBicomplex A) p ≅ M.opResolutionFunctor.obj (A.boundaries p) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (HomologicalComplex.boundariesFunctor Cᵒᵖ (ComplexShape.down ℤ) p).mapIso
        (M.ceRowIso A n) ≪≫
      HomologicalComplex.ExactCoefficient.boundariesIso A (M.opTermFunctor n) p)
    (fun n m hnm => by
      obtain rfl : n = m + 1 := (show m + 1 = n from hnm).symm
      symm
      have hd : (hBoundaries (M.ceBicomplex A) p).d (m + 1) m =
          boundariesMap ((M.ceBicomplex A).flip.d ((m + 1 : ℕ) : ℤ) (m : ℤ)) p := by
        unfold hBoundaries
        exact ChainComplex.of_d
          (fun q : ℕ => ((M.ceBicomplex A).flip.X (q : ℤ)).boundaries p)
          (fun q : ℕ => boundariesMap
            ((M.ceBicomplex A).flip.d ((q + 1 : ℕ) : ℤ) (q : ℤ)) p) m
      rw [hd]
      let d := (M.ceBicomplex A).flip.d ((m + 1 : ℕ) : ℤ) (m : ℤ)
      let r := (M.ceRowIso A m).hom
      let s := (M.ceRowIso A (m + 1)).hom
      let τ := M.opDifferential m
      let a := (τ.mapHomologicalComplex (ComplexShape.down ℤ)).app A
      let b := (HomologicalComplex.ExactCoefficient.boundariesIso A (M.opTermFunctor m) p).hom
      let b' :=
        (HomologicalComplex.ExactCoefficient.boundariesIso A (M.opTermFunctor (m + 1)) p).hom
      let d' := (M.opResolutionFunctor.obj (A.boundaries p)).d (m + 1) m
      have hrow : d ≫ r = s ≫ a := M.ceRowIso_transition A m
      have hmap : boundariesMap d p ≫ boundariesMap r p =
          boundariesMap s p ≫ boundariesMap a p :=
        (boundariesMap_comp d r p).symm.trans
          ((congrArg (fun f => boundariesMap f p) hrow).trans (boundariesMap_comp s a p))
      have hnat : boundariesMap a p ≫ b = b' ≫ τ.app (A.boundaries p) :=
        HomologicalComplex.ExactCoefficient.boundariesIso_natTrans A τ p
      have hδ : d' = τ.app (A.boundaries p) := M.opResolutionFunctor_d (A.boundaries p) m
      change boundariesMap d p ≫ (boundariesMap r p ≫ b) = (boundariesMap s p ≫ b') ≫ d'
      have hsource : boundariesMap d p ≫ (boundariesMap r p ≫ b) =
          boundariesMap s p ≫ (boundariesMap a p ≫ b) :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (fun f => f ≫ b) hmap).trans (Category.assoc _ _ _))
      have htarget : boundariesMap s p ≫ (b' ≫ τ.app (A.boundaries p)) =
          (boundariesMap s p ≫ b') ≫ d' :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (fun f => (boundariesMap s p ≫ b') ≫ f) hδ.symm)
      exact hsource.trans ((congrArg (fun f => boundariesMap s p ≫ f) hnat).trans htarget))

@[simp]
theorem ceBoundaryComplexIso_hom_f (A : ChainComplex Cᵒᵖ ℤ) (p : ℤ) (n : ℕ) :
    (M.ceBoundaryComplexIso A p).hom.f n =
      boundariesMap (M.ceRowIso A n).hom p ≫
        (HomologicalComplex.ExactCoefficient.boundariesIso A (M.opTermFunctor n) p).hom := rfl

/-- The native homology complex is identified with the supplied homology-object resolution. -/
def ceHomologyComplexIso (A : ChainComplex Cᵒᵖ ℤ) (p : ℤ) :
    hHomologyCx (M.ceBicomplex A) p ≅ M.opResolutionFunctor.obj (A.homology p) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (HomologicalComplex.homologyFunctor Cᵒᵖ (ComplexShape.down ℤ) p).mapIso
        (M.ceRowIso A n) ≪≫
      HomologicalComplex.ExactCoefficient.homologyIso A (M.opTermFunctor n) p)
    (fun n m hnm => by
      obtain rfl : n = m + 1 := (show m + 1 = n from hnm).symm
      symm
      let d := (M.ceBicomplex A).flip.d ((m + 1 : ℕ) : ℤ) (m : ℤ)
      let r := (M.ceRowIso A m).hom
      let s := (M.ceRowIso A (m + 1)).hom
      let τ := M.opDifferential m
      let a := (τ.mapHomologicalComplex (ComplexShape.down ℤ)).app A
      let b := (HomologicalComplex.ExactCoefficient.homologyIso A (M.opTermFunctor m) p).hom
      let b' :=
        (HomologicalComplex.ExactCoefficient.homologyIso A (M.opTermFunctor (m + 1)) p).hom
      let d' := (M.opResolutionFunctor.obj (A.homology p)).d (m + 1) m
      have hrow : d ≫ r = s ≫ a := M.ceRowIso_transition A m
      have hmap : homologyMap d p ≫ homologyMap r p = homologyMap s p ≫ homologyMap a p :=
        (HomologicalComplex.homologyMap_comp d r p).symm.trans
          ((congrArg (fun f => homologyMap f p) hrow).trans
            (HomologicalComplex.homologyMap_comp s a p))
      have hnat : homologyMap a p ≫ b = b' ≫ τ.app (A.homology p) :=
        HomologicalComplex.ExactCoefficient.homologyIso_natTrans A τ p
      have hδ : d' = τ.app (A.homology p) := M.opResolutionFunctor_d (A.homology p) m
      change homologyMap d p ≫ (homologyMap r p ≫ b) = (homologyMap s p ≫ b') ≫ d'
      have hsource : homologyMap d p ≫ (homologyMap r p ≫ b) =
          homologyMap s p ≫ (homologyMap a p ≫ b) :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (fun f => f ≫ b) hmap).trans (Category.assoc _ _ _))
      have htarget : homologyMap s p ≫ (b' ≫ τ.app (A.homology p)) =
          (homologyMap s p ≫ b') ≫ d' :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (fun f => (homologyMap s p ≫ b') ≫ f) hδ.symm)
      exact hsource.trans ((congrArg (fun f => homologyMap s p ≫ f) hnat).trans htarget))

@[simp]
theorem ceHomologyComplexIso_hom_f (A : ChainComplex Cᵒᵖ ℤ) (p : ℤ) (n : ℕ) :
    (M.ceHomologyComplexIso A p).hom.f n =
      homologyMap (M.ceRowIso A n).hom p ≫
        (HomologicalComplex.ExactCoefficient.homologyIso A (M.opTermFunctor n) p).hom := rfl

/-- Transport a supplied projective resolution through an actual complex isomorphism. -/
def resolutionOnComplex {Z : Cᵒᵖ} (P : ProjectiveResolution Z) (K : ChainComplex Cᵒᵖ ℕ)
    (e : K ≅ P.complex) : ProjectiveResolution Z where
  complex := K
  projective n := Projective.of_iso
    ((HomologicalComplex.eval Cᵒᵖ (ComplexShape.down ℕ) n).mapIso e).symm (P.projective n)
  π := e.hom ≫ P.π
  quasiIso := by
    letI : QuasiIso e.hom := quasiIso_of_isIso _
    exact quasiIso_comp _ _ (hφ := inferInstance) (hφ' := P.quasiIso)

def ceBoundaryResolution (A : ChainComplex Cᵒᵖ ℤ) (p : ℤ) :
    ProjectiveResolution (A.boundaries p) :=
  resolutionOnComplex (M.resolutionOp (A.boundaries p))
    (hBoundaries (M.ceBicomplex A) p) (M.ceBoundaryComplexIso A p)

def ceHomologyResolution (A : ChainComplex Cᵒᵖ ℤ) (p : ℤ) :
    ProjectiveResolution (A.homology p) :=
  resolutionOnComplex (M.resolutionOp (A.homology p))
    (hHomologyCx (M.ceBicomplex A) p) (M.ceHomologyComplexIso A p)

/-- The boundary augmentation in degree zero is the actual map induced by the CE augmentation. -/
theorem ceBoundaryResolution_π_f_zero (A : ChainComplex Cᵒᵖ ℤ) (p : ℤ) :
    (M.ceBoundaryResolution A p).π.f 0 = boundariesMap (M.ceAug A) p := by
  change (M.ceBoundaryComplexIso A p).hom.f 0 ≫
      (M.resolutionOp (A.boundaries p)).π.f 0 = _
  rw [M.ceBoundaryComplexIso_hom_f, M.resolutionOp_π_f_zero]
  let η : M.opTermFunctor 0 ⟶ 𝟭 Cᵒᵖ := NatTrans.op M.eta
  let r := (M.ceRowIso A 0).hom
  let a := (η.mapHomologicalComplex (ComplexShape.down ℤ)).app A
  let b := (HomologicalComplex.ExactCoefficient.boundariesIso A (M.opTermFunctor 0) p).hom
  let b₁ : A.boundaries p ⟶ A.boundaries p :=
    (HomologicalComplex.ExactCoefficient.boundariesIso A (𝟭 Cᵒᵖ) p).hom
  let g := η.app (A.boundaries p)
  have hnat : boundariesMap a p ≫ b₁ = b ≫ g :=
    HomologicalComplex.ExactCoefficient.boundariesIso_natTrans A η p
  have hid : b₁ = 𝟙 (A.boundaries p) :=
    HomologicalComplex.ExactCoefficient.boundariesIso_id_hom A p
  have h : b ≫ g = boundariesMap a p :=
    hnat.symm.trans
      ((congrArg (fun f => boundariesMap a p ≫ f) hid).trans
        (Category.comp_id (boundariesMap a p)))
  change (boundariesMap r p ≫ b) ≫ g = boundariesMap (r ≫ a) p
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f => boundariesMap r p ≫ f) h).trans (boundariesMap_comp r a p).symm)

/-- The homology augmentation in degree zero is the actual induced homology map. -/
theorem ceHomologyResolution_π_f_zero (A : ChainComplex Cᵒᵖ ℤ) (p : ℤ) :
    (M.ceHomologyResolution A p).π.f 0 = homologyMap (M.ceAug A) p := by
  change (M.ceHomologyComplexIso A p).hom.f 0 ≫
      (M.resolutionOp (A.homology p)).π.f 0 = _
  rw [M.ceHomologyComplexIso_hom_f, M.resolutionOp_π_f_zero]
  let η : M.opTermFunctor 0 ⟶ 𝟭 Cᵒᵖ := NatTrans.op M.eta
  let r := (M.ceRowIso A 0).hom
  let a := (η.mapHomologicalComplex (ComplexShape.down ℤ)).app A
  let b := (HomologicalComplex.ExactCoefficient.homologyIso A (M.opTermFunctor 0) p).hom
  let b₁ : A.homology p ⟶ A.homology p :=
    (HomologicalComplex.ExactCoefficient.homologyIso A (𝟭 Cᵒᵖ) p).hom
  let g := η.app (A.homology p)
  have hnat : homologyMap a p ≫ b₁ = b ≫ g :=
    HomologicalComplex.ExactCoefficient.homologyIso_natTrans A η p
  have hid : b₁ = 𝟙 (A.homology p) :=
    HomologicalComplex.ExactCoefficient.homologyIso_id_hom A p
  have h : b ≫ g = homologyMap a p :=
    hnat.symm.trans
      ((congrArg (fun f => homologyMap a p ≫ f) hid).trans (Category.comp_id (homologyMap a p)))
  change (homologyMap r p ≫ b) ≫ g = homologyMap (r ≫ a) p
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f => homologyMap r p ≫ f) h).trans
      (HomologicalComplex.homologyMap_comp r a p).symm)

theorem ceBicomplex_vanishes (A : ChainComplex Cᵒᵖ ℤ) (p q : ℤ) (hq : q < 0) :
    IsZero (((M.ceBicomplex A).X p).X q) := by
  apply HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingDownNatToInt q
  intro n hn
  change (n : ℤ) = q at hn
  have := Int.natCast_nonneg n
  omega

theorem ceBicomplex_col_zero (A : ChainComplex Cᵒᵖ ℤ) (p : ℤ) (hp : IsZero (A.X p)) (q : ℤ) :
    IsZero (((M.ceBicomplex A).X p).X q) := by
  have hz : IsZero ((M.ceBicomplex A).X p) := by
    rw [IsZero.iff_id_eq_zero]
    let F := M.opResolutionFunctor ⋙ ComplexShape.embeddingDownNatToInt.extendFunctor Cᵒᵖ
    change 𝟙 (F.obj (A.X p)) = 0
    have h : 𝟙 (A.X p) = 0 := hp.eq_of_src _ _
    exact (F.map_id (A.X p)).symm.trans ((F.congr_map h).trans (F.map_zero _ _))
  rw [IsZero.iff_id_eq_zero]
  simpa only [HomologicalComplex.id_f, HomologicalComplex.zero_f] using
    congrArg (fun f => f.f q) (hz.eq_of_src (𝟙 _) 0)

theorem ceBicomplex_projective (A : ChainComplex Cᵒᵖ ℤ) (p q : ℤ) :
    Projective (((M.ceBicomplex A).X p).X q) := by
  letI : ∀ n, Projective ((M.opResolutionFunctor.obj (A.X p)).X n) :=
    fun n => (M.resolutionOp (A.X p)).projective n
  change Projective (((M.opResolutionFunctor.obj (A.X p)).extend
    ComplexShape.embeddingDownNatToInt).X q)
  infer_instance

/-- All twelve integer-grid CE fields are supplied by the actual functorial resolution. -/
def ceResolutionIntOfChain (A : ChainComplex Cᵒᵖ ℤ) : CartanEilenbergResolutionInt A where
  bicomplex := M.ceBicomplex A
  vanishes := M.ceBicomplex_vanishes A
  col_zero := M.ceBicomplex_col_zero A
  projective := M.ceBicomplex_projective A
  aug := M.ceAug A
  aug_vertical_zero p := by
    exact congrArg (fun f => f.f p) (M.ceVerticalMap_aug A)
  boundariesAug p := (M.ceBoundaryResolution A p).π
  homologyAug p := (M.ceHomologyResolution A p).π
  boundaries_aug_zero := M.ceBoundaryResolution_π_f_zero A
  homology_aug_zero := M.ceHomologyResolution_π_f_zero A
  boundaries_resolution p := ⟨M.ceBoundaryResolution A p, rfl, rfl⟩
  homology_resolution p := ⟨M.ceHomologyResolution A p, rfl, rfl⟩

/-- The injective CE construction for an outer integer cochain complex, in the original opposite model. -/
def ceResolutionInt (A : CochainComplex C ℤ) : CartanEilenbergResolutionInt A.op :=
  M.ceResolutionIntOfChain A.op

@[simp]
theorem ceResolutionInt_bicomplex (A : CochainComplex C ℤ) :
    (M.ceResolutionInt A).bicomplex = M.ceBicomplex A.op := rfl

@[simp]
theorem ceResolutionInt_aug (A : CochainComplex C ℤ) :
    (M.ceResolutionInt A).aug = M.ceAug A.op := rfl

@[simp]
theorem ceResolutionInt_boundaryResolution_complex (A : CochainComplex C ℤ) (p : ℤ) :
    (M.ceBoundaryResolution A.op p).complex = hBoundaries (M.ceBicomplex A.op) p := rfl

@[simp]
theorem ceResolutionInt_homologyResolution_complex (A : CochainComplex C ℤ) (p : ℤ) :
    (M.ceHomologyResolution A.op p).complex = hHomologyCx (M.ceBicomplex A.op) p := rfl

end CategoryTheory.FunctorialInjectiveStep
