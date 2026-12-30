/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import MathlibExt.CategoryTheory.Abelian.PairedLevelConstantProjectiveResolution

/-!
# Evaluation of the paired-level projective Hom complex

For the diagram of a cochain complex, maps from each term of the constant
diagram's projective resolution are determined by the value on the main
representable. The resolution differential acts by the actual main-to-main
restriction, since the other branch of the coefficient diagram is zero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Preadditive Topology.PairedLevel

namespace CategoryTheory.PairedLevelProjectiveComplex

/-- Main-generator evaluation for the paired-level diagram of a cochain complex. -/
def mainEvaluation (K : CochainComplex AddCommGrpCat ℕ) (n : ℕ) :
    (obj n ⟶ PairedLevelComplexDiagram.diagram K) ≃+ K.X n := by
  let D : PL ⥤ AddCommGrpCat := PairedLevelComplexDiagram.diagram K
  change (obj n ⟶ D) ≃+ D.obj (main n)
  let e := FreeAbelianRepresentable.homAddEquiv (main n) D
  exact
    { toFun := fun f => e (inl n ≫ f)
      invFun := fun a => desc n (e.symm a) 0
      left_inv := fun f => by
        apply hom_ext
        · rw [inl_desc, e.symm_apply_apply]
        · rw [inr_desc]
          apply FreeAbelianRepresentable.hom_ext
          have h :
              (0 : FreeAbelianRepresentable.obj (other n) ⟶ D).app (other n) =
                (inr n ≫ f).app (other n) :=
            (isZero_zero AddCommGrpCat).eq_of_tgt _ _
          exact ConcreteCategory.congr_hom h (FreeAbelianGroup.of (𝟙 (other n)))
      right_inv := fun a => by
        change e (inl n ≫ desc n (e.symm a) 0) = a
        have h : inl n ≫ desc n (e.symm a) 0 = e.symm a :=
          inl_desc n (e.symm a) 0
        exact Eq.trans
          (congrArg (fun t : FreeAbelianRepresentable.obj (main n) ⟶ D => e t) h)
          (e.apply_symm_apply a)
      map_add' := fun f g => by
        change e (inl n ≫ (f + g)) = e (inl n ≫ f) + e (inl n ≫ g)
        rw [comp_add, map_add] }

theorem mainEvaluation_d (K : CochainComplex AddCommGrpCat ℕ) (n : ℕ)
    (f : obj n ⟶ PairedLevelComplexDiagram.diagram K) :
    mainEvaluation K (n + 1) (d n ≫ f) = K.d n (n + 1) (mainEvaluation K n f) := by
  let D : PL ⥤ AddCommGrpCat := PairedLevelComplexDiagram.diagram K
  let a : main n ⟶ main (n + 1) := mainArrow n false
  let b : other n ⟶ main (n + 1) := otherArrow n false
  let δ : D.obj (main n) ⟶ D.obj (main (n + 1)) := K.d n (n + 1)
  let e := FreeAbelianRepresentable.homAddEquiv (main (n + 1)) D
  let e₀ := FreeAbelianRepresentable.homAddEquiv (main n) D
  let left := FreeAbelianRepresentable.map a ≫ (inl n ≫ f)
  let right := FreeAbelianRepresentable.map b ≫ (inr n ≫ f)
  have h₀ : inl (n + 1) ≫ d n =
      FreeAbelianRepresentable.map a ≫ inl n - FreeAbelianRepresentable.map b ≫ inr n :=
    inl_desc (n + 1) (branchDifferential n false) (branchDifferential n true)
  have hd : inl (n + 1) ≫ (d n ≫ f) = left - right := by
    refine Eq.trans (Category.assoc (inl (n + 1)) (d n) f).symm ?_
    refine Eq.trans
      (congrArg (fun t : FreeAbelianRepresentable.obj (main (n + 1)) ⟶ obj n => t ≫ f) h₀) ?_
    refine Eq.trans (Preadditive.sub_comp _ _ _) ?_
    exact congrArg₂ (· - ·)
      (Category.assoc (FreeAbelianRepresentable.map a) (inl n) f)
      (Category.assoc (FreeAbelianRepresentable.map b) (inr n) f)
  have ha : D.map a = δ := by
    change PairedLevelComplexDiagram.mainMap K n (n + 1) = K.d n (n + 1)
    unfold PairedLevelComplexDiagram.mainMap
    exact dite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self n))
  have hb : e right = 0 :=
    (FreeAbelianRepresentable.homEquiv_precomp b (inr n ≫ f)).trans (by rfl)
  have he : e left = D.map a (e₀ (inl n ≫ f)) :=
    FreeAbelianRepresentable.homEquiv_precomp a (inl n ≫ f)
  change e (inl (n + 1) ≫ (d n ≫ f)) = δ (e₀ (inl n ≫ f))
  refine Eq.trans
    (congrArg (fun t : FreeAbelianRepresentable.obj (main (n + 1)) ⟶ D => e t) hd) ?_
  refine Eq.trans (map_sub e left right) ?_
  rw [hb, sub_zero]
  exact he.trans (congrArg (fun u : D.obj (main n) ⟶ D.obj (main (n + 1)) =>
    u (e₀ (inl n ≫ f))) ha)

theorem mainEvaluation_naturality {K L : CochainComplex AddCommGrpCat ℕ} (u : K ⟶ L)
    (n : ℕ) (f : obj n ⟶ PairedLevelComplexDiagram.diagram K) :
    mainEvaluation L n (f ≫ PairedLevelComplexDiagram.mapMorphism u) =
      u.f n (mainEvaluation K n f) := by
  let D : PL ⥤ AddCommGrpCat := PairedLevelComplexDiagram.diagram K
  let E : PL ⥤ AddCommGrpCat := PairedLevelComplexDiagram.diagram L
  let v : D ⟶ E := PairedLevelComplexDiagram.mapMorphism u
  let component : D.obj (main n) ⟶ E.obj (main n) := u.f n
  let eD := FreeAbelianRepresentable.homAddEquiv (main n) D
  let eE := FreeAbelianRepresentable.homAddEquiv (main n) E
  have hv : v.app (main n) = component := rfl
  have he : eE ((inl n ≫ f) ≫ v) = v.app (main n) (eD (inl n ≫ f)) :=
    FreeAbelianRepresentable.homEquiv_comp (inl n ≫ f) v
  change eE (inl n ≫ (f ≫ v)) = component (eD (inl n ≫ f))
  refine Eq.trans
    (congrArg (fun t : FreeAbelianRepresentable.obj (main n) ⟶ E => eE t)
      (Category.assoc (inl n) f v).symm) ?_
  exact he.trans (congrArg (fun w : D.obj (main n) ⟶ E.obj (main n) =>
    w (eD (inl n ≫ f))) hv)

/-- The actual cochain Hom complex of the constant diagram resolution. -/
def diagramHomCochain (D : PL ⥤ AddCommGrpCat) : CochainComplex AddCommGrpCat ℕ :=
  ((((preadditiveYoneda.obj D).rightOp).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    resolution.complex).unop

theorem homCochain_d_succ_apply (D : PL ⥤ AddCommGrpCat) (n : ℕ) (f : obj n ⟶ D) :
    (diagramHomCochain D).d n (n + 1) f = d n ≫ f := by
  change resolution.complex.d (n + 1) n ≫ f = d n ≫ f
  exact congrArg (fun t : obj (n + 1) ⟶ obj n => t ≫ f) (ChainComplex.of_d obj d n)

/-- A coefficient morphism acts on Hom complexes by postcomposition. -/
def diagramHomCochainMap {D E : PL ⥤ AddCommGrpCat} (u : D ⟶ E) :
    diagramHomCochain D ⟶ diagramHomCochain E where
  f n := (preadditiveYoneda.map u).app (op (obj n))
  comm' i j _ := by
    apply AddCommGrpCat.ext
    intro f
    change resolution.complex.d j i ≫ (f ≫ u) = (resolution.complex.d j i ≫ f) ≫ u
    exact (Category.assoc _ _ _).symm

/-- Projective Hom from the paired-level resolution, as a functor in the coefficients. -/
def diagramHomCochainFunctor : (PL ⥤ AddCommGrpCat) ⥤ CochainComplex AddCommGrpCat ℕ where
  obj := diagramHomCochain
  map := diagramHomCochainMap
  map_id D := by
    apply HomologicalComplex.hom_ext
    intro n
    apply AddCommGrpCat.ext
    intro f
    change f ≫ 𝟙 D = f
    exact Category.comp_id _
  map_comp u v := by
    apply HomologicalComplex.hom_ext
    intro n
    apply AddCommGrpCat.ext
    intro f
    change f ≫ (u ≫ v) = (f ≫ u) ≫ v
    exact (Category.assoc _ _ _).symm

/-- For a nonnegative cochain complex `K` of abelian groups, the Hom cochain
complex from the fixed constant-diagram resolution to the paired-level
diagram of `K` is isomorphic to `K`. -/
def homCochainDiagramIso (K : CochainComplex AddCommGrpCat ℕ) :
    diagramHomCochain (PairedLevelComplexDiagram.diagram K) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (mainEvaluation K n).toAddCommGrpIso)
    (fun i j hij => by
      have h : i + 1 = j := hij
      subst j
      apply AddCommGrpCat.ext
      intro f
      change K.d i (i + 1) (mainEvaluation K i f) =
        mainEvaluation K (i + 1)
          ((diagramHomCochain (PairedLevelComplexDiagram.diagram K)).d i (i + 1) f)
      exact (mainEvaluation_d K i f).symm.trans
        (congrArg (mainEvaluation K (i + 1))
          (homCochain_d_succ_apply (PairedLevelComplexDiagram.diagram K) i f).symm))

/-- The composite of the paired-level diagram functor with projective Hom from the
fixed resolution is naturally isomorphic to the identity on nonnegative
cochain complexes of abelian groups. -/
def homCochainDiagramNatIso :
    PairedLevelComplexDiagram.functor AddCommGrpCat ⋙ diagramHomCochainFunctor ≅
      𝟭 (CochainComplex AddCommGrpCat ℕ) :=
  NatIso.ofComponents homCochainDiagramIso (fun u => by
    apply HomologicalComplex.hom_ext
    intro n
    apply AddCommGrpCat.ext
    intro f
    exact mainEvaluation_naturality u n f)

end CategoryTheory.PairedLevelProjectiveComplex
