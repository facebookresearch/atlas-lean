/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.CycleCoefficientComposition
public import MathlibExt.Algebra.Homology.ChainComplex.CycleCoefficientObservable

/-!
# Composite coefficient observables on cycles

When the relevant outgoing kernels are preserved, an observable on the original cycles
extends to the coefficient cycles through the inverse of the native cycle comparison.
Applying two coefficient functors and then a natural isomorphism gives the same observable
as applying their composite. The proof uses the existing native composition comparison.

\(\operatorname{Cy}(c_e)\,O_H(a)
  =O_G(O_F(a))\,e_X\).

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe u₁ u₂ u₃ v₁ v₂ v₃

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable {E : Type u₃} [Category.{v₃} E] [Abelian E]
variable {ι : Type*} {c : ComplexShape ι}
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
variable (H : C ⥤ E) [H.Additive] (K : HomologicalComplex C c) (i : ι)
variable [PreservesLimit (parallelPair (K.d i (c.next i)) 0) F]
variable [PreservesLimit
  (parallelPair (((F.mapHomologicalComplex c).obj K).d i (c.next i)) 0) G]
variable [PreservesLimit (parallelPair (K.d i (c.next i)) 0) H]

/-- Inverse cycle comparisons transport an observable coherently through a composite
coefficient functor and a natural isomorphism.

\(\operatorname{Cy}(c_e)\,O_H(a)=O_G(O_F(a))\,e_X\).

Source: derived here. -/
theorem cycleCoefficientIso_observable_comp (e : F ⋙ G ≅ H) {X : C}
    (a : K.cycles i ⟶ X) :
    cyclesMap ((Functor.mapHomologicalComplexCompIso e c).app K).hom i ≫
      (cycleCoefficientIso H K i).inv ≫ H.map a =
    (cycleCoefficientIso G ((F.mapHomologicalComplex c).obj K) i).inv ≫
      G.map ((cycleCoefficientIso F K i).inv ≫ F.map a) ≫ e.hom.app X := by
  let χF := cycleCoefficientComparison F K i
  let χG := cycleCoefficientComparison G ((F.mapHomologicalComplex c).obj K) i
  let χH := cycleCoefficientComparison H K i
  let b := G.map χF ≫ χG
  let m := cyclesMap ((Functor.mapHomologicalComplexCompIso e c).app K).hom i
  have hF : χF ≫ (cycleCoefficientIso F K i).inv = 𝟙 _ := by
    change cycleCoefficientComparison F K i ≫ (cycleCoefficientIso F K i).inv = 𝟙 _
    rw [← cycleCoefficientIso_hom F K i]
    exact (cycleCoefficientIso F K i).hom_inv_id
  have hG : χG ≫
      (cycleCoefficientIso G ((F.mapHomologicalComplex c).obj K) i).inv = 𝟙 _ := by
    change cycleCoefficientComparison G ((F.mapHomologicalComplex c).obj K) i ≫
      (cycleCoefficientIso G ((F.mapHomologicalComplex c).obj K) i).inv = 𝟙 _
    rw [← cycleCoefficientIso_hom G ((F.mapHomologicalComplex c).obj K) i]
    exact (cycleCoefficientIso G ((F.mapHomologicalComplex c).obj K) i).hom_inv_id
  have hH : χH ≫ (cycleCoefficientIso H K i).inv = 𝟙 _ := by
    change cycleCoefficientComparison H K i ≫ (cycleCoefficientIso H K i).inv = 𝟙 _
    rw [← cycleCoefficientIso_hom H K i]
    exact (cycleCoefficientIso H K i).hom_inv_id
  have hcomp : b ≫ m = e.hom.app (K.cycles i) ≫ χH := by
    simpa only [b, m, χF, χG, χH, Category.assoc] using
      (cycleCoefficientComparison_comp_iso
        (F := F) (G := G) (H := H) (K := K) (i := i) e).symm
  letI : Epi b := by
    dsimp only [b, χF, χG]
    infer_instance
  have hleft : b ≫ (m ≫ (cycleCoefficientIso H K i).inv ≫ H.map a) =
      e.hom.app (K.cycles i) ≫ H.map a := by
    calc
      b ≫ (m ≫ (cycleCoefficientIso H K i).inv ≫ H.map a) =
          (b ≫ m) ≫ (cycleCoefficientIso H K i).inv ≫ H.map a := by
        simp only [Category.assoc]
      _ = (e.hom.app (K.cycles i) ≫ χH) ≫
          (cycleCoefficientIso H K i).inv ≫ H.map a :=
        congrArg (fun f => f ≫ (cycleCoefficientIso H K i).inv ≫ H.map a) hcomp
      _ = e.hom.app (K.cycles i) ≫
          (χH ≫ (cycleCoefficientIso H K i).inv) ≫ H.map a := by
        simp only [Category.assoc]
      _ = e.hom.app (K.cycles i) ≫ H.map a := by
        rw [hH]
        simp only [Category.id_comp]
  have hright : b ≫
      ((cycleCoefficientIso G ((F.mapHomologicalComplex c).obj K) i).inv ≫
        G.map ((cycleCoefficientIso F K i).inv ≫ F.map a) ≫ e.hom.app X) =
      G.map (F.map a) ≫ e.hom.app X := by
    calc
      b ≫ ((cycleCoefficientIso G ((F.mapHomologicalComplex c).obj K) i).inv ≫
          G.map ((cycleCoefficientIso F K i).inv ≫ F.map a) ≫ e.hom.app X) =
          G.map χF ≫
            (χG ≫ (cycleCoefficientIso G ((F.mapHomologicalComplex c).obj K) i).inv) ≫
              G.map ((cycleCoefficientIso F K i).inv ≫ F.map a) ≫ e.hom.app X := by
        dsimp only [b]
        simp only [Category.assoc]
      _ = G.map χF ≫ G.map ((cycleCoefficientIso F K i).inv ≫ F.map a) ≫
          e.hom.app X := by
        rw [hG]
        simp only [Category.id_comp]
      _ = G.map (χF ≫ (cycleCoefficientIso F K i).inv ≫ F.map a) ≫ e.hom.app X := by
        simpa only [Category.assoc] using
          (congrArg (fun f => f ≫ e.hom.app X)
            (G.map_comp χF ((cycleCoefficientIso F K i).inv ≫ F.map a)).symm)
      _ = G.map (F.map a) ≫ e.hom.app X := by
        rw [← Category.assoc χF (cycleCoefficientIso F K i).inv (F.map a), hF,
          Category.id_comp]
  have hn : G.map (F.map a) ≫ e.hom.app X =
      e.hom.app (K.cycles i) ≫ H.map a := by
    simpa only [Functor.comp_map] using e.hom.naturality a
  change m ≫ (cycleCoefficientIso H K i).inv ≫ H.map a = _
  apply (cancel_epi b).mp
  exact hleft.trans (hn.symm.trans hright.symm)

/-- The coefficient observable itself obeys the native composite-functor comparison law.

\(\operatorname{Cy}(c_e)O_H(a)=O_G(O_F(a))e_X\).

Source: derived here. -/
theorem cycleCoefficientObservable_comp_iso (e : F ⋙ G ≅ H) {X : C}
    (a : K.cycles i ⟶ X) :
    cyclesMap ((Functor.mapHomologicalComplexCompIso e c).app K).hom i ≫
      cycleCoefficientObservable H K i a =
    cycleCoefficientObservable G ((F.mapHomologicalComplex c).obj K) i
      (cycleCoefficientObservable F K i a) ≫ e.hom.app X := by
  simpa only [cycleCoefficientObservable, Category.assoc] using
    cycleCoefficientIso_observable_comp F G H K i e a

end HomologicalComplex
