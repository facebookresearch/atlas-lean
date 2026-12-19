/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientMappedHomologyRetracts
public import MathlibExt.Algebra.Homology.HomComplex.ExactFaithfulProjectiveClassReflection
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# Native mapped model inverses through actual coefficient retractions

The inverse of an actual mapped quasi-isomorphism is determined by the native
homology inclusion, the other native inverse, and the homology retraction.
The original natural coefficient squares give both inverse equations. An exact
containing coefficient functor maps original model quasi-isomorphisms, and native
injective-resolution augmentations earn their original comparison. These are
characteristics of existing native isomorphisms; no new comparison factory or
mapped-injectivity premise is introduced.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  (ι : F ⟶ G) (π : G ⟶ F) (h : ι ≫ π = 𝟙 F)
  {K L : CochainComplex C ℤ} (q : K ⟶ L) (n : ℤ)
  [_root_.QuasiIsoAt ((G.mapHomologicalComplex (.up ℤ)).map q) n]

include h

local instance : _root_.QuasiIsoAt ((F.mapHomologicalComplex (.up ℤ)).map q) n :=
  coefficientMappedQuasiIsoAt_of_retract F G ι π h q n

/-- **The actual native containing-model inverse gives a right inverse
after coefficient retraction.**
Fix abelian $C,D$ with independent worlds, additive $F,G$, actual natural
$\iota:F\to G$, $\pi:G\to F$ with $\iota;\pi=\mathrm{id}_F$, original integer
complexes $K,L$, $q:K\to L$ and $n\in\mathbb Z$. Assume the actual $Gq$ is native
quasi-isomorphic at $n$. Write $A=H^n(Fq)$, $B=H^n(Gq)$, and $i_K,i_L,p_K,p_L$
for the native coefficient homology maps. Then $A;(i_L;B^{-1};p_K)=\mathrm{id}$.
The actual naturality square and homology retract earn the inverse equation.

Source: derived here. -/
lemma coefficientMappedModel_right_inverse :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℤ)).map q) n ≫
        (HomologicalComplex.homologyMap ((ι.mapHomologicalComplex (.up ℤ)).app L) n ≫
          (_root_.isoOfQuasiIsoAt ((G.mapHomologicalComplex (.up ℤ)).map q) n).inv ≫
          HomologicalComplex.homologyMap ((π.mapHomologicalComplex (.up ℤ)).app K) n) =
      𝟙 _ := by
  have hn := NatTrans.mapHomologicalComplex_naturality ι q
  have hh := congrArg (fun f : (F.mapHomologicalComplex (.up ℤ)).obj K ⟶
      (G.mapHomologicalComplex (.up ℤ)).obj L => HomologicalComplex.homologyMap f n) hn
  simp only [HomologicalComplex.homologyMap_comp] at hh
  have hr := (coefficientMappedHomologyRetract F G ι π h K n).retract
  calc
    _ = (HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℤ)).map q) n ≫
        HomologicalComplex.homologyMap ((ι.mapHomologicalComplex (.up ℤ)).app L) n) ≫
        ((_root_.isoOfQuasiIsoAt ((G.mapHomologicalComplex (.up ℤ)).map q) n).inv ≫
          HomologicalComplex.homologyMap ((π.mapHomologicalComplex (.up ℤ)).app K) n) := by
      rw [Category.assoc]
    _ = (HomologicalComplex.homologyMap ((ι.mapHomologicalComplex (.up ℤ)).app K) n ≫
        HomologicalComplex.homologyMap ((G.mapHomologicalComplex (.up ℤ)).map q) n) ≫
        ((_root_.isoOfQuasiIsoAt ((G.mapHomologicalComplex (.up ℤ)).map q) n).inv ≫
          HomologicalComplex.homologyMap ((π.mapHomologicalComplex (.up ℤ)).app K) n) := by
      rw [hh]
    _ = HomologicalComplex.homologyMap ((ι.mapHomologicalComplex (.up ℤ)).app K) n ≫
        HomologicalComplex.homologyMap ((π.mapHomologicalComplex (.up ℤ)).app K) n := by
      rw [Category.assoc,
        ← Category.assoc
          (HomologicalComplex.homologyMap ((G.mapHomologicalComplex (.up ℤ)).map q) n)
          (_root_.isoOfQuasiIsoAt ((G.mapHomologicalComplex (.up ℤ)).map q) n).inv
          (HomologicalComplex.homologyMap ((π.mapHomologicalComplex (.up ℤ)).app K) n),
        _root_.isoOfQuasiIsoAt_hom_inv_id, Category.id_comp]
    _ = _ := hr

/-- **The same actual coefficient composite is the inverse of the
existing native model isomorphism.**
For abelian $C,D$ with independent worlds, additive $F,G$, actual coefficient
retraction $\iota;\pi=\mathrm{id}_F$, original $q:K\to L$ and integer $n$,
assume native quasi-isomorphism of $Gq$ at $n$. The native arrow-retract theorem
earns quasi-isomorphism of $Fq$, and its existing native inverse satisfies
$H^n(Fq)^{-1}=H^n(\iota_L);H^n(Gq)^{-1};H^n(\pi_K)$.
This identifies the actual native inverse, without defining another isomorphism.

Source: derived here. -/
lemma coefficientMappedModel_native_inverse :
    (_root_.isoOfQuasiIsoAt ((F.mapHomologicalComplex (.up ℤ)).map q) n).inv =
      HomologicalComplex.homologyMap ((ι.mapHomologicalComplex (.up ℤ)).app L) n ≫
        (_root_.isoOfQuasiIsoAt ((G.mapHomologicalComplex (.up ℤ)).map q) n).inv ≫
        HomologicalComplex.homologyMap ((π.mapHomologicalComplex (.up ℤ)).app K) n := by
  apply (cancel_epi (_root_.isoOfQuasiIsoAt
    ((F.mapHomologicalComplex (.up ℤ)).map q) n).hom).1
  rw [Iso.hom_inv_id]
  exact (coefficientMappedModel_right_inverse F G ι π h q n).symm

end CochainComplex.HomComplex
