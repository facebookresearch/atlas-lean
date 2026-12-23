/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.AnodyneWeakEquivalence
public import MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Kan mapping spaces for injectively fibrant algebra prestacks

For any algebra prestack `D` and injectively fibrant algebra prestack `T`, the enriched
mapping space `mapping k D T` is a Kan complex. No fibrancy condition on `D` is needed.
-/

@[expose] public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.DerivedPrestackMapping

open CategoryTheory MonoidalCategory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels (WeakEquivalence)
open scoped Simplicial

variable {k : Type u} [CommRing k]

private abbrev tensorParam (D : Prestack k) (P : SSet.{u + 1}) : Prestack k :=
  D ⋙ tensorRight P

private def uncurryParam {D T : Prestack k} {P : SSet.{u + 1}}
    (a : P ⟶ mapping k D T) : tensorParam D P ⟶ T := by
  let h := Functor.functorHomEquiv ((toSimplicial k).obj D) ((toSimplicial k).obj T) P a
  refine { app := fun C => { app := fun n => ↾fun z => (h.app n z.2).app C z.1
                             naturality := ?_ }, naturality := ?_ }
  · intro n m θ
    ext z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h.naturality θ z.2) C) z.1
  · intro C C' f
    ext n z
    exact (h.app n z.2).naturality_apply f z.1

private def curryParam {D T : Prestack k} {P : SSet.{u + 1}}
    (a : tensorParam D P ⟶ T) : P ⟶ mapping k D T := by
  refine (Functor.functorHomEquiv ((toSimplicial k).obj D) ((toSimplicial k).obj T) P).symm ?_
  refine { app := fun n p => { app := fun C => ↾fun x => (a.app C).app n (x, p)
                               naturality := ?_ }, naturality := ?_ }
  · intro C C' f
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality f) n)
      (show (D.obj C).obj n × P.obj n from (x, p))
  · intro n m θ p
    apply NatTrans.ext
    funext C
    apply ConcreteCategory.hom_ext
    intro x
    exact (a.app C).naturality_apply θ (show (D.obj C).obj n × P.obj n from (x, p))

private theorem curry_uncurry {D T : Prestack k} {P : SSet.{u + 1}}
    (a : P ⟶ mapping k D T) : curryParam (uncurryParam a) = a := by
  apply (Functor.functorHomEquiv ((toSimplicial k).obj D) ((toSimplicial k).obj T) P).injective
  rw [curryParam, Equiv.apply_symm_apply]
  rfl

private def paramMap (D : Prestack k) {P P' : SSet.{u + 1}} (i : P ⟶ P') :
    tensorParam D P ⟶ tensorParam D P' :=
  Functor.whiskerLeft D ((curriedTensor SSet).flip.map i)

private theorem curry_paramMap {D T : Prestack k} {P P' : SSet.{u + 1}}
    (i : P ⟶ P') (a : tensorParam D P' ⟶ T) :
    curryParam (paramMap D i ≫ a) = i ≫ curryParam a := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro p
  apply Functor.functorHom_ext
  intro m θ
  apply NatTrans.ext
  funext C
  apply ConcreteCategory.hom_ext
  intro x
  change (a.app C).app m (x, i.app m (P.map θ p)) =
    (a.app C).app m (x, P'.map θ (i.app n p))
  rw [i.naturality_apply]

/-- Mapping from any prestack into an injectively fibrant prestack gives a Kan complex. -/
theorem mapping_kan (D T : Prestack k) (hT : IsInjectivelyFibrant T) :
    SSet.KanComplex (mapping k D T) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  let j := paramMap D (SSet.horn (n + 1) i).ι
  have hmono (C : SAlg k) : Mono (j.app C) := by
    change Mono (D.obj C ◁ (SSet.horn (n + 1) i).ι)
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro a b h
    have e : (a.1, a.2.val) = (b.1, b.2.val) := h
    exact Prod.ext (Prod.mk.inj e).1 (Subtype.ext (Prod.mk.inj e).2)
  have hw (C : SAlg k) : WeakEquivalence (j.app C) :=
    SSet.Realization.weakEquivalence_of_anodyne
      ((SSet.anodyneExtensions.horn_ι (n := n + 1) i).whiskerLeft (D.obj C))
  obtain ⟨g, hg⟩ := hT _ _ j (fun C => ⟨hmono C, hw C⟩) (uncurryParam hf.desc)
  have e : (SSet.horn (n + 1) i).ι ≫ curryParam g = hf.desc :=
    (curry_paramMap _ g).symm.trans ((congrArg curryParam hg).trans (curry_uncurry _))
  exact ⟨curryParam g, fun l hl => by
    rw [← SSet.horn.ι_ι i l hl, Category.assoc, e, hf.ι_desc]⟩

end MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
