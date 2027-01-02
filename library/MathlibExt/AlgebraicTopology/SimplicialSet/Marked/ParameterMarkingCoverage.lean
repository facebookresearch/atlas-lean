/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialSet.Marked.MarkingCoverage
import MathlibExt.AlgebraicTopology.SimplicialSet.Marked.ParameterUnderlyingPushout

/-!
# Exact inherited markings of original parameter pushout-products

When the original source map covers every target marked edge, the actual
parameter pushout-product does too: its original second side contains the
same parameter edge and a chosen original marked source edge. For a monic
source map, the native pushout-product source is therefore canonically the full
target-inherited marking on its original carrier; the parameter map need not be
monic, since only reflection of marks along the comparison map is used.
-/

noncomputable section
universe u
open CategoryTheory Opposite
open scoped Simplicial

namespace SSet.Marked

/-- The original second side covers every target mark of the actual parameter pushout-product. -/
theorem parameterSquare_markingSurjective {A D : SSet.{u}} {X Y : Marked.{u}}
    {a : A ⟶ D} {f : X ⟶ Y} (sq : maxTensorBifunctor.PushoutObjObj f a) (hf : MarkingSurjective f) :
    MarkingSurjective sq.ι := by
  intro e he
  let z : D _⦋1⦌ × Y.toSSet _⦋1⦌ := e
  obtain ⟨x, hx, h⟩ := hf z.2 he.2
  let v : (prod (max D) X).toSSet _⦋1⦌ := (z.1, x)
  refine ⟨sq.inr.hom.app (op ⦋1⦌) v,
    sq.inr.preserve ⟨Set.mem_univ _, hx⟩, ?_⟩
  have hc := ConcreteCategory.congr_hom
    (congr_app (congrArg Hom.hom sq.inr_ι) (op ⦋1⦌)) v
  change sq.ι.hom.app (op ⦋1⦌)
      (sq.inr.hom.app (op ⦋1⦌) v) = z
  exact hc.trans (congrArg (fun y => (z.1, y)) h)

/-- The actual canonical parameter pushout-product retains the full original target mark coverage. -/
theorem parameterPushoutProduct_markingSurjective {A D : SSet.{u}} {X Y : Marked.{u}}
    (a : A ⟶ D) (f : X ⟶ Y) (hf : MarkingSurjective f) :
    MarkingSurjective (parameterPushoutProduct a f) :=
  parameterSquare_markingSurjective (parameterPushout a f) hf

/-- Every native parameter square with a monic, mark-covering source map has the full
target-inherited marking on its original carrier; the parameter map need not be monic. -/
def parameterSquareSourceComapIso {A D : SSet.{u}} {X Y : Marked.{u}}
    {a : A ⟶ D} {f : X ⟶ Y} [Mono f] (sq : maxTensorBifunctor.PushoutObjObj f a)
    (hf : MarkingSurjective f) : sq.pt ≅ comap (prod (max D) Y) sq.ι.hom := by
  refine isoMk (Iso.refl _) (fun e => ⟨fun he => sq.ι.preserve he, fun he => ?_⟩)
  change sq.ι.hom.app (op ⦋1⦌) e ∈ (prod (max D) Y).marking at he
  let s := underlyingParameterSquare sq
  let ev := (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋1⦌)
  have hc := Limits.isColimitOfPreserves ev s.isPushout.isColimit
  obtain ⟨j, y, hy⟩ := Limits.Types.jointly_surjective_of_isColimit hc e
  have key : (∃ y : ((maxTensorBifunctor.obj Y).obj A).toSSet _⦋1⦌,
        sq.inl.hom.app (op ⦋1⦌) y = e) ∨
      (∃ x : ((maxTensorBifunctor.obj X).obj D).toSSet _⦋1⦌,
        sq.inr.hom.app (op ⦋1⦌) x = e) := by
    match j, y, hy with
    | none, y, hy => exact Or.inl ⟨_, hy⟩
    | some .left, y, hy => exact Or.inl ⟨y, hy⟩
    | some .right, y, hy => exact Or.inr ⟨y, hy⟩
  change e ∈ sq.pt.marking
  rcases key with ⟨y, rfl⟩ | ⟨x, rfl⟩
  · have hc' : sq.ι.hom.app (op ⦋1⦌) (sq.inl.hom.app (op ⦋1⦌) y) =
        ((maxTensorBifunctor.obj Y).map a).hom.app (op ⦋1⦌) y :=
      ConcreteCategory.congr_hom (congr_app (congrArg Hom.hom sq.inl_ι) (op ⦋1⦌)) y
    have h2 := hc' ▸ he
    exact sq.inl.preserve ⟨Set.mem_univ _, h2.2⟩
  · have hc' : sq.ι.hom.app (op ⦋1⦌) (sq.inr.hom.app (op ⦋1⦌) x) =
        ((maxTensorBifunctor.map f).app D).hom.app (op ⦋1⦌) x :=
      ConcreteCategory.congr_hom (congr_app (congrArg Hom.hom sq.inr_ι) (op ⦋1⦌)) x
    have h2 := hc' ▸ he
    exact sq.inr.preserve ⟨Set.mem_univ _, hf.reflect _ h2.2⟩

/-- The native parameter corner source of a monic, mark-covering source map has exactly the
inherited original target marking; the parameter map need not be monic. -/
def parameterPushoutProductSourceComapIso {A D : SSet.{u}} {X Y : Marked.{u}}
    (a : A ⟶ D) (f : X ⟶ Y) [Mono f] (hf : MarkingSurjective f) :
    (parameterPushout a f).pt ≅ comap (prod (max D) Y) (parameterPushoutProduct a f).hom :=
  parameterSquareSourceComapIso (parameterPushout a f) hf

end SSet.Marked
