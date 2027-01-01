/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFPresentedSections
public import MathlibExt.AlgebraicGeometry.DFMatchedFrames

/-!
# Changing the target chart of a framed presentation

A frame presenting a restricted label also presents the original label at the composite
test. Only the target chart changes. In particular the ratio between frames is unchanged.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

namespace MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

open EtaleMonoidInverseImage

universe u

variable {X T Y Z : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A}
  {f : T ⟶ X} [HasInverseImage f] {V W R : T.Etale}
  {b : Label ((monoidPullback f).obj A) V} {c : Label ((monoidPullback f).obj A) W}
  {d : Label ((monoidPullback f).obj A) R}

open Neighborhood

namespace Basis

variable {p : Y ⟶ W.left} {q : Y ⟶ V.left}

omit [HasInverseImage f] in
/-- A factorization through a chart map preserves the map to the base by `Over.w`. -/
theorem over_comp {p : Y ⟶ W.left} {q : Y ⟶ V.left}
    (i : W ⟶ V) (e : p ≫ i.left = q) : p ≫ W.hom = q ≫ V.hom := by
  rw [← e, Category.assoc]
  exact congrArg (p ≫ ·) (show i.left ≫ V.hom = W.hom from Over.w i.hom).symm

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. If the chart arrow `i` restricts `b` to `c`
and `p ≫ i.left = q`, use the source frame of a basis for `c` on `p` to present `b` on `q`. -/
def up (s : D.Basis f c p) (i : W ⟶ V)
    (h : ((monoidPullback f).obj A).obj.map i.op b = c) (e : p ≫ i.left = q) :
    D.Basis f b q where
  src := s.src.pull (𝟙 Y) (by rw [Category.id_comp, over_comp i e])
  valid := by
    have k := Above.pull s.valid (𝟙 Y) ((Category.id_comp _).trans (over_comp i e))
    unfold Above at k
    refine k.trans ⟨_, 𝟙 _, arrow _ i ?_, ?_⟩
    · change (𝟙 Y ≫ p) ≫ i.left = q
      rw [Category.id_comp, e]
    · exact (ConcreteCategory.congr_hom (((monoidPullback f).obj A).obj.map_id (op W)) c).trans
        h.symm

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Viewing a basis over its chart via the
identity arrow and the identity label restriction leaves the basis unchanged. -/
theorem up_id (s : D.Basis f b q) :
    s.up (𝟙 V) (ConcreteCategory.congr_hom (((monoidPullback f).obj A).obj.map_id (op V)) b)
      (Category.comp_id q) = s := Basis.mk.injEq _ _ _ _ |>.mpr s.src.pull_id

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For composable chart arrows restricting `b` to
`c` and `c` to `d`, viewing a basis for `d` successively over the two larger charts agrees with
viewing it over their composite, with the specified factorizations of the test. -/
theorem up_comp {p : Y ⟶ R.left} {q : Y ⟶ W.left} {r : Y ⟶ V.left}
    (s : D.Basis f d p) (i : W ⟶ V) (j : R ⟶ W)
    (h : ((monoidPullback f).obj A).obj.map i.op b = c)
    (k : ((monoidPullback f).obj A).obj.map j.op c = d)
    (e : p ≫ j.left = q) (l : q ≫ i.left = r) :
    (s.up j k e).up i h l = s.up (j ≫ i) (by rw [mapComposition, h, k])
      (show p ≫ j.left ≫ i.left = r by rw [← Category.assoc, e, l]) := by
  apply (Basis.mk.injEq _ _ _ _).mpr
  dsimp only [up]
  rw [Framed.pull_pull]
  exact Framed.pull_congr _ (Category.id_comp _) _ _

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. If `i` restricts `b` to `c` and
`p ≫ i.left = q`, viewing a basis for `c` over `i` and pulling it along `a` to `r = a ≫ q`
agrees with pulling it along `a` first and then viewing it over `i`. -/
theorem up_pull (s : D.Basis f c p) (i : W ⟶ V)
    (h : ((monoidPullback f).obj A).obj.map i.op b = c)
    (e : p ≫ i.left = q) (a : Z ⟶ Y) {r : Z ⟶ V.left} (l : a ≫ q = r) :
    (s.up i h e).pull a l =
      (s.pull a rfl).up i h (by rw [Category.assoc, e, l]) := by
  apply (Basis.mk.injEq _ _ _ _).mpr
  dsimp only [up, pull]
  rw [Framed.pull_pull, Framed.pull_pull]
  exact Framed.pull_congr _ ((Category.comp_id a).trans (Category.id_comp a).symm) _ _

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. When `i` restricts `b` to `c` and
`p ≫ i.left = q`, viewing two bases for `c` over `i` preserves their change of frame function. -/
theorem up_ratio (s t : D.Basis f c p) (i : W ⟶ V)
    (h : ((monoidPullback f).obj A).obj.map i.op b = c) (e : p ≫ i.left = q) :
    (s.up i h e).ratio (t.up i h e) = s.ratio t := by
  have he := Framed.scalar_pull (s.valid.comparable t.valid) (𝟙 Y)
    (show 𝟙 Y ≫ (p ≫ W.hom) ≫ f = (q ≫ V.hom) ≫ f by rw [Category.id_comp, over_comp i e])
    ((s.up i h e).valid.comparable (t.up i h e).valid)
  rw [Scheme.Hom.id_appTop, ConcreteCategory.id_apply] at he
  exact he.symm

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. If `i` restricts `b` to `c` and
`p ≫ i.left = q`, viewing a basis for `c` over `i` preserves its source weight. -/
theorem up_weight (s : D.Basis f c p) (i : W ⟶ V)
    (h : ((monoidPullback f).obj A).obj.map i.op b = c) (e : p ≫ i.left = q) :
    (s.up i h e).src.weight = s.src.weight := by
  dsimp only [up]
  rw [Framed.weight_pull]
  simp

end Basis

open TestSection

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. When the chart arrow `i` restricts `b` to `c`,
match the vector of each basis for `c` with the vector of the same basis viewed over `b` and
factored through `i.left`. -/
def reindexMatch (D : Structure A) (f : T ⟶ X) [HasInverseImage f] (i : W ⟶ V)
    {b : Label ((monoidPullback f).obj A) V} {c : Label ((monoidPullback f).obj A) W}
    (h : ((monoidPullback f).obj A).obj.map i.op b = c) :
    FrameMatch ((pullback i.left).obj (D.inverseLine f b)) (D.inverseLine f c) where
  holds p x y := ∃ s : D.Basis f c p,
    x = factor i.left p rfl (s.up i h rfl).vec ∧ y = s.vec
  cover p y := by
    obtain ⟨Z, a, ha, hy, s, hs⟩ := D.local_presentation f c p y
    exact ⟨Z, a, ha, hy, _, _, ⟨s, hs⟩, rfl, rfl⟩
  frames := by
    rintro Y p _ _ ⟨s, rfl, rfl⟩
    exact ⟨factor_frame _ _ (s.up i h rfl).frame, s.frame⟩
  stable := by
    rintro Y Z p _ _ ⟨s, rfl, rfl⟩ a
    refine ⟨s.pull a rfl, ?_, (s.vec_pull a rfl)⟩
    rw [res_factor _ _ a (Category.assoc a p i.left).symm, Basis.vec_pull]
    rw [Basis.up_pull]
  agree := by
    rintro Y p _ _ _ _ ⟨s, rfl, rfl⟩ ⟨t, rfl, rfl⟩
    refine ⟨s.ratio t, ?_, s.vec_change t⟩
    rw [(s.up i h rfl).vec_change (t.up i h rfl), Basis.up_ratio, factor_smul]

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the isomorphism from the pullback along a chart
arrow of the inverse-image line at `b` to the inverse-image line at the restriction of `b`. -/
def inverseReindex (D : Structure A) (f : T ⟶ X) [HasInverseImage f] (i : W ⟶ V)
    (b : Label ((monoidPullback f).obj A) V) :=
  (D.reindexMatch f i (b := b) rfl).iso ((D.isLine_inverseLine f b).pullback i.left)
    (D.isLine_inverseLine f _)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. If `i` restricts `b` to `c` and
`p ≫ i.left = q`, reindexing the factored vector of a basis viewed over `i` gives its original
vector after transport to the line at `c`. -/
theorem Basis.reindex_apply {p : Y ⟶ W.left} (s : D.Basis f c p) (i : W ⟶ V)
    (h : ((monoidPullback f).obj A).obj.map i.op b = c)
    {q : Y ⟶ V.left} (e : p ≫ i.left = q) :
    TestSection.map p ((D.inverseReindex f i b).hom ≫
      eqToHom (congrArg (D.inverseLine f (V := W)) h))
      (factor i.left p e (s.up i h e).vec) = s.vec := by
  subst c q
  rw [eqToHom_refl, Category.comp_id]
  exact (D.reindexMatch f i rfl).iso_apply _ _ ⟨s, rfl, rfl⟩

end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
