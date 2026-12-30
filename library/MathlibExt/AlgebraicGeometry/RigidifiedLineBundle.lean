/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import MathlibExt.AlgebraicGeometry.LineBundlePullback
public import MathlibExt.AlgebraicGeometry.ProjectiveLineSystems

/-!
# Line bundles rigidified along a section

The map `t : T ⟶ S` specifies the base scheme over `S`. We retain the chosen trivialization
along the induced section and compare two such choices over the same `T`.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.Rigidification

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ProjectiveLineSystems (LineBundle)

universe u

variable {X S T : Scheme.{u}}

/-- Given a section `e` of `f : X ⟶ S` and a morphism `t : T ⟶ S`, the induced section
`T ⟶ X ×[S] T` has projections `t ≫ e` and `𝟙 T`.

Source: [The Mathlib Community, *Mathlib* (v4.36.0, `CategoryTheory.Limits.pullback` and
`CategoryTheory.Limits.pullback.lift`)][mathlib-v4-36-0]. -/
def sectionAt (f : X ⟶ S) (e : S ⟶ X) (he : e ≫ f = 𝟙 S) (t : T ⟶ S) :
    T ⟶ pullback f t :=
  pullback.lift (t ≫ e) (𝟙 T) (by simp [he])

/-- Restriction of an invertible sheaf on `X ×[S] T` to `T` along the base change of the
section `e` of `f`, as an invertible sheaf on `T`.

Source: [The Mathlib Community, *Mathlib* (v4.36.0,
`AlgebraicGeometry.Scheme.Modules.pullback`)][mathlib-v4-36-0]. -/
def restrictToSection (f : X ⟶ S) (e : S ⟶ X) (he : e ≫ f = 𝟙 S) (t : T ⟶ S)
    (L : LineBundle (pullback f t)) : LineBundle T :=
  ⟨(Scheme.Modules.pullback (sectionAt f e he t)).obj L.val,
    IsLineBundle.pullback (sectionAt f e he t) L.property⟩

/-- **Line bundle rigidified along a section.** For a morphism of schemes `f : X ⟶ S`, a
section `e` of `f` and `t : T ⟶ S`, take a line bundle `L` on `X ×[S] T` together with a
specified isomorphism from the structure sheaf of `T` to the pullback of `L` along the
induced section `e_T`.

Source: [The Stacks project authors, *The Stacks Project* (Tag 0D24, §99.11, definition
between Lemmas 99.11.4 and 99.11.5, 2026-12-20)][stacks-project]. -/
structure RigidifiedLineBundle (f : X ⟶ S) (e : S ⟶ X) (he : e ≫ f = 𝟙 S) (t : T ⟶ S) where
  /-- The invertible sheaf on the fibre product. -/
  line : LineBundle (pullback f t)
  /-- The chosen isomorphism `𝒪_T ≅ e_T^* L`. -/
  rigidification : structureModule T ≅ (restrictToSection f e he t line).val

/-- **Isomorphism of rigidified line bundles.** For two bundles over the same `t : T ⟶ S`
rigidified along the same base-changed section `e_T`, this is an isomorphism `u` of the
underlying sheaves whose pullback along `e_T` carries the first choice to the second:
`e_T^*u ∘ α = α'`.

Source: [The Stacks project authors, *The Stacks Project* (Tag 0D24, §99.11, definition
between Lemmas 99.11.4 and 99.11.5, 2026-12-20)][stacks-project]. -/
structure RigidifiedLineBundle.Iso {f : X ⟶ S} {e : S ⟶ X} {he : e ≫ f = 𝟙 S} {t : T ⟶ S}
    (L M : RigidifiedLineBundle f e he t) where
  /-- The isomorphism on `X ×[S] T`. -/
  iso : L.line.val ≅ M.line.val
  /-- Compatibility with the two trivializations on `T`. -/
  comm : L.rigidification ≪≫ (Scheme.Modules.pullback (sectionAt f e he t)).mapIso iso =
    M.rigidification

end MathlibExt.AlgebraicGeometry.Rigidification
