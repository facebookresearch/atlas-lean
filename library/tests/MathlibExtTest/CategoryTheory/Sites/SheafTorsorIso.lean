/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.SheafTorsorIso

/-!
# Tests for morphisms of torsors and trivial torsors
-/

@[expose] public section

namespace MathlibExtTest.CategoryTheory.Sites.SheafTorsorIso

open _root_.CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [Ring R]
  {M : Sheaf J (ModuleCat.{w} R)}

/-- A morphism of torsors is an isomorphism, so it has an inverse morphism of torsors. -/
noncomputable example {T T' : SheafTorsor M} (f : T ⟶ T') : T' ⟶ T :=
  inv f

/-- A morphism of torsors is an isomorphism of the underlying sheaves of sets. -/
example {T T' : SheafTorsor M} (f : T ⟶ T') : IsIso f.hom :=
  ⟨⟨(inv f).hom, congrArg SheafTorsor.Hom.hom (IsIso.hom_inv_id f),
    congrArg SheafTorsor.Hom.hom (IsIso.inv_hom_id f)⟩⟩

/-- The trivial torsor has a global section, the zero section. -/
example [J.HasSheafCompose (forget (ModuleCat.{w} R))] :
    Nonempty (SheafTorsor.trivial M).P.obj.sections :=
  (SheafTorsor.nonempty_iso_trivial_iff (SheafTorsor.trivial M)).1 ⟨Iso.refl _⟩

/-- A torsor with a global section is trivial. -/
example [J.HasSheafCompose (forget (ModuleCat.{w} R))] (T : SheafTorsor M)
    (s : T.P.obj.sections) : Nonempty (T ≅ SheafTorsor.trivial M) :=
  (SheafTorsor.nonempty_iso_trivial_iff T).2 ⟨s⟩

/-- The page's statement in one theorem: its first part inverts every morphism of torsors. -/
noncomputable example {T T' : SheafTorsor M} (f : T ⟶ T') : T' ⟶ T :=
  haveI := (SheafTorsor.isIso_and_nonempty_iso_trivial_iff (M := M)).1 f
  inv f

/-- Its second part makes a torsor with a global section trivial. -/
example [J.HasSheafCompose (forget (ModuleCat.{w} R))] (T : SheafTorsor M)
    (s : T.P.obj.sections) : Nonempty (T ≅ SheafTorsor.trivial M) :=
  ((SheafTorsor.isIso_and_nonempty_iso_trivial_iff (M := M)).2 T).2 ⟨s⟩

end MathlibExtTest.CategoryTheory.Sites.SheafTorsorIso
