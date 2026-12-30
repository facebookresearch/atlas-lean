/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# Computing a left derived functor on an object with a functorial resolution

Let `L : C ⥤ D` be a localization functor for `W`, and let `LF : D ⥤ H` be a left derived functor
of `Ψ : C ⥤ H`, with counit `α : L ⋙ LF ⟶ Ψ`. Assume that `L`, `Ψ` and `α` factor through a functor
`q : C ⥤ K`, as `Q : K ⥤ D`, `Φ : K ⥤ H` and `ε : Q ⋙ LF ⟶ Φ`. If `S : C ⥤ K` is a functor with a
natural transformation `σ : S ⟶ q` such that both `S ⋙ Q` and `S ⋙ Φ` invert `W`, then `α.app X` is
an isomorphism for every `X` such that `Q` and `Φ` both invert `σ.app X`.
-/

public section

namespace CategoryTheory.Functor

variable {C K D H : Type*} [Category* C] [Category* K] [Category* D] [Category* H]
  {L : C ⥤ D} {W : MorphismProperty C} [L.IsLocalization W] {Ψ : C ⥤ H} {LF : D ⥤ H}
  {q : C ⥤ K} {Q : K ⥤ D} {Φ : K ⥤ H}

-- Let `LF` be a left derived functor of `Ψ` along the localization functor `L` for `W`, with counit
-- `α : L ⋙ LF ⟶ Ψ`. Assume that `L`, `Ψ` and `α` factor, up to isomorphism, through a functor `q :
-- C ⥤ K` as `Q : K ⥤ D`, `Φ : K ⥤ H` and `ε : Q ⋙ LF ⟶ Φ`, and that `σ : S ⟶ q` is a natural
-- transformation such that `S ⋙ Q` and `S ⋙ Φ` invert `W`. If `Q` and `Φ` invert `σ.app X`, then
-- `α.app X` is an isomorphism.
theorem isIso_leftDerivedCounit_of_resolution (α : L ⋙ LF ⟶ Ψ) [LF.IsLeftDerivedFunctor α W]
    (e : q ⋙ Q ≅ L) (e' : q ⋙ Φ ≅ Ψ) (ε : Q ⋙ LF ⟶ Φ)
    (hε : ∀ Y, ε.app (q.obj Y) ≫ e'.hom.app Y = LF.map (e.hom.app Y) ≫ α.app Y)
    {S : C ⥤ K} (σ : S ⟶ q) (hQ : W.IsInvertedBy (S ⋙ Q)) (hΦ : W.IsInvertedBy (S ⋙ Φ))
    (X : C) [IsIso (Q.map (σ.app X))] [IsIso (Φ.map (σ.app X))] :
    IsIso (α.app X) := by
  let G : D ⥤ H := Localization.lift (S ⋙ Φ) hΦ L
  let g : L ⋙ G ≅ S ⋙ Φ := Localization.fac (S ⋙ Φ) hΦ L
  let T : D ⥤ D := Localization.lift (S ⋙ Q) hQ L
  let t : L ⋙ T ≅ S ⋙ Q := Localization.fac (S ⋙ Q) hQ L
  let τ' : L ⋙ T ⟶ L ⋙ 𝟭 D := t.hom ≫ whiskerRight σ Q ≫ e.hom
  obtain ⟨τ, hτ'⟩ : ∃ τ : T ⟶ 𝟭 D, whiskerLeft L τ = τ' :=
    (Localization.full_whiskeringLeft L W D).map_surjective τ'
  have hτ (Y : C) : τ.app (L.obj Y) = t.hom.app Y ≫ Q.map (σ.app Y) ≫ e.hom.app Y :=
    congr_app hτ' Y
  let l : G ⟶ LF := LF.leftDerivedLift α W G (g.hom ≫ whiskerRight σ Φ ≫ e'.hom)
  have hl (Y : C) :
      l.app (L.obj Y) ≫ α.app Y = g.hom.app Y ≫ Φ.map (σ.app Y) ≫ e'.hom.app Y :=
    LF.leftDerived_fac_app α W G (g.hom ≫ whiskerRight σ Φ ≫ e'.hom) Y
  let ν' : L ⋙ T ⋙ LF ⟶ L ⋙ G := whiskerRight t.hom LF ≫ whiskerLeft S ε ≫ g.inv
  obtain ⟨ν, hν'⟩ : ∃ ν : T ⋙ LF ⟶ G, whiskerLeft L ν = ν' :=
    (Localization.full_whiskeringLeft L W H).map_surjective ν'
  have hν (Y : C) : ν.app (L.obj Y) =
      LF.map (t.hom.app Y) ≫ ε.app (S.obj Y) ≫ g.inv.app Y := congr_app hν' Y
  have fac : ν ≫ l = whiskerRight τ LF := by
    apply LF.leftDerived_ext α W
    ext Y
    have h : LF.map (Q.map (σ.app Y)) ≫ ε.app (q.obj Y) = ε.app (S.obj Y) ≫ Φ.map (σ.app Y) :=
      ε.naturality (σ.app Y)
    calc (ν.app (L.obj Y) ≫ l.app (L.obj Y)) ≫ α.app Y
        = LF.map (t.hom.app Y) ≫ (ε.app (S.obj Y) ≫ Φ.map (σ.app Y)) ≫ e'.hom.app Y := by
          rw [Category.assoc, hl, hν]
          simp
      _ = LF.map (τ.app (L.obj Y)) ≫ α.app Y := by
          rw [hτ, LF.map_comp, LF.map_comp, ← h, Category.assoc, Category.assoc, Category.assoc, hε]
  have h₁ : ν.app (L.obj X) ≫ l.app (L.obj X) = LF.map (τ.app (L.obj X)) :=
    congr_app fac (L.obj X)
  have : IsIso (LF.map (τ.app (L.obj X))) := by
    rw [hτ]
    infer_instance
  have : IsIso (l.app (L.obj X) ≫ α.app X) := by
    rw [hl]
    infer_instance
  have : IsSplitEpi (l.app (L.obj X)) :=
    ⟨⟨CategoryTheory.inv (LF.map (τ.app (L.obj X))) ≫ ν.app (L.obj X), by
      rw [Category.assoc, h₁, IsIso.inv_hom_id]⟩⟩
  have : IsSplitMono (l.app (L.obj X)) :=
    ⟨⟨α.app X ≫ CategoryTheory.inv (l.app (L.obj X) ≫ α.app X), by
      rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩
  have : IsIso (l.app (L.obj X)) := isIso_of_mono_of_isSplitEpi _
  exact IsIso.of_isIso_comp_left (l.app (L.obj X)) (α.app X)

end CategoryTheory.Functor
