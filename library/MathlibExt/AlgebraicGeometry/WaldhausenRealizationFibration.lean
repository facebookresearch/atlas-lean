/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.WaldhausenRowDiagonal

/-!
# Flags with a family isomorphic to their image form a realization fibration

Let `F` be an exact functor between abelian categories which sends the objects of `P` to objects of
`Q` and satisfies `IsArtinReesLocalization P Q F`. The exact flags with objects in `P` and a family
of flags isomorphic to their image form a realization fibration over the diagonal of the
S-construction for `Q`.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WaldhausenExactFlags

open CategoryTheory CategoryTheory.Limits CategoryTheory.FunctorMix Opposite Simplicial
open MathlibExt.ArtinRees MonoidalCategory CartesianMonoidalCategory

universe u v

variable {C D : Type u} [Category.{v} C] [Abelian C] [Category.{v} D] [Abelian D]
  {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (hF : ∀ x, P x → Q (F.obj x)) {n : ℕ} (S : Fin (n + 1) ⥤ Core (SLevel Q n))

omit [Abelian C] in
/-- The morphism in the groupoid of exact flags given by an isomorphism between their underlying
diagrams. -/
def coreOf {k : ℕ} {R : ObjectProperty D} {X Y : SLevel R k} (e : X.obj ≅ Y.obj) :
    Core.mk X ⟶ Core.mk Y :=
  CoreHom.mk (ObjectProperty.isoMk _ e)

/-- For a flag over the first member of a chain `S` of isomorphisms between exact flags, the
isomorphism from its image under `F` to a restriction of this member, as a morphism in the groupoid
of exact flags. -/
def FlagPart.base {k : SimplexCategory} (s : FlagPart P F (S.obj 0).of k) :
    Core.mk ((mapLevel P Q F hF k.len).obj s.flag) ⟶
      (restrictFunctor Q s.vertex).core.obj (S.obj 0) :=
  coreOf (X := (mapLevel P Q F hF k.len).obj s.flag)
    (Y := (restrictFunctor Q s.vertex).obj (S.obj 0).of) s.iso

/-- The map from the simplicial set of flags over the first member of a chain `S` of isomorphisms
between exact flags to `chainLifts P Q F hF`, which adds to such a flag the restrictions of the
members of `S` at its vertices. -/
def partsToLifts : flagParts P F (S.obj 0).of ⟶ chainLifts P Q F hF where
  app k := ↾fun (s : FlagPart P F (S.obj 0).of k.unop) =>
    { flag := s.flag
      obj := fun j => (restrictFunctor Q s.vertex).core.obj (S.obj (s.vertex j))
      iso := fun j => s.base hF S ≫
        (restrictFunctor Q s.vertex).core.map (S.map (homOfLE (Fin.zero_le (s.vertex j)))) }
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    rfl

private lemma partsToLifts_chain : partsToLifts (P := P) (F := F) hF S ≫ chainLiftsChain P Q F hF =
    flagPartsProj P F (S.obj 0).of ≫ SSet.yonedaEquiv.symm S := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun s => ?_)
  let s' : FlagPart P F (S.obj 0).of k.unop := s
  let G := (restrictFunctor Q s'.vertex).core
  refine CategoryTheory.Functor.ext (fun j => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change Groupoid.inv (s'.base hF S ≫ G.map (S.map _)) ≫ s'.base hF S ≫ G.map (S.map _) =
    G.map (S.map (s'.vertex.monotone.functor.map f))
  rw [← cancel_epi (s'.base hF S ≫ G.map (S.map (homOfLE (Fin.zero_le (s'.vertex i))))),
    ← Category.assoc, Groupoid.comp_inv, Category.id_comp, Category.assoc, ← G.map_comp,
    ← S.map_comp]
  rfl

variable {S} in
/-- Flags over the first flag of a chain are determined by their vertices and the family. -/
private lemma eq_of_partsToLifts_eq {k : SimplexCategory} {s s' : FlagPart P F (S.obj 0).of k}
    (hv : s.vertex = s'.vertex)
    (h : (partsToLifts hF S).app (op k) s = (partsToLifts hF S).app (op k) s') : s = s' := by
  obtain ⟨v, A, φ⟩ := s
  obtain ⟨v', A', φ'⟩ := s'
  dsimp only at hv
  subst hv
  obtain rfl : A = A' := congrArg ChainLift.flag h
  have key {t t' : ChainLift P Q F hF k} (e : t = t') (j) :
      t.iso j ≫ eqToHom (by rw [e]) = eqToHom (by rw [e]) ≫ t'.iso j := by subst e; simp
  have h1 := (Category.comp_id _).symm.trans ((key h 0).trans (Category.id_comp _))
  have h2 := (cancel_mono _).mp h1
  have h3 : φ = φ' := Iso.ext (congrArg (fun f => f.iso.hom.hom) h2)
  rw [h3]

variable {S hF} in
/-- Families given by restrictions of a chain come from flags over its first flag. -/
private lemma exists_partsToLifts_eq {k : SimplexCategory} (t : ChainLift P Q F hF k)
    (v : Fin (k.len + 1) →o Fin (n + 1))
    (h : t.chain = orderFunctor v ⋙ S ⋙ (restrictFunctor Q v).core) :
    ∃ s : FlagPart P F (S.obj 0).of k, s.vertex = v ∧ (partsToLifts hF S).app (op k) s = t := by
  obtain ⟨A, V, θ⟩ := t
  let G := (restrictFunctor Q v).core
  obtain rfl : V = fun j => G.obj (S.obj (v j)) := funext fun j => Functor.congr_obj h j
  have hθ (j) : Groupoid.inv (θ 0) ≫ θ j =
      G.map (S.map (v.monotone.functor.map (homOfLE (Fin.zero_le j)))) := by
    have h1 := Functor.congr_hom h (homOfLE (Fin.zero_le j))
    exact h1.trans ((Category.id_comp _).trans (Category.comp_id _))
  let φ : Core.mk ((mapLevel P Q F hF k.len).obj A) ⟶ G.obj (S.obj 0) :=
    θ 0 ≫ Groupoid.inv (G.map (S.map (homOfLE (Fin.zero_le (v 0)))))
  refine ⟨⟨v, A, (ObjectProperty.ι _).mapIso φ.iso⟩, rfl, ?_⟩
  refine ChainLift.ext_iso rfl (fun j => rfl) fun j => ?_
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  change φ ≫ G.map (S.map _) = θ j
  have h2 : S.map (homOfLE (Fin.zero_le (v j))) = S.map (homOfLE (Fin.zero_le (v 0))) ≫
      S.map (v.monotone.functor.map (homOfLE (Fin.zero_le j))) := S.map_comp _ _
  rw [h2, G.map_comp, ← hθ, ← Category.assoc, ← Category.assoc, Category.assoc (θ 0),
    Groupoid.inv_comp, Category.comp_id, Groupoid.comp_inv, Category.id_comp]

/-- The simplicial set of flags over the first member of a chain `S` of isomorphisms between exact
flags is the pullback, along the simplex `S`, of the map from `chainLifts P Q F hF` to the diagonal
of the S-construction for `Q`. -/
lemma isPullback_partsToLifts : IsPullback (partsToLifts (P := P) (F := F) hF S)
    (flagPartsProj P F (S.obj 0).of) (chainLiftsChain P Q F hF) (SSet.yonedaEquiv.symm S) := by
  refine .of_forall_isPullback_app fun k => ?_
  refine (Types.isPullback_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩
  · exact congr($(partsToLifts_chain hF S) |>.app k)
  · rintro s s' ⟨h₁, h₂⟩
    exact eq_of_partsToLifts_eq (k := k.unop) hF
      (congrArg (fun x => (SSet.stdSimplex.objEquiv x).toOrderHom) h₂) h₁
  · intro t x h
    obtain ⟨s, h₁, h₂⟩ := exists_partsToLifts_eq (k := k.unop) t
      (SSet.stdSimplex.objEquiv x).toOrderHom h
    exact ⟨s, h₂, SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ h₁)⟩

section Fibration

variable (hz : ∀ X, IsZero X → P X)

/-- The flags of killed objects over a vertex of a chain. -/
private lemma vertexInc_partsToLifts (j : Fin (n + 1)) :
    vertexInc (P := P) (F := F) ((((diagonal Q).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op S :
        Fin 1 ⥤ Core (SLevel Q 0))).obj 0).of hz 0 ≫ partsToLifts hF _ =
      vertexInc (S.obj 0).of hz j ≫ partsToLifts hF S := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun A => ?_)
  let A' : SLevel (killed P F) k.unop.len := A
  refine ChainLift.ext_iso rfl (fun i => rfl) fun i => ?_
  refine Core.hom_ext (ObjectProperty.hom_ext _ ?_)
  ext a
  exact (isZero_killedFlag A' a).eq_of_src _ _

variable (h : IsArtinReesLocalization P Q F)

include h

/-- **Flags with a family isomorphic to their image.** Let `F` be an exact functor between abelian
categories which sends the objects of `P` to objects of `Q` and satisfies
`IsArtinReesLocalization P Q F`. The map from `chainLifts P Q F hF` to the diagonal of the
S-construction for `Q` is a realization fibration. -/
theorem isRealizationFibration_chainLiftsChain :
    SSet.IsRealizationFibration (chainLiftsChain P Q F hF) := by
  intro n σ i
  obtain ⟨S, rfl⟩ : ∃ S : (diagonal Q) _⦋n⦌, σ = SSet.yonedaEquiv.symm S :=
    ⟨SSet.yonedaEquiv σ, (Equiv.symm_apply_apply _ _).symm⟩
  let j := SSet.vtx i
  let S' : (diagonal Q) _⦋0⦌ := (diagonal Q).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op S
  have hi : i ≫ SSet.yonedaEquiv.symm S = SSet.yonedaEquiv.symm S' := by
    have h1 : SSet.stdSimplex.objEquiv (SSet.yonedaEquiv i) =
        SimplexCategory.const ⦋0⦌ ⦋n⦌ j := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
      obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_symm_app, Equiv.apply_symm_apply, h1]
  have sq := isPullback_partsToLifts (P := P) (F := F) hF S
  have sq' := isPullback_partsToLifts (P := P) (F := F) hF S'
  rw [← hi] at sq'
  let e := sq.isoPullback
  let e' := sq'.isoPullback
  have key : (vertexInc (P := P) (F := F) (Functor.obj S' 0).of h.zero 0 ≫ e'.hom) ≫
      SSet.BasePullback.over (chainLiftsChain P Q F hF) i (SSet.yonedaEquiv.symm S) =
        vertexInc (Functor.obj S 0).of h.zero j ≫ e.hom := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.comp_id, e, e',
        IsPullback.isoPullback_hom_fst]
      exact vertexInc_partsToLifts hF S h.zero j
    · simp only [Category.assoc, pullback.lift_snd, e, e', IsPullback.isoPullback_hom_snd_assoc,
        IsPullback.isoPullback_hom_snd]
      refine SSet.BasePullback.hom_ext_deg fun k A => ?_
      refine SSet.stdSimplex.ext _ _ fun l => ?_
      exact SSet.app_vtx i _ l
  refine ((realizationEquiv_vertexInc hF h (Functor.obj S' 0).of 0).comp
    (.of_isIso e'.hom)).of_comp_left ?_
  rw [key]
  exact (realizationEquiv_vertexInc hF h (Functor.obj S 0).of j).comp (.of_isIso e.hom)

end Fibration

end MathlibExt.AlgebraicGeometry.WaldhausenExactFlags
