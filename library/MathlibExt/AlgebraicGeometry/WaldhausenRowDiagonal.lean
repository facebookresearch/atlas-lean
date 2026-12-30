/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.WaldhausenChainLifts

/-!
# The simplicial set of exact flags and the diagonal of the S-construction

Let `P` be a property of the objects of an abelian category which is stable under isomorphisms. The
realization of the diagonal of the S-construction for `P`, whose simplices are chains of
isomorphisms between exact flags with objects in `P`, is homotopy equivalent to the realization of
the simplicial set of exact flags with objects in `P`.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WaldhausenExactFlags

open CategoryTheory CategoryTheory.Limits CategoryTheory.FunctorMix Opposite Simplicial
open MathlibExt.ArtinRees MonoidalCategory CartesianMonoidalCategory

universe u v

section Chain

variable {𝓖 : Type u} [Groupoid.{v} 𝓖] {k : ℕ} (V : Fin (k + 1) ⥤ 𝓖)

/-- The canonical morphism between two objects of a chain in a groupoid, given by the maps of the
chain and their inverses. -/
def chainHom (i j : Fin (k + 1)) : V.obj i ⟶ V.obj j :=
  Groupoid.inv (V.map (homOfLE (Fin.zero_le i))) ≫ V.map (homOfLE (Fin.zero_le j))

private lemma chainHom_comp (i j l : Fin (k + 1)) :
    chainHom V i j ≫ chainHom V j l = chainHom V i l := by
  unfold chainHom
  rw [Category.assoc, ← Category.assoc (V.map _), Groupoid.comp_inv, Category.id_comp]

private lemma chainHom_self (i : Fin (k + 1)) : chainHom V i i = 𝟙 _ := Groupoid.inv_comp _

private lemma map_eq_chainHom {i j : Fin (k + 1)} (f : i ⟶ j) : V.map f = chainHom V i j := by
  have h : V.map (homOfLE (Fin.zero_le j)) = V.map (homOfLE (Fin.zero_le i)) ≫ V.map f := by
    rw [← V.map_comp]; rfl
  rw [chainHom, h, ← Category.assoc, Groupoid.inv_comp, Category.id_comp]

private lemma chainHom_map {𝓖' : Type u} [Groupoid.{v} 𝓖'] {l : ℕ} (θ : Fin (l + 1) ⥤ Fin (k + 1))
    (G : 𝓖 ⥤ 𝓖') (i j : Fin (l + 1)) :
    chainHom (θ ⋙ V ⋙ G) i j = G.map (chainHom V (θ.obj i) (θ.obj j)) := by
  change Groupoid.inv (G.map (V.map _)) ≫ G.map (V.map _) = _
  rw [map_eq_chainHom V, map_eq_chainHom V,
    ← cancel_epi (G.map (chainHom V (θ.obj 0) (θ.obj i))), ← Category.assoc, Groupoid.comp_inv,
    Category.id_comp, ← G.map_comp, chainHom_comp]

end Chain

variable {C : Type u} [Category.{v} C] [Abelian C] {P : ObjectProperty C}

section RowDiagonal

variable {k : ℕ}

/-- The map of diagrams underlying a morphism in the groupoid of exact flags. -/
def coreMap {X Y : Core (SLevel P k)} (f : X ⟶ Y) : X.of.obj ⟶ Y.of.obj := f.iso.hom.hom

private lemma coreMap_comp {X Y Z : Core (SLevel P k)} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : Arrow (Fin (k + 1))) :
    (coreMap f).app a ≫ (coreMap g).app a = (coreMap (f ≫ g)).app a := rfl

private lemma coreMap_id (X : Core (SLevel P k)) (a : Arrow (Fin (k + 1))) :
    (coreMap (𝟙 X)).app a = 𝟙 _ := rfl

variable (V : Fin (k + 1) ⥤ Core (SLevel P k))

/-- For a chain `V` of isomorphisms between exact flags, the diagram on intervals whose value on an
interval is that of the member of the chain at its left end. -/
def rowDiagonal : Arrow (Fin (k + 1)) ⥤ C where
  obj a := (V.obj a.left).of.obj.obj a
  map {a b} f := (V.obj a.left).of.obj.map f ≫ (coreMap (V.map f.left)).app b
  map_id a := by
    have h : V.map (CommaMorphism.left (𝟙 a)) = 𝟙 _ := V.map_id a.left
    rw [h, coreMap_id, Category.comp_id, CategoryTheory.Functor.map_id]
  map_comp {a b c} f g := by
    have h : V.map (CommaMorphism.left (f ≫ g)) = V.map f.left ≫ V.map g.left :=
      V.map_comp f.left g.left
    rw [h, ← coreMap_comp, Functor.map_comp, Category.assoc, Category.assoc,
      ← (coreMap (V.map f.left)).naturality_assoc]

/-- The isomorphism from the diagram `rowDiagonal V` to each member of the chain `V` of isomorphisms
between exact flags. -/
def rowDiagonalIso (j : Fin (k + 1)) : rowDiagonal V ≅ (V.obj j).of.obj where
  hom :=
    { app := fun a => (coreMap (chainHom V a.left j)).app a
      naturality := fun a b f => by
        change (_ ≫ _) ≫ _ = _
        rw [Category.assoc, coreMap_comp, map_eq_chainHom, chainHom_comp]
        exact (coreMap (chainHom V a.left j)).naturality f }
  inv :=
    { app := fun a => (coreMap (chainHom V j a.left)).app a
      naturality := fun a b f => by
        change _ = _ ≫ _ ≫ _
        rw [← Category.assoc, ← (coreMap (chainHom V j a.left)).naturality, Category.assoc,
          coreMap_comp, map_eq_chainHom, chainHom_comp] }
  hom_inv_id := by
    ext a
    change _ ≫ _ = 𝟙 _
    rw [coreMap_comp, chainHom_comp, chainHom_self, coreMap_id]
    rfl
  inv_hom_id := by
    ext a
    change _ ≫ _ = 𝟙 _
    rw [coreMap_comp, chainHom_comp, chainHom_self, coreMap_id]

variable (hiso : ∀ {X Y : C}, (X ≅ Y) → P X → P Y)

/-- The exact flag `rowDiagonal V` for a chain `V` of isomorphisms between exact flags with objects
in a property `P` which is stable under isomorphisms. -/
def rowFlag : SLevel P k :=
  ⟨rowDiagonal V, (V.obj 0).of.property.of_iso hiso (rowDiagonalIso V 0).symm⟩

end RowDiagonal

variable (hiso : ∀ {X Y : C}, (X ≅ Y) → P X → P Y)

/-- The map from the diagonal of the S-construction to the simplicial set of exact flags, sending a
chain of isomorphisms between flags to the flag whose value on an interval is that of the member of
the chain at its left end. -/
def rowMap : diagonal P ⟶ flagObjects P where
  app k := ↾fun V => rowFlag (k := k.unop.len) V hiso
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    rfl

section Lift

variable {D : Type u} [Category.{v} D] [Abelian D] {Q : ObjectProperty D} (F : C ⥤ D)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (hF : ∀ x, P x → Q (F.obj x))

/-- The map from the diagonal of the S-construction for `P` to `chainLifts P Q F hF`, sending a
chain `V` of isomorphisms between flags to the flag `rowDiagonal V` with the images under `F` of the
members of `V`. -/
def chainToLift : diagonal P ⟶ chainLifts P Q F hF where
  app k := ↾fun V =>
    { flag := rowFlag (k := k.unop.len) V hiso
      obj := fun j => (mapLevel P Q F hF k.unop.len).core.obj (V.obj j)
      iso := fun j => CoreHom.mk ((mapLevel P Q F hF k.unop.len).mapIso
        (ObjectProperty.isoMk _ (rowDiagonalIso (k := k.unop.len) V j))) }
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun V => ?_
    refine ChainLift.ext_iso rfl (fun j => rfl) fun j => ?_
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Core.hom_ext (ObjectProperty.hom_ext _ ?_)
    ext a
    let V' : Fin (k.unop.len + 1) ⥤ Core (SLevel P k.unop.len) := V
    have h := chainHom_map V' (orderFunctor θ.unop.toOrderHom)
      (restrictFunctor P θ.unop.toOrderHom).core a.left j
    exact congrArg (fun f => F.map ((coreMap f).app a)) h

private lemma chainToLift_flag :
    chainToLift hiso F hF ≫ chainLiftsFlag P Q F hF = rowMap hiso := rfl

/-- Let `F` be an exact functor which sends the objects of `P` to objects of `Q`, where `P` is
stable under isomorphisms. The composite of `chainToLift` with `chainLiftsChain` is the map induced
by `F` between the diagonals of the S-constructions. -/
lemma chainToLift_chain :
    chainToLift hiso F hF ≫ chainLiftsChain P Q F hF = mapDiagonal P Q F hF := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun V => ?_)
  refine CategoryTheory.Functor.ext (fun j => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Core.hom_ext (ObjectProperty.hom_ext _ ?_)
  ext a
  let V' : Fin (k.unop.len + 1) ⥤ Core (SLevel P k.unop.len) := V
  have h : chainHom V' i a.left ≫ chainHom V' a.left j = V'.map f := by
    rw [chainHom_comp, map_eq_chainHom]
  exact (F.map_comp _ _).symm.trans (congrArg (fun f => F.map ((coreMap f).app a)) h)

end Lift

section Equivalence

private instance isIso_coreMap {k : ℕ} {X Y : Core (SLevel P k)} (f : X ⟶ Y) :
    IsIso (coreMap f) :=
  ((ObjectProperty.ι _).mapIso f.iso).isIso_hom

/-- The comparison of a flag with the left ends of a family of flags isomorphic to it. -/
private def liftToRow {k : SimplexCategory} (s : ChainLift P P (𝟭 C) (fun _ h => h) k) :
    s.flag.obj ⟶ rowDiagonal s.chain where
  app a := (coreMap (s.iso a.left)).app a
  naturality a b f := by
    have h : (coreMap (s.iso a.left)).app b ≫ (coreMap (s.chain.map f.left)).app b =
        (coreMap (s.iso b.left)).app b := by
      change (coreMap (s.iso a.left ≫ Groupoid.inv (s.iso a.left) ≫ s.iso b.left)).app b = _
      rw [← Category.assoc, Groupoid.comp_inv, Category.id_comp]
    change _ = _ ≫ _ ≫ _
    rw [← h, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) ((coreMap (s.iso a.left)).naturality f)

private instance isIso_liftToRow_app {k : SimplexCategory}
    (s : ChainLift P P (𝟭 C) (fun _ h => h) k) (a : Arrow (Fin (k.len + 1))) :
    IsIso ((liftToRow s).app a) :=
  inferInstanceAs (IsIso ((coreMap (s.iso a.left)).app a))

/-- The homotopy between the flag and the left ends of the family. -/
private def liftToRowHomotopy : chainLifts P P (𝟭 C) (fun _ h => h) ⊗ Δ[1] ⟶ flagObjects P where
  app k := ↾fun (x : ChainLift P P (𝟭 C) (fun _ h => h) k.unop × (Δ[1] : SSet).obj k) =>
    ⟨mix (liftToRow x.1) (fun a => (SSet.stdSimplex.objEquiv x.2).toOrderHom a.right)
      (fun f => (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone (leOfHom f.right)), by
      have := isIso_fromSource (liftToRow x.1)
        (fun a => (SSet.stdSimplex.objEquiv x.2).toOrderHom a.right)
        (fun f => (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone (leOfHom f.right))
        fun a _ => inferInstance
      exact x.1.flag.property.of_iso hiso (asIso (fromSource _ _ _))⟩
  naturality _ _ _ := rfl

include hiso in
/-- **The diagonal of the S-construction and the simplicial set of exact flags.** Let `P` be a
property of the objects of an abelian category which is stable under isomorphisms. The map from the
diagonal of the S-construction to the simplicial set of exact flags, sending a chain of isomorphisms
between flags to the flag whose value on an interval is that of the member of the chain at its left
end, realizes to a homotopy equivalence. -/
theorem realizationEquiv_rowMap : SSet.RealizationEquiv (rowMap hiso) := by
  let hP : ∀ x, P x → P ((𝟭 C).obj x) := fun _ h => h
  let Θ := liftToRowHomotopy hiso
  have h0 : SSet.ι₀ ≫ Θ = chainLiftsFlag P P (𝟭 C) hP := rfl
  have h1 : SSet.ι₁ ≫ Θ = chainLiftsChain P P (𝟭 C) hP ≫ rowMap hiso := rfl
  have h2 : SSet.RealizationEquiv (chainLiftsChain P P (𝟭 C) hP ≫ rowMap hiso) := by
    rw [← h1, ← SSet.RealizationEquiv.end_iff, h0]
    exact realizationEquiv_chainLiftsFlag P P (𝟭 C) hP
  have h3 : chainToLift hiso (𝟭 C) hP ≫ chainLiftsChain P P (𝟭 C) hP = 𝟙 _ :=
    chainToLift_chain hiso (𝟭 C) hP
  have h4 := SSet.RealizationEquiv.of_two_of_six (by rw [h3]; exact .of_isIso _) h2
  exact h4.of_comp_left h2

end Equivalence

end MathlibExt.AlgebraicGeometry.WaldhausenExactFlags
