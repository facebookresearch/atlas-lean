/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.LocalCoefficients
import all MathlibExt.AlgebraicTopology.SingularHomology.LocalCoefficients
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology

/-! # Relative singular homology with variable local coefficients -/

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite
open LocalCoefficientSystem.SingularChains
open scoped Simplicial

universe u

namespace LocalCoefficientSystem.Relative

/-- **A topological pair equipped with local coefficients.**

A space with a specified subspace and an abelian local system on the ambient space. The
system on the subspace is its restriction, not a second independent choice.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=122), §5.4,
Theorem 5.11,
printed pp. 105–106 (objects of the category of pairs with local coefficients). -/
public structure Pair where
  /-- Ambient space. -/
  space : TopCat.{u}
  /-- Distinguished subspace, with its induced topology. -/
  subspace : Set space
  /-- Abelian coefficient system on the ambient space. -/
  system : LocalCoefficientSystem.{u, u} space

/-- **Maps of pairs with covariant local coefficients.**

A continuous map of pairs is equipped with a homomorphism from each source fiber to the
fiber over its image. The homomorphisms commute with path transport; they need not be
isomorphisms, or even injective. The direction of this coefficient map is for homology.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=122), §5.4,
Definition
5.10 and Theorem 5.11, printed pp. 105–106. -/
public structure Hom (P Q : Pair.{u}) where
  /-- Continuous map of ambient spaces. -/
  base : P.space ⟶ Q.space
  /-- The distinguished source subspace maps into the distinguished target subspace. -/
  mapsTo : Set.MapsTo base P.subspace Q.subspace
  /-- Transport-compatible homomorphisms to the pullback of the target system. -/
  coeff : P.system ⟶ FundamentalGroupoid.map base.hom ⋙ Q.system

private theorem homeq {P Q : Pair.{u}} {f g : Hom P Q} (h : f.base = g.base)
    (hc : ∀ x, f.coeff.app x ≍ g.coeff.app x) : f = g := by
  cases f
  cases g
  cases h
  congr 1
  apply NatTrans.ext
  funext x
  exact eq_of_heq (hc x)

set_option backward.isDefEq.respectTransparency false in
/-- **Composition of maps of pairs with local coefficients.**

Composing two maps of pairs composes their underlying continuous maps and, at each point,
applies the first fiber homomorphism followed by the second at the image point. With the
identity maps these operations form the category on which local homology is covariant.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=122), §5.4,
Theorem 5.11, printed pp. 105–106, for the category and its morphisms. -/
public instance categoryPair : Category Pair.{u} where
  Hom := Hom
  id P :=
    { base := 𝟙 _
      mapsTo := Set.mapsTo_id _
      coeff :=
        { app := fun _ ↦ 𝟙 _
          naturality := fun {x y} p ↦ by
            rw [Category.comp_id, Category.id_comp]
            change P.system.map p = P.system.map (X := x) (Y := y) (p.map (ContinuousMap.id _))
            obtain ⟨r⟩ := p
            rfl } }
  comp {P Q R} f g :=
    { base := f.base ≫ g.base
      mapsTo := g.mapsTo.comp f.mapsTo
      coeff :=
        { app := fun x ↦ f.coeff.app x ≫ g.coeff.app ⟨f.base x.as⟩
          naturality := fun {x y} p ↦ by
            rw [f.coeff.naturality_assoc]
            have h := g.coeff.naturality ((FundamentalGroupoid.map f.base.hom).map p)
            change _ ≫ (Q.system.map _ ≫ _) = _
            erw [h]
            rw [Category.assoc]
            congr 1
            change _ ≫ R.system.map (X := ⟨g.base (f.base x.as)⟩) (Y := ⟨g.base (f.base y.as)⟩)
              ((p.map f.base.hom).map g.base.hom) = _
            rw [← Path.Homotopic.Quotient.map_comp]
            rfl } }
  id_comp f := by exact homeq rfl (fun x ↦ heq_of_eq (Category.id_comp (f.coeff.app x)))
  comp_id f := by exact homeq rfl (fun x ↦ heq_of_eq (Category.comp_id (f.coeff.app x)))
  assoc f g h := by
    exact homeq rfl fun x ↦ heq_of_eq
      (Category.assoc (f.coeff.app x) (g.coeff.app _) (h.coeff.app _))

private abbrev pull {X Y : TopCat.{u}} (f : X ⟶ Y) (M : LocalCoefficientSystem.{u, u} Y) :=
  FundamentalGroupoid.map f.hom ⋙ M

private abbrev v {X : TopCat.{u}} {n : SimplexCategoryᵒᵖ} (s : (TopCat.toSSet.obj X).obj n) :=
  X.toSSetObjEquiv n s (v₀ n)

private abbrev pushed {X Y : TopCat.{u}} (f : X ⟶ Y) {n : SimplexCategoryᵒᵖ}
    (s : (TopCat.toSSet.obj X).obj n) := (TopCat.toSSet.map f).app n s

section AbsoluteMap

variable {X Y : TopCat.{u}} {L : LocalCoefficientSystem.{u, u} X}
  {M : LocalCoefficientSystem.{u, u} Y} (f : X ⟶ Y) (a : L ⟶ pull f M)

private def level (n : SimplexCategoryᵒᵖ) : chains L n ⟶ chains M n :=
  Sigma.desc fun s ↦ a.app ⟨v s⟩ ≫ Sigma.ι (fibre M) (pushed f s)

set_option backward.isDefEq.respectTransparency false in
private def simplicialMap : simplicialChains L ⟶ simplicialChains M where
  app := level f a
  naturality := by
    intro n m k
    apply Sigma.hom_ext
    intro s
    simp only [simplicialChains, push, level, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc,
      Category.assoc]
    let p := (route (v₀ n) (induced k (v₀ m))).map (X.toSSetObjEquiv n s)
    have h := a.naturality (X := ⟨v s⟩) (Y := ⟨X.toSSetObjEquiv n s (induced k (v₀ m))⟩) p
    let t := (TopCat.toSSet.obj X).map k s
    change L.map p ≫ a.app ⟨v t⟩ ≫ Sigma.ι (fibre M) (pushed f t) = a.app ⟨v s⟩ ≫ _ ≫ _
    rw [← Category.assoc]
    erw [h]
    rw [Category.assoc]
    congr 1

private def chainMap : L.singularChainComplex ⟶ M.singularChainComplex :=
  (alternatingFaceMapComplex _).map (simplicialMap f a)

private lemma onSimplex (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    incl L n s ≫ (chainMap f a).f n = a.app ⟨v s⟩ ≫ incl M n (pushed f s) :=
  Sigma.ι_comp_desc _ _

end AbsoluteMap

set_option backward.isDefEq.respectTransparency false in
private def absolute : Pair.{u} ⥤ ChainComplex AddCommGrpCat.{u} ℕ where
  obj P := P.system.singularChainComplex
  map f := chainMap f.base f.coeff
  map_id P := by
    apply HomologicalComplex.hom_ext
    intro n
    apply Sigma.hom_ext
    intro s
    change incl P.system n s ≫ (chainMap _ _).f n = incl P.system n s ≫ 𝟙 _
    rw [onSimplex, Category.comp_id]
    apply Category.id_comp
  map_comp {P Q R} f g := by
    apply HomologicalComplex.hom_ext
    intro n
    apply Sigma.hom_ext
    intro s
    change incl P.system n s ≫ (chainMap _ _).f n =
      incl P.system n s ≫ (chainMap _ _).f n ≫ (chainMap _ _).f n
    rw [onSimplex, ← Category.assoc (incl P.system n s), onSimplex, Category.assoc, onSimplex]
    exact Category.assoc ..

private abbrev sub (P : Pair.{u}) := TopCat.of P.subspace

private abbrev inc (P : Pair.{u}) : sub P ⟶ P.space := (TopPair.ofSubset P.subspace).map

private abbrev restr {P Q : Pair.{u}} (f : Hom P Q) : sub P ⟶ sub Q :=
  TopCat.ofHom ⟨f.mapsTo.restrict f.base P.subspace Q.subspace,
    (f.base.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private def subpair (P : Pair.{u}) : Pair.{u} := ⟨sub P, Set.univ, pull (inc P) P.system⟩

private def onSub {P Q : Pair.{u}} (f : Hom P Q) : Hom (subpair P) (subpair Q) where
  base := restr f
  mapsTo := fun _ _ ↦ Set.mem_univ _
  coeff :=
    { app := fun x ↦ f.coeff.app ⟨x.as.val⟩
      naturality := fun {x y} p ↦ by
        obtain ⟨r⟩ := p
        exact f.coeff.naturality ((FundamentalGroupoid.map (inc P).hom).map
          (X := x) (Y := y) (.mk r)) }

private def restriction : Pair.{u} ⥤ Pair.{u} where
  obj := subpair
  map := onSub
  map_id _ := homeq rfl (fun _ ↦ HEq.rfl)
  map_comp _ _ := homeq rfl (fun _ ↦ HEq.rfl)

private def inclusion : restriction.{u} ⟶ 𝟭 _ where
  app P := { base := inc P, mapsTo := fun x _ ↦ x.property, coeff := 𝟙 _ }
  naturality := fun {_ _} f ↦ homeq rfl fun x ↦ heq_of_eq
    ((Category.comp_id (f.coeff.app ⟨x.as.val⟩)).trans (Category.id_comp _).symm)

private def pairArrow : Pair.{u} ⥤ Arrow Pair.{u} where
  obj P := Arrow.mk (inclusion.app P)
  map f := Arrow.homMk (restriction.map f) f (inclusion.naturality f)
  map_id P := Arrow.hom_ext _ _ (restriction.map_id P) rfl
  map_comp f g := Arrow.hom_ext _ _ (restriction.map_comp f g) rfl

private abbrev arrows := pairArrow.{u} ⋙ absolute.mapArrow

/-- **Relative singular chains with variable local coefficients.**

For a space with a distinguished subspace and an abelian local system, quotient the ambient
singular chain complex by chains of the subspace with restricted coefficients. Maps of pairs
and compatible fiber homomorphisms induce chain maps of these quotients, respecting identities
and composition.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=122), §5.4,
Theorem 5.11 and
its proof sketch, printed pp. 105–106. The functor on the first-vertex chain quotients is the
chain-level construction implementing the stated homology functor. -/
public def chainFunctor : Pair.{u} ⥤ ChainComplex AddCommGrpCat.{u} ℕ := arrows ⋙ coker _

/-- **Covariance of relative singular homology with local coefficients.**

For each natural degree, relative singular homology with abelian local coefficients is a
covariant functor of a pair together with its local system. A map of pairs acts using a map
from the source system to the pullback of the target system, not in the opposite direction.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=122), §5.4,
Theorem 5.11,
printed pp. 105–106. -/
@[expose] public def homologyFunctor (n : ℕ) : Pair.{u} ⥤ AddCommGrpCat.{u} :=
  chainFunctor ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- **The projection from absolute to relative local chains.**

For a pair with an abelian local system, the chain quotient sends each ambient singular chain
to its class modulo chains supported in the specified subspace.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=122), §5.4,
Theorem 5.11,
printed pp. 105–106, for relative homology; the projection on singular chains is derived here. -/
public def projection (P : Pair.{u}) : P.system.singularChainComplex ⟶ chainFunctor.obj P :=
  cokernel.π (arrows.obj P).hom

private lemma proj_natural {P Q : Pair.{u}} (f : P ⟶ Q) :
    projection P ≫ chainFunctor.map f = absolute.map f ≫ projection Q := cokernel.π_desc ..

/-- **A simplex with a first-vertex coefficient in relative chains.**

A coefficient at the initial vertex of a singular simplex gives the relative chain supported
on that simplex. This is an additive map from its fiber, not a promise of injectivity: simplices
in the distinguished subspace give zero.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=123), §5.4,
proof sketch of
Theorem 5.11, printed p. 106; the relative generator inclusion is derived here. -/
public def simplex (P : Pair.{u}) (n : ℕ) (s : (TopCat.toSSet.obj P.space) _⦋n⦌) :
    P.system.obj ⟨vertexValue P.space s 0⟩ ⟶ (chainFunctor.obj P).X n :=
  incl P.system n s ≫ (projection P).f n

set_option backward.isDefEq.respectTransparency false in
/-- **Pushforward of a simplex with a local coefficient.**

A map of pairs sends a relative singular simplex to its composite with the map of spaces. Its
coefficient is sent by the specified fiber homomorphism at the original first vertex.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=123), §5.4,
proof sketch of
Theorem 5.11, printed p. 106, for the first-vertex formula. -/
public theorem simplex_map {P Q : Pair.{u}} (f : P ⟶ Q) (n : ℕ)
    (s : (TopCat.toSSet.obj P.space) _⦋n⦌) :
    simplex P n s ≫ (chainFunctor.map f).f n =
      f.coeff.app ⟨vertexValue P.space s 0⟩ ≫ simplex Q n ((TopCat.toSSet.map f.base).app _ s) := by
  have h : (projection P).f n ≫ (chainFunctor.map f).f n = (absolute.map f).f n ≫
      (projection Q).f n := congrArg (fun k ↦ HomologicalComplex.Hom.f k n) (proj_natural f)
  change (_ ≫ (projection P).f n) ≫ _ = _ ≫ _ ≫ _
  rw [Category.assoc, h, ← Category.assoc]
  exact (congrArg (· ≫ (projection Q).f n) (onSimplex f.base f.coeff n s)).trans (Category.assoc ..)

set_option backward.isDefEq.respectTransparency false in
/-- **A simplex in the subspace vanishes in relative local chains.**

A singular simplex taking values in the distinguished subspace represents the zero relative
chain for every coefficient in its first-vertex fiber. No condition on the transport is needed.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=122), §5.4,
Theorem 5.11,
printed pp. 105–106; this vanishing is derived from the relative quotient. -/
public theorem simplex_subspace (P : Pair.{u}) (n : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of P.subspace)) _⦋n⦌) :
    simplex P n ((TopCat.toSSet.map (TopPair.ofSubset P.subspace).map).app _ s) = 0 := by
  let i := (arrows.obj P).hom
  have h : i.f n ≫ (projection P).f n = 0 :=
    congrArg (fun k ↦ HomologicalComplex.Hom.f k n) (cokernel.condition i)
  have hs : incl (subpair P).system n s ≫ i.f n = incl P.system n (pushed (inc P) s) :=
    (onSimplex (inc P) (𝟙 _) n s).trans (Category.id_comp _)
  change incl P.system n (pushed (inc P) s) ≫ (projection P).f n = _
  rw [← hs, Category.assoc, h, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- **Maps out of relative local chains in one degree.**

Specify an additive map from each simplex's first-vertex fiber to an abelian group. These
maps extend uniquely over relative chains of that degree exactly when they vanish on every
simplex from the distinguished subspace. No compatibility between different degrees is asserted.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=123), §5.4,
proof sketch of Theorem 5.11, printed p. 106, for the simplex summands. The universal property
of the relative chain quotient in one degree is derived here. -/
public theorem existsUnique_desc_iff (P : Pair.{u}) (n : ℕ) {B : AddCommGrpCat.{u}}
    (φ : ∀ s : (TopCat.toSSet.obj P.space) _⦋n⦌, P.system.obj ⟨vertexValue P.space s 0⟩ ⟶ B) :
    (∃! g : (chainFunctor.obj P).X n ⟶ B, ∀ s, simplex P n s ≫ g = φ s) ↔
      ∀ t : (TopCat.toSSet.obj (TopCat.of P.subspace)) _⦋n⦌,
        φ ((TopCat.toSSet.map (TopPair.ofSubset P.subspace).map).app _ t) = 0 := by
  constructor
  · rintro ⟨g, hg, _⟩ t
    rw [← hg, simplex_subspace, zero_comp]
  · intro h
    let i := (arrows.obj P).hom
    let E := HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.down ℕ) n
    let d : P.system.singularChainComplex.X n ⟶ B := Sigma.desc φ
    have hd : E.map i ≫ d = 0 := by
      apply Sigma.hom_ext
      intro t
      change incl (subpair P).system n t ≫ i.f n ≫ d = _
      rw [← Category.assoc]
      have ht := (onSimplex (M := P.system) (inc P) (𝟙 _) n t).trans (Category.id_comp _)
      change incl (subpair P).system n t ≫ i.f n = incl P.system n (pushed (inc P) t) at ht
      rw [ht, Sigma.ι_comp_desc, comp_zero]
      exact h t
    let g := (PreservesCokernel.iso E i).hom ≫ cokernel.desc (E.map i) d hd
    have fac : (projection P).f n ≫ g = d := by
      change E.map (cokernel.π i) ≫ (PreservesCokernel.iso E i).hom ≫ _ = _
      rw [PreservesCokernel.π_iso_hom_assoc, cokernel.π_desc]
    refine ⟨g, fun s ↦ ?_, fun k hk ↦ ?_⟩
    · change (incl P.system n s ≫ (projection P).f n) ≫ g = _
      rw [Category.assoc, fac, Sigma.ι_comp_desc]
    · apply (cancel_epi (E.map (cokernel.π i))).mp
      change (projection P).f n ≫ k = (projection P).f n ≫ g
      rw [fac]
      apply Sigma.hom_ext
      intro s
      change incl P.system n s ≫ (projection P).f n ≫ k = _
      rw [← Category.assoc, Sigma.ι_comp_desc]
      exact hk s

/-- **An empty subspace recovers the absolute local chain complex.**

If the distinguished subspace of a pair is empty, projection from the ambient singular chain
complex with local coefficients to the relative complex is an isomorphism, in every degree.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=122), §5.4,
Theorem 5.11,
printed pp. 105–106, allows the empty subspace. The chain isomorphism is derived here. -/
public theorem isIso_projection_of_isEmpty (P : Pair.{u}) [IsEmpty P.subspace] :
    IsIso (projection P) := by
  apply cokernel.π_of_zero (f := (arrows.obj P).hom)
  apply HomologicalComplex.hom_ext
  intro n
  apply Sigma.hom_ext
  intro s
  exact isEmptyElim ((sub P).toSSetObjEquiv (op ⦋n⦌) s (v₀ _))

private abbrev constantP {X : TopCat.{u}} (S : Set X) (A : AddCommGrpCat.{u}) : Pair.{u} :=
  ⟨X, S, LocalCoefficientSystem.constant A⟩

private def constantArrow {X : TopCat.{u}} (S : Set X) (A : AddCommGrpCat.{u}) :
    arrows.obj (constantP S A) ≅ (singularPairChainArrowFunctor _ A).obj (TopPair.ofSubset S) :=
  Arrow.isoMk (LocalCoefficientSystem.singularChainComplexConstantIso (X := TopCat.of S) A)
    (LocalCoefficientSystem.singularChainComplexConstantIso (X := X) A)

/-- **Constant local coefficients recover ordinary relative chains.**

For a space and a subspace, the relative singular chain complex of the constant system with
fiber an abelian group is isomorphic to the ordinary relative complex with that group of
coefficients. The comparison uses the absolute constant-system comparison on both spaces.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=122), §5.4,
Theorem 5.11,
printed pp. 105–106, for the relative local-coefficient functor. Its compatibility with the
ordinary relative chain complex is derived here. -/
public def constantChainIso {X : TopCat.{u}} (S : Set X) (A : AddCommGrpCat.{u}) :
    chainFunctor.obj ⟨X, S, LocalCoefficientSystem.constant A⟩ ≅
      (relativeSingularChainFunctor _ A).obj (TopPair.ofSubset S) :=
  (coker _).mapIso (constantArrow S A)

end LocalCoefficientSystem.Relative
