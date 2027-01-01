/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import MathlibExt.AlgebraicGeometry.Group.IrreducibleComponentIdentity
import MathlibExt.AlgebraicGeometry.IrreducibleComponentAlgebraicClosure
import MathlibExt.AlgebraicGeometry.IrreducibleComponentsStalk
import MathlibExt.RingTheory.Ideal.MinimalPrimeFlat

/-!
# The irreducible component through the identity of a group scheme over a field

* `AlgebraicGeometry.existsUnique_minimalPrimes_stalk_and_irreducibleComponent_unit`: for a
  group scheme `G` over a field `k`, every local ring of `G` has a unique minimal prime, exactly
  one irreducible component `Z` of `G` passes through the identity `e`, and `Z` is
  geometrically irreducible over `k`.

Over an algebraic closure `k̄`, exactly one irreducible component of `G_k̄` passes through its
identity (`existsUnique_mem_irreducibleComponents_unit_mem`), which is the only point over `e`;
`existsUnique_mem_irreducibleComponents_of_isAlgClosed_pullback` then gives the statements on `Z`.
For a point `g`, base change to `κ(g)` gives a rational point `g'` over `g`. Right translation by
`g'` is an automorphism carrying the identity of `G_κ(g)` to `g'`, so the local ring at `g'` has a
unique minimal prime, by the statement on components for `G_κ(g)` and
`Scheme.exists_equiv_minimalPrimes_stalk_and_existsUnique_iff`. Flat local homomorphisms carry this
down (`existsUnique_mem_minimalPrimes_of_flat_of_isLocalHom`), to the local ring at `g`.

Reference: the Stacks project, Groupoid Schemes, Lemma 39.7.4 (Tag 047M).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj CartesianMonoidalCategory

universe u

namespace AlgebraicGeometry

-- Right translation by a point `x` sends the identity to `x`.
private theorem unit_comp_mulRight_hom {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A : C} [GrpObj A] (x : 𝟙_ C ⟶ A) : η[A] ≫ (GrpObj.mulRight x).hom = x := by
  rw [GrpObj.mulRight_hom, ← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc,
    toUnit_unique (η[A] ≫ toUnit A) (𝟙 _), Category.id_comp]
  have h : η[A] = toUnit (𝟙_ C) ≫ η[A] := by
    rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  rw [h, lift_comp_one_left]

-- The identity of a base change `G ×_k S` of a monoid scheme over a ring `k` lies over the
-- identity of `G`.
private theorem unit_left_comp_pullback_fst {k : Type u} [CommRing k] {G S : Scheme.{u}}
    (f : G ⟶ Spec (CommRingCat.of k)) (g : S ⟶ Spec (CommRingCat.of k)) [MonObj (Over.mk f)] :
    letI := Over.monObjMkPullbackSnd (f := f) (g := g)
    η[Over.mk (pullback.snd f g)].left ≫ pullback.fst f g = g ≫ η[Over.mk f].left := by
  let _ := Over.monObjMkPullbackSnd (f := f) (g := g)
  have h1 : η[Over.mk (pullback.snd f g)] = Functor.LaxMonoidal.ε (Over.pullback g) ≫
      (Over.pullback g).map η[Over.mk f] := rfl
  have hw := Over.w (Functor.LaxMonoidal.ε (Over.pullback g))
  have key : ((Over.pullback g).map η[Over.mk f]).left ≫ pullback.fst f g =
      pullback.fst (𝟙_ (Over (Spec (CommRingCat.of k)))).hom g ≫ η[Over.mk f].left := by
    simp
  rw [h1, Over.comp_left, Category.assoc, key, ← Category.assoc]
  have hc : pullback.fst (𝟙_ (Over (Spec (CommRingCat.of k)))).hom g =
      pullback.snd (𝟙_ (Over (Spec (CommRingCat.of k)))).hom g ≫ g := by
    rw [← pullback.condition]; rfl
  rw [hc, ← Category.assoc]
  congr 1
  have hw' : (Functor.LaxMonoidal.ε (Over.pullback g)).left ≫
      pullback.snd (𝟙_ (Over (Spec (CommRingCat.of k)))).hom g = 𝟙 S := hw
  rw [hw']
  exact Category.id_comp g

-- Over a `k`-point `s` of `X` (`k` any ring), the base change `X ×_k Spec K` has exactly one point.
private theorem eq_of_pullback_fst_mem_range {k K : Type u} [CommRing k] [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
    (s : Spec (CommRingCat.of k) ⟶ X) (hs : s ≫ f = 𝟙 _) {x y : ↥(pullback f g)}
    (hx : pullback.fst f g x ∈ Set.range s) (hy : pullback.fst f g y ∈ Set.range s) : x = y := by
  let E : pullback s (pullback.fst f g) ≅ Spec (CommRingCat.of K) :=
    pullbackRightPullbackFstIso f g s ≪≫ pullback.congrHom hs rfl ≪≫
      asIso (pullback.snd (𝟙 _) g)
  have : Subsingleton ↥(pullback s (pullback.fst f g)) :=
    E.hom.homeomorph.injective.subsingleton
  rw [← Set.mem_preimage, ← Scheme.Pullback.range_snd] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [Subsingleton.elim a b]

-- A morphism that is flat at `x` (its stalk map at `x` is flat) carries the uniqueness of the
-- minimal prime of the stalk at `x` down to the image point.
private theorem existsUnique_minimalPrimes_stalk_of_flat {X Y : Scheme.{u}} (φ : X ⟶ Y)
    (x : X) (hφ : (φ.stalkMap x).hom.Flat) (h : ∃! q, q ∈ minimalPrimes (X.presheaf.stalk x)) :
    ∃! p, p ∈ minimalPrimes (Y.presheaf.stalk (φ x)) := by
  let _ := (φ.stalkMap x).hom.toAlgebra
  have : Module.Flat _ _ := hφ
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (φ x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (φ.stalkMap x).hom)
  exact existsUnique_mem_minimalPrimes_of_flat_of_isLocalHom h

-- Parts (2) and (3) for a group scheme over any field.
private theorem existsUnique_mem_irreducibleComponents_unit_mem_of_field {k : Type u} [Field k]
    {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k)) [GrpObj (Over.mk f)] :
    (∃! Z : Set G, Z ∈ irreducibleComponents G ∧
      η[Over.mk f].left (IsLocalRing.closedPoint k) ∈ Z) ∧
    ∀ (Z : Set G) (hZ : Z ∈ irreducibleComponents G),
      η[Over.mk f].left (IsLocalRing.closedPoint k) ∈ Z →
      GeometricallyIrreducible ((Scheme.IdealSheafData.vanishingIdeal
        ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subschemeι ≫ f) := by
  set e := η[Over.mk f].left (IsLocalRing.closedPoint k)
  let K := AlgebraicClosure k
  let gK := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let _ := Over.grpObjMkPullbackSnd (f := f) (g := gK)
  obtain ⟨W, ⟨hW, heW⟩, hu⟩ := existsUnique_mem_irreducibleComponents_unit_mem
    (pullback.snd f gK)
  set eK := η[Over.mk (pullback.snd f gK)].left (IsLocalRing.closedPoint K)
  have hpe : pullback.fst f gK eK = e := by
    have h : η[Over.mk (pullback.snd f gK)].left ≫ pullback.fst f gK = gK ≫ η[Over.mk f].left :=
      unit_left_comp_pullback_fst f gK
    change (η[Over.mk (pullback.snd f gK)].left ≫ pullback.fst f gK)
      (IsLocalRing.closedPoint K) = e
    rw [h]
    exact congrArg η[Over.mk f].left.base
      (Subsingleton.elim (α := ↥(Spec (CommRingCat.of k))) _ _)
  have hs : η[Over.mk f].left ≫ f = 𝟙 _ := Over.w η[Over.mk f]
  have hfib : ∀ x, pullback.fst f gK x = e → x = eK := fun x hx =>
    eq_of_pullback_fst_mem_range f gK _ hs (hx ▸ ⟨_, rfl⟩) (hpe ▸ ⟨_, rfl⟩)
  have h : ∃! W : Set ↥(pullback f gK), W ∈ irreducibleComponents _ ∧
      ∃ x ∈ W, pullback.fst f gK x = e :=
    ⟨W, ⟨hW, eK, heW, hpe⟩, fun W' ⟨hW', x, hx, hxe⟩ => hu W' ⟨hW', hfib x hxe ▸ hx⟩⟩
  have H := existsUnique_mem_irreducibleComponents_of_isAlgClosed_pullback (K := K) f e h
  exact ⟨H.1, fun Z hZ heZ => (H.2 Z hZ heZ).2⟩

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
  [GrpObj (Over.mk f)]

/-- **Irreducible component through the identity.** Let `G` be a group scheme over a field `k`,
with structure morphism `f` and identity point `e`. Then every local ring `𝒪_{G,g}` of `G` has a
unique minimal prime ideal, exactly one irreducible component `Z` of `G` passes through `e`, and
this component, with its reduced induced closed subscheme structure, is geometrically irreducible
over `k`. -/
theorem existsUnique_minimalPrimes_stalk_and_irreducibleComponent_unit :
    (∀ g : G, ∃! p, p ∈ minimalPrimes (G.presheaf.stalk g)) ∧
    (∃! Z : Set G, Z ∈ irreducibleComponents G ∧
      η[Over.mk f].left (IsLocalRing.closedPoint k) ∈ Z) ∧
    ∀ (Z : Set G) (hZ : Z ∈ irreducibleComponents G),
      η[Over.mk f].left (IsLocalRing.closedPoint k) ∈ Z →
      GeometricallyIrreducible ((Scheme.IdealSheafData.vanishingIdeal
        ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subschemeι ≫ f) := by
  refine ⟨fun g₀ => ?_, existsUnique_mem_irreducibleComponents_unit_mem_of_field f⟩
  -- base change to the residue field at `g₀`, which has a rational point `g'` over `g₀`
  let κ := G.residueField g₀
  let u : Spec (CommRingCat.of κ) ⟶ Spec (CommRingCat.of k) := G.fromSpecResidueField g₀ ≫ f
  let _ := Over.grpObjMkPullbackSnd (f := f) (g := u)
  let x' : 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ Over.mk (pullback.snd f u) :=
    Over.homMk (pullback.lift (G.fromSpecResidueField g₀) (𝟙 _) (by simp [u])) (by simp)
  let T := GrpObj.mulRight x'
  set eK := η[Over.mk (pullback.snd f u)].left (IsLocalRing.closedPoint κ)
  have hT : T.hom.left eK = x'.left (IsLocalRing.closedPoint κ) := by
    have h := congrArg Over.Hom.left (unit_comp_mulRight_hom x')
    rw [Over.comp_left] at h
    rw [← h]
    rfl
  have hg' : pullback.fst f u (x'.left (IsLocalRing.closedPoint κ)) = g₀ := by
    have h : x'.left ≫ pullback.fst f u = G.fromSpecResidueField g₀ := by
      simp [x']
    change (x'.left ≫ pullback.fst f u) (IsLocalRing.closedPoint κ) = g₀
    rw [h]
    exact Scheme.fromSpecResidueField_apply g₀ _
  have h₁ := ((Scheme.exists_equiv_minimalPrimes_stalk_and_existsUnique_iff _ eK).2).1
    (existsUnique_mem_irreducibleComponents_unit_mem_of_field (pullback.snd f u)).1
  have : IsIso T.hom.left := inferInstance
  have h₂ := existsUnique_minimalPrimes_stalk_of_flat T.hom.left eK (Flat.stalkMap _ _) h₁
  rw [hT] at h₂
  have h₃ := existsUnique_minimalPrimes_stalk_of_flat (pullback.fst f u) _ (Flat.stalkMap _ _) h₂
  rwa [hg'] at h₃

end AlgebraicGeometry
