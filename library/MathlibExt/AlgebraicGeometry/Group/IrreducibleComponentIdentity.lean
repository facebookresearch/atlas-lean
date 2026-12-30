/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import MathlibExt.AlgebraicGeometry.GeometricallyIrreducible

/-!
# The irreducible component through the identity over an algebraically closed field

* `AlgebraicGeometry.existsUnique_mem_irreducibleComponents_unit_mem`: a monoid scheme `G` over an
  algebraically closed field, in particular a group scheme, has exactly one irreducible component
  through its identity point.

For irreducible components `Z₁` and `Z₂` through the identity `e`, the points of `G ×_K G` over
`Z₁` and `Z₂` form an irreducible set, the image of the product of the reduced closed subschemes on
`Z₁` and `Z₂`, which is irreducible as `Z₂` is geometrically irreducible. Its image under the
multiplication is irreducible and contains `Z₁` and `Z₂`, through the unit sections
`x ↦ (x, e)` and `x ↦ (e, x)`; so `Z₁` and `Z₂` are the irreducible component containing it.

Reference: the Stacks project, Groupoid Schemes, Lemma 39.7.4 (Tag 047M), the case of an
algebraically closed field in its proof. Stacks states it for group schemes; the argument uses only
the unit and the multiplication, so it is proved here for monoid schemes, with group schemes as a
special case.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

-- An inducing map (for example a closed immersion) with irreducible image has irreducible source.
private theorem irreducibleSpace_of_isEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X → Y} (he : Topology.IsInducing e)
    (h : IsIrreducible (Set.range e)) : IrreducibleSpace X := by
  obtain ⟨⟨_, x, rfl⟩, hpre⟩ := h
  suffices hX : IsPreirreducible (Set.univ : Set X) from
    { isPreirreducible_univ := hX, toNonempty := ⟨x⟩ }
  rintro u v hu hv ⟨a, -, ha⟩ ⟨b, -, hb⟩
  obtain ⟨u', hu', rfl⟩ := he.isOpen_iff.1 hu
  obtain ⟨v', hv', rfl⟩ := he.isOpen_iff.1 hv
  obtain ⟨_, ⟨y, rfl⟩, hyu, hyv⟩ :=
    hpre u' v' hu' hv' ⟨e a, ⟨a, rfl⟩, ha⟩ ⟨e b, ⟨b, rfl⟩, hb⟩
  exact ⟨y, trivial, hyu, hyv⟩

-- Over an algebraically closed field `K`, for irreducible closed subsets `Z₁ ⊆ X` and `Z₂ ⊆ Y`
-- of `K`-schemes, the points of `X ×_K Y` lying over `Z₁` and `Z₂` form an irreducible set.
private theorem isIrreducible_preimage_inter_preimage {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ Spec (CommRingCat.of K))
    {Z₁ : Set X} {Z₂ : Set Y} (h₁ : IsIrreducible Z₁) (h₂ : IsIrreducible Z₂)
    (c₁ : IsClosed Z₁) (c₂ : IsClosed Z₂) :
    IsIrreducible (pullback.fst f g ⁻¹' Z₁ ∩ pullback.snd f g ⁻¹' Z₂) := by
  let I₁ := Scheme.IdealSheafData.vanishingIdeal ⟨Z₁, c₁⟩
  let I₂ := Scheme.IdealSheafData.vanishingIdeal ⟨Z₂, c₂⟩
  have r₁ : Set.range I₁.subschemeι = Z₁ := I₁.range_subschemeι
  have r₂ : Set.range I₂.subschemeι = Z₂ := I₂.range_subschemeι
  have : IrreducibleSpace I₁.subscheme :=
    irreducibleSpace_of_isEmbedding I₁.subschemeι.isClosedEmbedding.isEmbedding.isInducing
      (r₁ ▸ h₁)
  have : IrreducibleSpace I₂.subscheme :=
    irreducibleSpace_of_isEmbedding I₂.subschemeι.isClosedEmbedding.isEmbedding.isInducing
      (r₂ ▸ h₂)
  have : GeometricallyIrreducible (I₂.subschemeι ≫ g) :=
    GeometricallyIrreducible.of_irreducibleSpace_of_isAlgClosed _
  have hmap := Scheme.Pullback.range_map (I₁.subschemeι ≫ f) (I₂.subschemeι ≫ g) f g
    I₁.subschemeι I₂.subschemeι (𝟙 _) (by simp) (by simp)
  rw [r₁, r₂] at hmap
  rw [← hmap, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ (Scheme.Hom.continuous _).continuousOn

variable {K : Type u} [Field K] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of K))
  [MonObj (Over.mk f)]

/-- **Irreducible component through the identity over an algebraically closed field.** Let `G` be
a monoid scheme over an algebraically closed field `K`, with structure morphism `f` and identity
point `e`. Then exactly one irreducible component of `G` passes through `e`. A group scheme over
`K` is a special case. -/
theorem existsUnique_mem_irreducibleComponents_unit_mem [IsAlgClosed K] :
    ∃! Z : Set G, Z ∈ irreducibleComponents G ∧
      η[Over.mk f].left (IsLocalRing.closedPoint K) ∈ Z := by
  set e := η[Over.mk f].left (IsLocalRing.closedPoint K)
  obtain ⟨Z₀, hZ₀, he₀⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {e}
    isIrreducible_singleton
  refine ⟨Z₀, ⟨hZ₀, he₀ rfl⟩, fun Z₁ ⟨hZ₁, he₁⟩ => ?_⟩
  -- the right and left unit sections `x ↦ (x, e)` and `x ↦ (e, x)` of `G ⟶ G ×_K G`
  let σ : G ⟶ pullback f f := (ρ_ (Over.mk f)).inv.left ≫ (Over.mk f ◁ η[Over.mk f]).left
  let τ : G ⟶ pullback f f := (λ_ (Over.mk f)).inv.left ≫ (η[Over.mk f] ▷ Over.mk f).left
  let m : pullback f f ⟶ G := μ[Over.mk f].left
  have hσm : σ ≫ m = 𝟙 G := by
    simp only [σ, m, Category.assoc]
    rw [← Over.comp_left, ← Over.comp_left, MonObj.mul_one]
    simp
  have hτm : τ ≫ m = 𝟙 G := by
    simp only [τ, m, Category.assoc]
    rw [← Over.comp_left, ← Over.comp_left, MonObj.one_mul]
    simp
  have hσ₁ : σ ≫ pullback.fst f f = 𝟙 G := by
    simp only [σ, Category.assoc]
    rw [Over.whiskerLeft_left]
    simp only [Over.mk_left, Over.mk_hom, limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app,
      Category.comp_id]
    change Over.Hom.left (ρ_ (Over.mk f)).inv ≫ pullback.fst (Over.mk f).hom (𝟙 _) = 𝟙 G
    rw [← Over.rightUnitor_hom_left, ← Over.comp_left, Iso.inv_hom_id]
    rfl
  have hτ₂ : τ ≫ pullback.snd f f = 𝟙 G := by
    simp only [τ, Category.assoc]
    rw [Over.whiskerRight_left]
    simp only [Over.mk_left, Over.mk_hom, limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app,
      Category.comp_id]
    have hl := Over.leftUnitor_hom_left (Over.mk f)
    simp only [Over.mk_hom] at hl
    rw [← hl, ← Over.comp_left, Iso.inv_hom_id]
    rfl
  have hσ₂ : ∀ x, pullback.snd f f (σ x) = e := fun x => by
    have : σ ≫ pullback.snd f f = ((ρ_ (Over.mk f)).inv.left ≫ pullback.snd _ _) ≫
        η[Over.mk f].left := by
      simp only [σ, Category.assoc]
      rw [Over.whiskerLeft_left]
      simp
    rw [← Scheme.Hom.comp_apply, this, Scheme.Hom.comp_apply]
    exact congrArg _ (Subsingleton.elim (α := ↥(Spec (CommRingCat.of K))) _ _)
  have hτ₁ : ∀ x, pullback.fst f f (τ x) = e := fun x => by
    have : τ ≫ pullback.fst f f = ((λ_ (Over.mk f)).inv.left ≫ pullback.fst _ _) ≫
        η[Over.mk f].left := by
      simp only [τ, Category.assoc]
      rw [Over.whiskerRight_left]
      simp
    rw [← Scheme.Hom.comp_apply, this, Scheme.Hom.comp_apply]
    exact congrArg _ (Subsingleton.elim (α := ↥(Spec (CommRingCat.of K))) _ _)
  -- the image under multiplication of the points over `Z₀` and `Z₁` contains both
  set P := pullback.fst f f ⁻¹' Z₀ ∩ pullback.snd f f ⁻¹' Z₁
  have hP : IsIrreducible (m '' P) :=
    (isIrreducible_preimage_inter_preimage f f hZ₀.1 hZ₁.1
      (isClosed_of_mem_irreducibleComponents _ hZ₀)
      (isClosed_of_mem_irreducibleComponents _ hZ₁)).image _ (Scheme.Hom.continuous _).continuousOn
  have h₀ : Z₀ ⊆ m '' P := fun x hx => by
    refine ⟨σ x, ⟨?_, ?_⟩, ?_⟩
    · change pullback.fst f f (σ x) ∈ Z₀
      rw [← Scheme.Hom.comp_apply, hσ₁]
      exact hx
    · change pullback.snd f f (σ x) ∈ Z₁
      rw [hσ₂]
      exact he₁
    · rw [← Scheme.Hom.comp_apply, hσm]
      rfl
  have h₁ : Z₁ ⊆ m '' P := fun x hx => by
    refine ⟨τ x, ⟨?_, ?_⟩, ?_⟩
    · change pullback.fst f f (τ x) ∈ Z₀
      rw [hτ₁]
      exact he₀ rfl
    · change pullback.snd f f (τ x) ∈ Z₁
      rw [← Scheme.Hom.comp_apply, hτ₂]
      exact hx
    · rw [← Scheme.Hom.comp_apply, hτm]
      rfl
  obtain ⟨Z, hZ, hPZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hP
  have e₀ : Z₀ = Z := le_antisymm (h₀.trans hPZ) (hZ₀.2 hZ.1 (h₀.trans hPZ))
  have e₁ : Z₁ = Z := le_antisymm (h₁.trans hPZ) (hZ₁.2 hZ.1 (h₁.trans hPZ))
  rw [e₀, e₁]

end AlgebraicGeometry
