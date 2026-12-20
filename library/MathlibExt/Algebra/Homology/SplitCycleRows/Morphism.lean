/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRows.Projectors

/-!
# Morphisms preserving specified split-cycle data

The maps on boundaries, cycles and homology representatives commute with
the two chosen splittings. Their induced projector and homology equations
are consequences of these structural squares. The complex map may be noninvertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.SplitCycleRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {e : ι ≃ ι}
  {K L T : HomologicalComplex C c}

/-- Structural maps of the two adjacent chosen splittings over an actual complex map. -/
structure Morphism (R : SplitCycleRows K e) (S : SplitCycleRows L e) (f : K ⟶ L) where
  /-- The map on the given boundary objects. -/
  Bmap : ∀ i, R.B i ⟶ S.B i
  /-- The map on the given cycle objects. -/
  Zmap : ∀ i, R.Z i ⟶ S.Z i
  /-- The map on the given homology representative objects. -/
  Hmap : ∀ i, R.H i ⟶ S.H i
  /-- The incoming boundary inclusion square. -/
  b_naturality : ∀ i, R.b i ≫ Zmap i = Bmap i ≫ S.b i
  /-- The cycle-to-homology projection square. -/
  p_naturality : ∀ i, R.p i ≫ Hmap i = Zmap i ≫ S.p i
  /-- The original cycle inclusion square. -/
  z_naturality : ∀ i, R.z i ≫ f.f i = Zmap i ≫ S.z i
  /-- The outgoing boundary projection square. -/
  d_naturality : ∀ i, R.d i ≫ Bmap (e i) = f.f i ≫ S.d i
  /-- Compatibility with the first splitting retraction. -/
  r₁_naturality : ∀ i, (R.splitting₁ i).r ≫ Bmap i = Zmap i ≫ (S.splitting₁ i).r
  /-- Compatibility with the first splitting section. -/
  s₁_naturality : ∀ i, (R.splitting₁ i).s ≫ Zmap i = Hmap i ≫ (S.splitting₁ i).s
  /-- Compatibility with the second splitting retraction. -/
  r₂_naturality : ∀ i, (R.splitting₂ i).r ≫ Zmap i = f.f i ≫ (S.splitting₂ i).r
  /-- Compatibility with the second splitting section. -/
  s₂_naturality : ∀ i, (R.splitting₂ i).s ≫ f.f i = Bmap (e i) ≫ (S.splitting₂ i).s

attribute [reassoc] Morphism.b_naturality Morphism.p_naturality Morphism.z_naturality
  Morphism.d_naturality Morphism.r₁_naturality Morphism.s₁_naturality
  Morphism.r₂_naturality Morphism.s₂_naturality

namespace Morphism

variable {R : SplitCycleRows K e} {S : SplitCycleRows L e} {U : SplitCycleRows T e}
  {f : K ⟶ L} {g : L ⟶ T}

/-- The identity preserves all chosen split-cycle maps. -/
def id (R : SplitCycleRows K e) : Morphism R R (𝟙 K) where
  Bmap i := 𝟙 (R.B i)
  Zmap i := 𝟙 (R.Z i)
  Hmap i := 𝟙 (R.H i)
  b_naturality i := by simp
  p_naturality i := by simp
  z_naturality i := by simp
  d_naturality i := by simp
  r₁_naturality i := by simp
  s₁_naturality i := by simp
  r₂_naturality i := by simp
  s₂_naturality i := by simp

/-- Compose structural split-cycle morphisms over the native composite complex map. -/
def comp (m : Morphism R S f) (n : Morphism S U g) : Morphism R U (f ≫ g) where
  Bmap i := m.Bmap i ≫ n.Bmap i
  Zmap i := m.Zmap i ≫ n.Zmap i
  Hmap i := m.Hmap i ≫ n.Hmap i
  b_naturality i := by
    simp only [Category.assoc, m.b_naturality_assoc, n.b_naturality]
  p_naturality i := by
    simp only [Category.assoc, m.p_naturality_assoc, n.p_naturality]
  z_naturality i := by
    simp only [HomologicalComplex.comp_f, Category.assoc,
      m.z_naturality_assoc, n.z_naturality]
  d_naturality i := by
    simp only [HomologicalComplex.comp_f, Category.assoc,
      m.d_naturality_assoc, n.d_naturality]
  r₁_naturality i := by
    simp only [Category.assoc, m.r₁_naturality_assoc, n.r₁_naturality]
  s₁_naturality i := by
    simp only [Category.assoc, m.s₁_naturality_assoc, n.s₁_naturality]
  r₂_naturality i := by
    simp only [HomologicalComplex.comp_f, Category.assoc,
      m.r₂_naturality_assoc, n.r₂_naturality]
  s₂_naturality i := by
    simp only [HomologicalComplex.comp_f, Category.assoc,
      m.s₂_naturality_assoc, n.s₂_naturality]

/-- The incoming boundary projector commutes with the actual term map. -/
lemma boundaryProjector_naturality (m : Morphism R S f) (i : ι) :
    R.boundaryProjector i ≫ f.f i = f.f i ≫ S.boundaryProjector i := by
  simp only [boundaryProjector, Category.assoc]
  rw [m.z_naturality, m.b_naturality_assoc,
    m.r₁_naturality_assoc, m.r₂_naturality_assoc]

/-- The chosen homology projector commutes with the actual term map. -/
lemma homologyProjector_naturality (m : Morphism R S f) (i : ι) :
    R.homologyProjector i ≫ f.f i = f.f i ≫ S.homologyProjector i := by
  simp only [homologyProjector, Category.assoc]
  rw [m.z_naturality, m.s₁_naturality_assoc,
    m.p_naturality_assoc, m.r₂_naturality_assoc]

/-- The outgoing boundary projector commutes with the actual term map. -/
lemma outgoingProjector_naturality (m : Morphism R S f) (i : ι) :
    R.outgoingProjector i ≫ f.f i = f.f i ≫ S.outgoingProjector i := by
  simp only [outgoingProjector, Category.assoc]
  rw [m.s₂_naturality, m.d_naturality_assoc]

/-- The native termwise homology projection square is earned from the structural squares. -/
lemma homologyProjection_naturality (m : Morphism R S f) (i : ι) :
    R.homologyProjection.f i ≫ m.Hmap i = f.f i ≫ S.homologyProjection.f i := by
  simp only [homologyProjection, Category.assoc]
  rw [m.p_naturality, m.r₂_naturality_assoc]

/-- The native termwise homology section square is earned from the chosen section squares. -/
lemma homologySection_naturality (m : Morphism R S f) (i : ι) :
    R.homologySection.f i ≫ f.f i = m.Hmap i ≫ S.homologySection.f i := by
  simp only [homologySection, Category.assoc]
  rw [m.z_naturality, m.s₁_naturality_assoc]

/-- The supplied native homology charts intertwine the actual homology map and chosen H-map. -/
lemma homologyIso_naturality (m : Morphism R S f) (i : ι) :
    homologyMap f i ≫ (S.mapHomologyIso (𝟭 C) i).hom =
      (R.mapHomologyIso (𝟭 C) i).hom ≫ m.Hmap i := by
  simpa only [Functor.id_map] using
    R.mapHomologyIso_hom_naturality (𝟭 C) S f i (m.Zmap i) (m.Hmap i)
      (m.z_naturality i).symm (m.p_naturality i)

/-- The inverse native homology charts retain the same actual homology map. -/
lemma homologyIso_inv_naturality (m : Morphism R S f) (i : ι) :
    (R.mapHomologyIso (𝟭 C) i).inv ≫ homologyMap f i =
      m.Hmap i ≫ (S.mapHomologyIso (𝟭 C) i).inv := by
  apply (cancel_mono (S.mapHomologyIso (𝟭 C) i).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [m.homologyIso_naturality]
  simp only [Iso.inv_hom_id_assoc]

end Morphism

end HomologicalComplex.SplitCycleRows
