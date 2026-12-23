/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.CountableTriangularProduct

/-!
# Finite-prefix information in countable triangular products

A lower-triangular product map and its earned inverse preserve zero initial
rows. Consequently, equal initial projections give equal initial projections
after either map. Native restriction to a finite product expresses this
as transport of the actual finite-prefix comparison maps.

Only the two original products and, for finite-product statements, the two
specified prefix products are used.
-/

@[expose] public noncomputable section

open CategoryTheory

universe uC vC

namespace CategoryTheory.Limits.Pi

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (X Y : ℕ → C) [HasProduct X] [HasProduct Y]
  (d : ∀ n, X n ≅ Y n) (a : ∀ n, (k : Fin n) → X k.val ⟶ Y n)

/-- Zero initial input rows give zero initial output rows under the triangular map. -/
theorem lowerTriangularIso_hom_zero_prefix {Z : C} (f : Z ⟶ ∏ᶜ X) (N : ℕ)
    (hf : ∀ n, n < N → f ≫ Pi.π X n = 0) :
    ∀ n, n < N → (f ≫ (lowerTriangularIso X Y d a).hom) ≫ Pi.π Y n = 0 := by
  intro n hn
  have hs : f ≫ (∑ k : Fin n, Pi.π X k.val ≫ a n k) = 0 := by
    rw [Preadditive.comp_sum]
    apply Finset.sum_eq_zero
    intro k hk
    rw [← Category.assoc, hf k.val (lt_trans k.isLt hn), zero_comp]
  rw [Category.assoc, lowerTriangularIso_hom_π, Preadditive.comp_add,
    ← Category.assoc, hf n hn, zero_comp, hs, add_zero]

/-- The existing inverse-row recursion preserves zero initial input rows. -/
theorem lowerTriangularInverseRow_zero_prefix {Z : C} (f : Z ⟶ ∏ᶜ Y) (N : ℕ)
    (hf : ∀ n, n < N → f ≫ Pi.π Y n = 0) :
    ∀ n, n < N → f ≫ lowerTriangularInverseRow X Y d a n = 0 := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih hn
  have hs : f ≫ (∑ k : Fin n, lowerTriangularInverseRow X Y d a k.val ≫ a n k) = 0 := by
    rw [Preadditive.comp_sum]
    apply Finset.sum_eq_zero
    intro k hk
    rw [← Category.assoc, ih k.val k.isLt (lt_trans k.isLt hn), zero_comp]
  rw [lowerTriangularInverseRow_eq, ← Category.assoc, Preadditive.comp_sub,
    hf n hn, hs, sub_self, zero_comp]

/-- Zero initial input rows remain zero under the actual triangular inverse. -/
theorem lowerTriangularIso_inv_zero_prefix {Z : C} (f : Z ⟶ ∏ᶜ Y) (N : ℕ)
    (hf : ∀ n, n < N → f ≫ Pi.π Y n = 0) :
    ∀ n, n < N → (f ≫ (lowerTriangularIso X Y d a).inv) ≫ Pi.π X n = 0 := by
  intro n hn
  rw [Category.assoc, lowerTriangularIso_inv_π]
  exact lowerTriangularInverseRow_zero_prefix X Y d a f N hf n hn

/-- Equal initial projections are transported by the actual triangular map. -/
theorem lowerTriangularIso_hom_eq_prefix {Z : C} (f g : Z ⟶ ∏ᶜ X) (N : ℕ)
    (h : ∀ n, n < N → f ≫ Pi.π X n = g ≫ Pi.π X n) :
    ∀ n, n < N → (f ≫ (lowerTriangularIso X Y d a).hom) ≫ Pi.π Y n = (g ≫ (lowerTriangularIso X Y d
        a).hom) ≫ Pi.π Y n := by
  have hz : ∀ n, n < N → (f - g) ≫ Pi.π X n = 0 := by
    intro n hn
    rw [Preadditive.sub_comp, h n hn, sub_self]
  intro n hn
  simpa only [Preadditive.sub_comp, sub_eq_zero] using
    lowerTriangularIso_hom_zero_prefix X Y d a (f - g) N hz n hn

/-- Equal initial projections are transported by the actual triangular inverse. -/
theorem lowerTriangularIso_inv_eq_prefix {Z : C} (f g : Z ⟶ ∏ᶜ Y) (N : ℕ)
    (h : ∀ n, n < N → f ≫ Pi.π Y n = g ≫ Pi.π Y n) :
    ∀ n, n < N → (f ≫ (lowerTriangularIso X Y d a).inv) ≫ Pi.π X n = (g ≫ (lowerTriangularIso X Y d
        a).inv) ≫ Pi.π X n := by
  have hz : ∀ n, n < N → (f - g) ≫ Pi.π Y n = 0 := by
    intro n hn
    rw [Preadditive.sub_comp, h n hn, sub_self]
  intro n hn
  simpa only [Preadditive.sub_comp, sub_eq_zero] using
    lowerTriangularIso_inv_zero_prefix X Y d a (f - g) N hz n hn

private theorem prefix_rows_eq {W : ℕ → C} [HasProduct W] (N : ℕ)
    [HasProduct (fun k : Fin N => W k.val)] {Z : C} (f g : Z ⟶ ∏ᶜ W)
    (h : f ≫ Pi.map' (fun k : Fin N => k.val) (fun _ => 𝟙 _) =
      g ≫ Pi.map' (fun k : Fin N => k.val) (fun _ => 𝟙 _)) :
    ∀ n, n < N → f ≫ Pi.π W n = g ≫ Pi.π W n := by
  intro n hn
  have hr := congrArg (fun k : Z ⟶ ∏ᶜ (fun k : Fin N => W k.val) =>
    k ≫ Pi.π (fun k : Fin N => W k.val) ⟨n, hn⟩) h
  simpa only [Category.assoc, Pi.map'_comp_π, Category.comp_id] using hr

/-- Extend a supplied finite prefix by zero into the original countable product. -/
def finitePrefixSection (N : ℕ) (W : ℕ → C) [HasProduct W]
    [HasProduct (fun k : Fin N => W k.val)] :
    (∏ᶜ (fun k : Fin N => W k.val)) ⟶ ∏ᶜ W :=
  Pi.lift fun n => if hn : n < N then Pi.π (fun k : Fin N => W k.val) ⟨n, hn⟩ else 0

/-- The zero extension retains each actual projection within its finite prefix. -/
@[reassoc]
theorem finitePrefixSection_π (N : ℕ) (W : ℕ → C) [HasProduct W]
    [HasProduct (fun k : Fin N => W k.val)] (n : ℕ) (hn : n < N) :
    finitePrefixSection N W ≫ Pi.π W n = Pi.π (fun k : Fin N => W k.val) ⟨n, hn⟩ := by
  simp only [finitePrefixSection, Pi.lift_comp_π, dif_pos hn]

/-- Restricting the zero extension recovers the original finite product. -/
@[reassoc]
theorem finitePrefixSection_comp (N : ℕ) (W : ℕ → C) [HasProduct W]
    [HasProduct (fun k : Fin N => W k.val)] :
    finitePrefixSection N W ≫ Pi.map' (fun k : Fin N => k.val) (fun _ => 𝟙 _) =
      𝟙 (∏ᶜ (fun k : Fin N => W k.val)) := by
  apply Pi.hom_ext
  intro k
  simp only [Category.assoc, Pi.map'_comp_π, Category.comp_id,
    finitePrefixSection_π N W k.val k.isLt, Category.id_comp]

section FinitePrefix

variable (N : ℕ) [HasProduct (fun k : Fin N => X k.val)]
  [HasProduct (fun k : Fin N => Y k.val)]

/-- Equality of the specified finite-prefix maps is transported by the triangular map. -/
theorem lowerTriangularIso_hom_finitePrefix {Z : C} (f g : Z ⟶ ∏ᶜ X)
    (h : f ≫ (Pi.map' (f := X) (g := fun k : Fin N => X k.val) (fun k => k.val) (fun _ => 𝟙 _)) =
      g ≫ (Pi.map' (f := X) (g := fun k : Fin N => X k.val) (fun k => k.val) (fun _ => 𝟙 _))) :
    (f ≫ (lowerTriangularIso X Y d a).hom) ≫
      (Pi.map' (f := Y) (g := fun k : Fin N => Y k.val) (fun k => k.val) (fun _ => 𝟙 _)) =
      (g ≫ (lowerTriangularIso X Y d a).hom) ≫
        (Pi.map' (f := Y) (g := fun k : Fin N => Y k.val) (fun k => k.val) (fun _ => 𝟙 _)) := by
  have hr := lowerTriangularIso_hom_eq_prefix X Y d a f g N (prefix_rows_eq N f g h)
  apply Pi.hom_ext
  intro k
  simpa only [Category.assoc, Pi.map'_comp_π, Category.comp_id] using hr k.val k.isLt

/-- Equality of the specified finite-prefix maps is transported by the earned inverse. -/
theorem lowerTriangularIso_inv_finitePrefix {Z : C} (f g : Z ⟶ ∏ᶜ Y)
    (h : f ≫ (Pi.map' (f := Y) (g := fun k : Fin N => Y k.val) (fun k => k.val) (fun _ => 𝟙 _)) =
      g ≫ (Pi.map' (f := Y) (g := fun k : Fin N => Y k.val) (fun k => k.val) (fun _ => 𝟙 _))) :
    (f ≫ (lowerTriangularIso X Y d a).inv) ≫
      (Pi.map' (f := X) (g := fun k : Fin N => X k.val) (fun k => k.val) (fun _ => 𝟙 _)) =
      (g ≫ (lowerTriangularIso X Y d a).inv) ≫
        (Pi.map' (f := X) (g := fun k : Fin N => X k.val) (fun k => k.val) (fun _ => 𝟙 _)) := by
  have hr := lowerTriangularIso_inv_eq_prefix X Y d a f g N (prefix_rows_eq N f g h)
  apply Pi.hom_ext
  intro k
  simpa only [Category.assoc, Pi.map'_comp_π, Category.comp_id] using hr k.val k.isLt

/-- The triangular isomorphism preserves and reflects equality of actual finite prefixes. -/
theorem lowerTriangularIso_finitePrefix_iff {Z : C} (f g : Z ⟶ ∏ᶜ X) :
    (f ≫ (lowerTriangularIso X Y d a).hom) ≫
      (Pi.map' (f := Y) (g := fun k : Fin N => Y k.val) (fun k => k.val) (fun _ => 𝟙 _)) =
      (g ≫ (lowerTriangularIso X Y d a).hom) ≫
        (Pi.map' (f := Y) (g := fun k : Fin N => Y k.val) (fun k => k.val) (fun _ => 𝟙 _)) ↔
    f ≫ (Pi.map' (f := X) (g := fun k : Fin N => X k.val) (fun k => k.val) (fun _ => 𝟙 _)) =
      g ≫ (Pi.map' (f := X) (g := fun k : Fin N => X k.val) (fun k => k.val) (fun _ => 𝟙 _)) := by
  constructor
  · intro h
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
      lowerTriangularIso_inv_finitePrefix X Y d a N
        (f ≫ (lowerTriangularIso X Y d a).hom) (g ≫ (lowerTriangularIso X Y d a).hom) h
  · exact lowerTriangularIso_hom_finitePrefix X Y d a N f g

/-- The specified finite prefixes are isomorphic through zero extension and
the existing countable triangular map and inverse. -/
def lowerTriangularFinitePrefixIso : (∏ᶜ (fun k : Fin N => X k.val)) ≅
    (∏ᶜ (fun k : Fin N => Y k.val)) where
  hom := (finitePrefixSection N X) ≫ (lowerTriangularIso X Y d a).hom ≫
    (Pi.map' (f := Y) (g := fun k : Fin N => Y k.val) (fun k => k.val) (fun _ => 𝟙 _))
  inv := (finitePrefixSection N Y) ≫ (lowerTriangularIso X Y d a).inv ≫
    (Pi.map' (f := X) (g := fun k : Fin N => X k.val) (fun k => k.val) (fun _ => 𝟙 _))
  hom_inv_id := by
    have hp :
        ((finitePrefixSection N X) ≫ (lowerTriangularIso X Y d a).hom ≫
          (Pi.map' (f := Y) (g := fun k : Fin N => Y k.val) (fun k => k.val) (fun _ => 𝟙 _)) ≫
          (finitePrefixSection N Y)) ≫
            (Pi.map' (f := Y) (g := fun k : Fin N => Y k.val) (fun k => k.val) (fun _ => 𝟙 _)) =
        ((finitePrefixSection N X) ≫ (lowerTriangularIso X Y d a).hom) ≫
          (Pi.map' (f := Y) (g := fun k : Fin N => Y k.val) (fun k => k.val) (fun _ => 𝟙 _)) := by
      simp only [Category.assoc, finitePrefixSection_comp, Category.comp_id]
    have hi := lowerTriangularIso_inv_finitePrefix X Y d a N
      ((finitePrefixSection N X) ≫ (lowerTriangularIso X Y d a).hom ≫
        (Pi.map' (f := Y) (g := fun k : Fin N => Y k.val) (fun k => k.val) (fun _ => 𝟙 _)) ≫
          (finitePrefixSection N Y))
      ((finitePrefixSection N X) ≫ (lowerTriangularIso X Y d a).hom) hp
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, finitePrefixSection_comp] using hi
  inv_hom_id := by
    have hp :
        ((finitePrefixSection N Y) ≫ (lowerTriangularIso X Y d a).inv ≫
          (Pi.map' (f := X) (g := fun k : Fin N => X k.val) (fun k => k.val) (fun _ => 𝟙 _)) ≫
          (finitePrefixSection N X)) ≫
            (Pi.map' (f := X) (g := fun k : Fin N => X k.val) (fun k => k.val) (fun _ => 𝟙 _)) =
        ((finitePrefixSection N Y) ≫ (lowerTriangularIso X Y d a).inv) ≫
          (Pi.map' (f := X) (g := fun k : Fin N => X k.val) (fun k => k.val) (fun _ => 𝟙 _)) := by
      simp only [Category.assoc, finitePrefixSection_comp, Category.comp_id]
    have hi := lowerTriangularIso_hom_finitePrefix X Y d a N
      ((finitePrefixSection N Y) ≫ (lowerTriangularIso X Y d a).inv ≫
        (Pi.map' (f := X) (g := fun k : Fin N => X k.val) (fun k => k.val) (fun _ => 𝟙 _)) ≫
          (finitePrefixSection N X))
      ((finitePrefixSection N Y) ≫ (lowerTriangularIso X Y d a).inv) hp
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, finitePrefixSection_comp] using hi

/-- The finite-prefix forward map is the actual block of the original product map. -/
@[reassoc]
theorem lowerTriangularFinitePrefixIso_hom_comm :
    (Pi.map' (f := X) (g := fun k : Fin N => X k.val) (fun k => k.val) (fun _ => 𝟙 _)) ≫
        (lowerTriangularFinitePrefixIso X Y d a N).hom =
      (lowerTriangularIso X Y d a).hom ≫
        (Pi.map' (f := Y) (g := fun k : Fin N => Y k.val) (fun k => k.val) (fun _ => 𝟙 _)) := by
  have hp :
      ((Pi.map' (f := X) (g := fun k : Fin N => X k.val) (fun k => k.val) (fun _ => 𝟙 _)) ≫
        (finitePrefixSection N X)) ≫
          (Pi.map' (f := X) (g := fun k : Fin N => X k.val) (fun k => k.val) (fun _ => 𝟙 _)) =
        (𝟙 (∏ᶜ X)) ≫ (Pi.map' (f := X) (g := fun k : Fin N => X k.val) (fun k => k.val) (fun _ => 𝟙 _)) := by
    simp only [Category.assoc, finitePrefixSection_comp, Category.comp_id, Category.id_comp]
  have hh := lowerTriangularIso_hom_finitePrefix X Y d a N
    ((Pi.map' (f := X) (g := fun k : Fin N => X k.val) (fun k => k.val) (fun _ => 𝟙 _)) ≫
      (finitePrefixSection N X)) (𝟙 (∏ᶜ X)) hp
  simpa only [lowerTriangularFinitePrefixIso, Category.assoc, Category.id_comp] using hh

/-- The finite-prefix inverse is the actual block of the original earned inverse. -/
@[reassoc]
theorem lowerTriangularFinitePrefixIso_inv_comm :
    (Pi.map' (f := Y) (g := fun k : Fin N => Y k.val) (fun k => k.val) (fun _ => 𝟙 _)) ≫
        (lowerTriangularFinitePrefixIso X Y d a N).inv =
      (lowerTriangularIso X Y d a).inv ≫
        (Pi.map' (f := X) (g := fun k : Fin N => X k.val) (fun k => k.val) (fun _ => 𝟙 _)) := by
  have hp :
      ((Pi.map' (f := Y) (g := fun k : Fin N => Y k.val) (fun k => k.val) (fun _ => 𝟙 _)) ≫
        (finitePrefixSection N Y)) ≫
          (Pi.map' (f := Y) (g := fun k : Fin N => Y k.val) (fun k => k.val) (fun _ => 𝟙 _)) =
        (𝟙 (∏ᶜ Y)) ≫ (Pi.map' (f := Y) (g := fun k : Fin N => Y k.val) (fun k => k.val) (fun _ => 𝟙 _)) := by
    simp only [Category.assoc, finitePrefixSection_comp, Category.comp_id, Category.id_comp]
  have hh := lowerTriangularIso_inv_finitePrefix X Y d a N
    ((Pi.map' (f := Y) (g := fun k : Fin N => Y k.val) (fun k => k.val) (fun _ => 𝟙 _)) ≫
      (finitePrefixSection N Y)) (𝟙 (∏ᶜ Y)) hp
  simpa only [lowerTriangularFinitePrefixIso, Category.assoc, Category.id_comp] using hh

end FinitePrefix

end CategoryTheory.Limits.Pi
