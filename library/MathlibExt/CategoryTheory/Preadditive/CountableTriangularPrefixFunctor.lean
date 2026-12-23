/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.CountableTriangularPrefixNaturality

/-!
# Functor transport of the actual finite triangular prefixes

An additive functor preserving the two countable products and the two specified
finite products transports restriction, zero extension and the same finite-prefix
isomorphism. Equal original prefixes remain equal after either transported map.
The products of the mapped families are earned from the native limiting fans.
-/

@[expose] public noncomputable section

open CategoryTheory

universe uC vC uD vD

namespace CategoryTheory.Limits.Pi

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]

section ProductMaps

variable (N : ℕ) (X : ℕ → C) [HasProduct X]
  [HasProduct (fun k : Fin N => X k.val)]
  (H : C ⥤ D) [H.Additive]
  [PreservesLimit (Discrete.functor X) H]
  [PreservesLimit (Discrete.functor (fun k : Fin N => X k.val)) H]

local instance : HasProduct (fun n : ℕ => H.obj (X n)) := HasLimit.mk
  ⟨Fan.mk (H.obj (∏ᶜ X)) (fun n => H.map (Pi.π X n)),
    isLimitOfHasProductOfPreservesLimit H X⟩
local instance : HasProduct (fun k : Fin N => H.obj (X k.val)) := HasLimit.mk
  ⟨Fan.mk (H.obj (∏ᶜ (fun k : Fin N => X k.val))) (fun k => H.map (Pi.π (fun k : Fin N =>
    X k.val) k)),
    isLimitOfHasProductOfPreservesLimit H (fun k : Fin N => X k.val)⟩

/-- The original finite restriction commutes with exactly its two native product charts. -/
theorem finitePrefixRestriction_map_product :
    (PreservesProduct.iso H X).hom ≫
        (Pi.map' (fun k : Fin N => k.val) (fun _ => 𝟙 _) :
          ∏ᶜ (fun n : ℕ => H.obj (X n)) ⟶ ∏ᶜ (fun k : Fin N => H.obj (X k.val))) =
      H.map (Pi.map' (fun k : Fin N => k.val) (fun _ => 𝟙 _) :
        ∏ᶜ X ⟶ ∏ᶜ (fun k : Fin N => X k.val)) ≫ (PreservesProduct.iso H (fun k : Fin N =>
          X k.val)).hom := by
  apply Pi.hom_ext
  intro k
  simp only [Category.assoc, Pi.map'_comp_π, Category.comp_id,
    PreservesProduct.iso_hom, piComparison_comp_π, ← H.map_comp,
    Pi.map'_comp_π, Category.comp_id]

/-- The same zero extension is transported, including every row outside the prefix. -/
theorem finitePrefixSection_map_product :
    H.map (finitePrefixSection N X) ≫ (PreservesProduct.iso H X).hom =
      (PreservesProduct.iso H (fun k : Fin N => X k.val)).hom ≫ finitePrefixSection N (fun n : ℕ =>
        H.obj (X n)) := by
  apply Pi.hom_ext
  intro n
  by_cases hn : n < N
  · simp only [Category.assoc, PreservesProduct.iso_hom, piComparison_comp_π,
      ← H.map_comp, finitePrefixSection_π N X n hn,
      finitePrefixSection_π N (fun n : ℕ => H.obj (X n)) n hn]
  · simp only [Category.assoc, PreservesProduct.iso_hom, piComparison_comp_π,
      ← H.map_comp, finitePrefixSection_π_of_not_lt N X n hn,
      finitePrefixSection_π_of_not_lt N (fun n : ℕ => H.obj (X n)) n hn, H.map_zero, comp_zero]

end ProductMaps

section FiniteTriangles

variable (X Y : ℕ → C) [HasProduct X] [HasProduct Y]
  (d : ∀ n, X n ≅ Y n) (a : ∀ n, (k : Fin n) → X k.val ⟶ Y n)
  (N : ℕ) [HasProduct (fun k : Fin N => X k.val)]
  [HasProduct (fun k : Fin N => Y k.val)]
  (H : C ⥤ D) [H.Additive]
  [PreservesLimit (Discrete.functor X) H] [PreservesLimit (Discrete.functor Y) H]
  [PreservesLimit (Discrete.functor (fun k : Fin N => X k.val)) H]
  [PreservesLimit (Discrete.functor (fun k : Fin N => Y k.val)) H]

local instance : HasProduct (fun n : ℕ => H.obj (X n)) := HasLimit.mk
  ⟨Fan.mk (H.obj (∏ᶜ X)) (fun n => H.map (Pi.π X n)),
    isLimitOfHasProductOfPreservesLimit H X⟩
local instance : HasProduct (fun n : ℕ => H.obj (Y n)) := HasLimit.mk
  ⟨Fan.mk (H.obj (∏ᶜ Y)) (fun n => H.map (Pi.π Y n)),
    isLimitOfHasProductOfPreservesLimit H Y⟩
local instance : HasProduct (fun k : Fin N => H.obj (X k.val)) := HasLimit.mk
  ⟨Fan.mk (H.obj (∏ᶜ (fun k : Fin N => X k.val))) (fun k => H.map (Pi.π (fun k : Fin N =>
    X k.val) k)),
    isLimitOfHasProductOfPreservesLimit H (fun k : Fin N => X k.val)⟩
local instance : HasProduct (fun k : Fin N => H.obj (Y k.val)) := HasLimit.mk
  ⟨Fan.mk (H.obj (∏ᶜ (fun k : Fin N => Y k.val))) (fun k => H.map (Pi.π (fun k : Fin N =>
    Y k.val) k)),
    isLimitOfHasProductOfPreservesLimit H (fun k : Fin N => Y k.val)⟩

/-- The actual finite-prefix isomorphism transports through the specified finite products. -/
theorem lowerTriangularFinitePrefixIso_map_product :
    H.mapIso (lowerTriangularFinitePrefixIso X Y d a N) ≪≫ PreservesProduct.iso H (fun k : Fin N =>
      Y k.val) =
      PreservesProduct.iso H (fun k : Fin N => X k.val) ≪≫
        (lowerTriangularFinitePrefixIso (fun n : ℕ => H.obj (X n)) (fun n : ℕ =>
        H.obj (Y n)) (fun n => H.mapIso (d n)) (fun n k => H.map (a n k)) N) := by
  apply Iso.ext
  change H.map (finitePrefixSection N X ≫ (lowerTriangularIso X Y d a).hom ≫ (Pi.map' (f := Y) (g :=
    (fun k : Fin N => Y k.val)) (fun k => k.val) (fun _ => 𝟙 _))) ≫
      (PreservesProduct.iso H (fun k : Fin N => Y k.val)).hom =
    (PreservesProduct.iso H (fun k : Fin N => X k.val)).hom ≫ (finitePrefixSection N (fun n : ℕ =>
      H.obj (X n)) ≫ (lowerTriangularIso (fun n : ℕ => H.obj (X n)) (fun n : ℕ =>
      H.obj (Y n)) (fun n => H.mapIso (d n)) (fun n k => H.map (a n k))).hom ≫ (Pi.map' (f :=
      (fun n : ℕ => H.obj (Y n))) (g := (fun k : Fin N => H.obj (Y k.val))) (fun k =>
      k.val) (fun _ => 𝟙 _)))
  calc
    _ = H.map (finitePrefixSection N X) ≫ H.map (lowerTriangularIso X Y d a).hom ≫
        (H.map (Pi.map' (f := Y) (g := (fun k : Fin N => Y k.val)) (fun k => k.val) (fun _ =>
          𝟙 _)) ≫ (PreservesProduct.iso H (fun k : Fin N => Y k.val)).hom) := by
          simp only [H.map_comp, Category.assoc]
    _ = H.map (finitePrefixSection N X) ≫ H.map (lowerTriangularIso X Y d a).hom ≫
        ((PreservesProduct.iso H Y).hom ≫ (Pi.map' (f := (fun n : ℕ => H.obj (Y n))) (g :=
          (fun k : Fin N => H.obj (Y k.val))) (fun k => k.val) (fun _ => 𝟙 _))) :=
      congrArg (fun f => H.map (finitePrefixSection N X) ≫ H.map (lowerTriangularIso X Y d a).hom ≫
        f)
        (finitePrefixRestriction_map_product N Y H).symm
    _ = (H.map (finitePrefixSection N X) ≫ (PreservesProduct.iso H X).hom) ≫
        (lowerTriangularIso (fun n : ℕ => H.obj (X n)) (fun n : ℕ => H.obj (Y n)) (fun n =>
          H.mapIso (d n)) (fun n k => H.map (a n k))).hom ≫ (Pi.map' (f := (fun n : ℕ =>
          H.obj (Y n))) (g := (fun k : Fin N => H.obj (Y k.val))) (fun k => k.val) (fun _ =>
          𝟙 _)) := by
          simpa only [Category.assoc, lowerTriangularIso] using
            congrArg (fun f => H.map (finitePrefixSection N X) ≫ f ≫ (Pi.map' (f := (fun n : ℕ =>
              H.obj (Y n))) (g := (fun k : Fin N => H.obj (Y k.val))) (fun k => k.val) (fun _ =>
              𝟙 _)))
              (lowerTriangularMap_map_product X Y d a H)
    _ = ((PreservesProduct.iso H (fun k : Fin N => X k.val)).hom ≫
      finitePrefixSection N (fun n : ℕ => H.obj (X n))) ≫
        (lowerTriangularIso (fun n : ℕ => H.obj (X n)) (fun n : ℕ => H.obj (Y n)) (fun n =>
          H.mapIso (d n)) (fun n k => H.map (a n k))).hom ≫ (Pi.map' (f := (fun n : ℕ =>
          H.obj (Y n))) (g := (fun k : Fin N => H.obj (Y k.val))) (fun k => k.val) (fun _ =>
          𝟙 _)) :=
      congrArg (fun f => f ≫ (lowerTriangularIso (fun n : ℕ => H.obj (X n)) (fun n : ℕ =>
        H.obj (Y n)) (fun n => H.mapIso (d n)) (fun n k => H.map (a n k))).hom ≫ (Pi.map' (f :=
        (fun n : ℕ => H.obj (Y n))) (g := (fun k : Fin N => H.obj (Y k.val))) (fun k =>
        k.val) (fun _ => 𝟙 _))) (finitePrefixSection_map_product N X H)
    _ = _ := by simp only [Category.assoc]

/-- Both paths use the existing finite inverse, obtained by taking the actual Iso inverses. -/
theorem lowerTriangularFinitePrefixIso_inv_map_product :
    (PreservesProduct.iso H (fun k : Fin N => Y k.val)).inv ≫
      H.map (lowerTriangularFinitePrefixIso X Y d a N).inv =
      (lowerTriangularFinitePrefixIso (fun n : ℕ => H.obj (X n)) (fun n : ℕ =>
        H.obj (Y n)) (fun n => H.mapIso (d n)) (fun n k => H.map (a n k)) N).inv ≫
        (PreservesProduct.iso H (fun k : Fin N => X k.val)).inv := by
  simpa only [Iso.trans_inv, Functor.mapIso_inv] using
    congrArg (fun e => e.inv) (lowerTriangularFinitePrefixIso_map_product X Y d a N H)

/-- Equal original input prefixes remain equal after the transported forward map. -/
theorem lowerTriangularIso_hom_finitePrefix_map_product {Z : C} (f g : Z ⟶ ∏ᶜ X)
    (h : f ≫ (Pi.map' (f := X) (g := (fun k : Fin N => X k.val)) (fun k => k.val) (fun _ => 𝟙 _)) =
      g ≫ (Pi.map' (f := X) (g := (fun k : Fin N => X k.val)) (fun k => k.val) (fun _ => 𝟙 _))) :
    ((H.map f ≫ (PreservesProduct.iso H X).hom) ≫ (lowerTriangularIso (fun n : ℕ =>
      H.obj (X n)) (fun n : ℕ => H.obj (Y n)) (fun n => H.mapIso (d n)) (fun n k =>
      H.map (a n k))).hom) ≫ (Pi.map' (f := (fun n : ℕ => H.obj (Y n))) (g := (fun k : Fin N =>
      H.obj (Y k.val))) (fun k => k.val) (fun _ => 𝟙 _)) =
      ((H.map g ≫ (PreservesProduct.iso H X).hom) ≫ (lowerTriangularIso (fun n : ℕ =>
        H.obj (X n)) (fun n : ℕ => H.obj (Y n)) (fun n => H.mapIso (d n)) (fun n k =>
        H.map (a n k))).hom) ≫ (Pi.map' (f := (fun n : ℕ => H.obj (Y n))) (g := (fun k : Fin N =>
        H.obj (Y k.val))) (fun k => k.val) (fun _ => 𝟙 _)) := by
  have hh : (H.map f ≫ (PreservesProduct.iso H X).hom) ≫ (Pi.map' (f := (fun n : ℕ =>
    H.obj (X n))) (g := (fun k : Fin N => H.obj (X k.val))) (fun k => k.val) (fun _ => 𝟙 _)) =
      (H.map g ≫ (PreservesProduct.iso H X).hom) ≫ (Pi.map' (f := (fun n : ℕ => H.obj (X n))) (g :=
        (fun k : Fin N => H.obj (X k.val))) (fun k => k.val) (fun _ => 𝟙 _)) := by
    simpa only [H.map_comp, Category.assoc,
      ← finitePrefixRestriction_map_product N X H] using
        congrArg (fun k => H.map k ≫ (PreservesProduct.iso H (fun k : Fin N => X k.val)).hom) h
  exact lowerTriangularIso_hom_finitePrefix (fun n : ℕ => H.obj (X n)) (fun n : ℕ =>
    H.obj (Y n)) (fun n => H.mapIso (d n)) (fun n k => H.map (a n k)) N _ _ hh

/-- Equal original target prefixes remain equal after the transported actual inverse. -/
theorem lowerTriangularIso_inv_finitePrefix_map_product {Z : C} (f g : Z ⟶ ∏ᶜ Y)
    (h : f ≫ (Pi.map' (f := Y) (g := (fun k : Fin N => Y k.val)) (fun k => k.val) (fun _ => 𝟙 _)) =
      g ≫ (Pi.map' (f := Y) (g := (fun k : Fin N => Y k.val)) (fun k => k.val) (fun _ => 𝟙 _))) :
    ((H.map f ≫ (PreservesProduct.iso H Y).hom) ≫ (lowerTriangularIso (fun n : ℕ =>
      H.obj (X n)) (fun n : ℕ => H.obj (Y n)) (fun n => H.mapIso (d n)) (fun n k =>
      H.map (a n k))).inv) ≫ (Pi.map' (f := (fun n : ℕ => H.obj (X n))) (g := (fun k : Fin N =>
      H.obj (X k.val))) (fun k => k.val) (fun _ => 𝟙 _)) =
      ((H.map g ≫ (PreservesProduct.iso H Y).hom) ≫ (lowerTriangularIso (fun n : ℕ =>
        H.obj (X n)) (fun n : ℕ => H.obj (Y n)) (fun n => H.mapIso (d n)) (fun n k =>
        H.map (a n k))).inv) ≫ (Pi.map' (f := (fun n : ℕ => H.obj (X n))) (g := (fun k : Fin N =>
        H.obj (X k.val))) (fun k => k.val) (fun _ => 𝟙 _)) := by
  have hh : (H.map f ≫ (PreservesProduct.iso H Y).hom) ≫ (Pi.map' (f := (fun n : ℕ =>
    H.obj (Y n))) (g := (fun k : Fin N => H.obj (Y k.val))) (fun k => k.val) (fun _ => 𝟙 _)) =
      (H.map g ≫ (PreservesProduct.iso H Y).hom) ≫ (Pi.map' (f := (fun n : ℕ => H.obj (Y n))) (g :=
        (fun k : Fin N => H.obj (Y k.val))) (fun k => k.val) (fun _ => 𝟙 _)) := by
    simpa only [H.map_comp, Category.assoc,
      ← finitePrefixRestriction_map_product N Y H] using
        congrArg (fun k => H.map k ≫ (PreservesProduct.iso H (fun k : Fin N => Y k.val)).hom) h
  exact lowerTriangularIso_inv_finitePrefix (fun n : ℕ => H.obj (X n)) (fun n : ℕ =>
    H.obj (Y n)) (fun n => H.mapIso (d n)) (fun n k => H.map (a n k)) N _ _ hh

end FiniteTriangles

end CategoryTheory.Limits.Pi
