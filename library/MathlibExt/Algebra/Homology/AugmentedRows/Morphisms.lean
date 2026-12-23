/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.DegreeIso

/-!
# Compatible morphisms of augmented natural-number rows

A chain map u : P ⟶ Q and target map v : A ⟶ B with
u.f 0 ≫ δ = ε ≫ v give a map of the augmented rows. Its zeroth component
is v and its positive components are those of u. Extension, flip
and total functors give the unaugmented and augmented bicomplex and total maps.
The coordinate isomorphisms commute with these maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {P Q T : ChainComplex (ChainComplex C ℤ) ℕ}
  {A B D : ChainComplex C ℤ}
  {ε : P.X 0 ⟶ A} {δ : Q.X 0 ⟶ B} {ζ : T.X 0 ⟶ D}
  {hε : P.d 1 0 ≫ ε = 0} {hδ : Q.d 1 0 ≫ δ = 0} {hζ : T.d 1 0 ≫ ζ = 0}

/-- The map of augmented rows induced by a compatible augmentation square. -/
def rowsMap (u : P ⟶ Q) (v : A ⟶ B) (w : u.f 0 ≫ δ = ε ≫ v) :
    rows P A ε hε ⟶ rows Q B δ hδ where
  f
    | 0 => v
    | m + 1 => u.f m
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    subst i
    cases j with
    | zero => exact w
    | succ m => exact u.comm (m + 1) m

/-- The augmented row-zero component is the target map. -/
@[simp] theorem rowsMap_f_zero (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) : (rowsMap (hε := hε) (hδ := hδ) u v w).f 0 = v := rfl

/-- Positive augmented components are the unaugmented row-map components. -/
@[simp] theorem rowsMap_f_succ (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) (m : ℕ) :
    (rowsMap (hε := hε) (hδ := hδ) u v w).f (m + 1) = u.f m := rfl

/-- The identity augmentation square gives the identity augmented-row map. -/
@[simp] theorem rowsMap_id :
    rowsMap (hε := hε) (hδ := hε) (𝟙 P) (𝟙 A)
      (by simp only [HomologicalComplex.id_f, Category.id_comp, Category.comp_id]) =
      𝟙 (rows P A ε hε) := by
  apply HomologicalComplex.hom_ext
  intro m
  cases m <;> rfl

/-- Compatibility of augmentation squares is preserved by composition. -/
theorem augmentationSquare_comp (u : P ⟶ Q) (u' : Q ⟶ T)
    (v : A ⟶ B) (v' : B ⟶ D)
    (w : u.f 0 ≫ δ = ε ≫ v) (w' : u'.f 0 ≫ ζ = δ ≫ v') :
    (u ≫ u').f 0 ≫ ζ = ε ≫ (v ≫ v') := by
  rw [HomologicalComplex.comp_f, Category.assoc, w', ← Category.assoc, w, Category.assoc]

/-- Augmented-row maps compose in the order of their unaugmented and target maps. -/
theorem rowsMap_comp (u : P ⟶ Q) (u' : Q ⟶ T)
    (v : A ⟶ B) (v' : B ⟶ D)
    (w : u.f 0 ≫ δ = ε ≫ v) (w' : u'.f 0 ≫ ζ = δ ≫ v') :
    rowsMap (hε := hε) (hδ := hδ) u v w ≫
        rowsMap (hε := hδ) (hδ := hζ) u' v' w' =
      rowsMap (hε := hε) (hδ := hζ) (u ≫ u') (v ≫ v')
        (augmentationSquare_comp u u' v v' w w') := by
  apply HomologicalComplex.hom_ext
  intro m
  cases m <;> rfl

/-- The map of unaugmented extended bicomplexes is extension followed by flip. -/
def originalBicomplexMap (u : P ⟶ Q) :
    originalBicomplex P ⟶ originalBicomplex Q :=
  (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℤ) (ComplexShape.down ℤ)).map
    (HomologicalComplex.extendMap u ComplexShape.embeddingDownNatToInt)

/-- A compatible square maps the extended augmented bicomplexes. -/
def augmentedBicomplexMap (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) :
    augmentedBicomplex P A ε hε ⟶ augmentedBicomplex Q B δ hδ :=
  (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℤ) (ComplexShape.down ℤ)).map
    (HomologicalComplex.extendMap
      (rowsMap (hε := hε) (hδ := hδ) u v w) ComplexShape.embeddingDownNatToInt)

/-- Unaugmented bicomplex maps compose in the order of the row maps. -/
theorem originalBicomplexMap_comp (u : P ⟶ Q) (u' : Q ⟶ T) :
    originalBicomplexMap (u ≫ u') =
      originalBicomplexMap u ≫ originalBicomplexMap u' := by
  let e := ComplexShape.embeddingDownNatToInt
  let flipRows := HomologicalComplex₂.flipFunctor C (ComplexShape.down ℤ) (ComplexShape.down ℤ)
  change flipRows.map (HomologicalComplex.extendMap (u ≫ u') e) =
    flipRows.map (HomologicalComplex.extendMap u e) ≫
      flipRows.map (HomologicalComplex.extendMap u' e)
  have extended :
      HomologicalComplex.extendMap (u ≫ u') e =
        HomologicalComplex.extendMap u e ≫ HomologicalComplex.extendMap u' e :=
    HomologicalComplex.extendMap_comp (φ := u) (φ' := u') (e := e)
  exact (congrArg (fun f => flipRows.map f) extended).trans
    (flipRows.map_comp (HomologicalComplex.extendMap u e) (HomologicalComplex.extendMap u' e))

/-- Compatible augmented bicomplex maps respect composition of augmentation squares. -/
theorem augmentedBicomplexMap_comp (u : P ⟶ Q) (u' : Q ⟶ T)
    (v : A ⟶ B) (v' : B ⟶ D)
    (w : u.f 0 ≫ δ = ε ≫ v) (w' : u'.f 0 ≫ ζ = δ ≫ v') :
    augmentedBicomplexMap (hε := hε) (hδ := hζ) (u ≫ u') (v ≫ v')
        (augmentationSquare_comp u u' v v' w w') =
      augmentedBicomplexMap (hε := hε) (hδ := hδ) u v w ≫
        augmentedBicomplexMap (hε := hδ) (hδ := hζ) u' v' w' := by
  let e := ComplexShape.embeddingDownNatToInt
  let flipRows := HomologicalComplex₂.flipFunctor C (ComplexShape.down ℤ) (ComplexShape.down ℤ)
  let firstMap := rowsMap (hε := hε) (hδ := hδ) u v w
  let secondMap := rowsMap (hε := hδ) (hδ := hζ) u' v' w'
  let composedMap := rowsMap (hε := hε) (hδ := hζ) (u ≫ u') (v ≫ v')
    (augmentationSquare_comp u u' v v' w w')
  have hRows : firstMap ≫ secondMap = composedMap := rowsMap_comp u u' v v' w w'
  change flipRows.map (HomologicalComplex.extendMap composedMap e) =
    flipRows.map (HomologicalComplex.extendMap firstMap e) ≫
      flipRows.map (HomologicalComplex.extendMap secondMap e)
  calc
    _ = flipRows.map (HomologicalComplex.extendMap (firstMap ≫ secondMap) e) :=
      congrArg (fun f => flipRows.map (HomologicalComplex.extendMap f e)) hRows.symm
    _ = flipRows.map
        (HomologicalComplex.extendMap firstMap e ≫ HomologicalComplex.extendMap secondMap e) :=
      congrArg (fun f => flipRows.map f)
        (HomologicalComplex.extendMap_comp (φ := firstMap) (φ' := secondMap) (e := e))
    _ = _ := flipRows.map_comp (HomologicalComplex.extendMap firstMap e)
      (HomologicalComplex.extendMap secondMap e)

/-- Unaugmented point coordinates commute with an unaugmented row map. -/
theorem originalPointIso_naturality (u : P ⟶ Q) (p : ℤ) (m : ℕ) :
    ((originalBicomplexMap u).f p).f (m : ℤ) ≫ (originalPointIso Q p m).hom =
      (originalPointIso P p m).hom ≫ (u.f m).f p := by
  let source := originalPointIso P p m
  let target := originalPointIso Q p m
  let component : (P.X m).X p ⟶ (Q.X m).X p := (u.f m).f p
  simp only [originalBicomplexMap, HomologicalComplex₂.flipFunctor,
    HomologicalComplex.extendMap_f _ ComplexShape.embeddingDownNatToInt
      (rfl : (m : ℤ) = m), HomologicalComplex.comp_f]
  change (source.hom ≫ component ≫ target.inv) ≫ target.hom =
    source.hom ≫ component
  calc
    _ = source.hom ≫ component ≫ (target.inv ≫ target.hom) := by
      simp only [Category.assoc]
    _ = _ := by rw [target.inv_hom_id, Category.comp_id]

/-- The augmented target coordinates commute with the target map. -/
theorem augmentedZeroIso_naturality (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) (p : ℤ) :
    ((augmentedBicomplexMap (hε := hε) (hδ := hδ) u v w).f p).f 0 ≫
        (augmentedZeroIso Q B δ hδ p).hom =
      (augmentedZeroIso P A ε hε p).hom ≫ v.f p := by
  let source := augmentedZeroIso P A ε hε p
  let target := augmentedZeroIso Q B δ hδ p
  let component : A.X p ⟶ B.X p := v.f p
  simp only [augmentedBicomplexMap, HomologicalComplex₂.flipFunctor,
    HomologicalComplex.extendMap_f _ ComplexShape.embeddingDownNatToInt
      (rfl : (0 : ℤ) = 0), rowsMap_f_zero, HomologicalComplex.comp_f]
  change (source.hom ≫ component ≫ target.inv) ≫ target.hom =
    source.hom ≫ component
  calc
    _ = source.hom ≫ component ≫ (target.inv ≫ target.hom) := by
      simp only [Category.assoc]
    _ = _ := by rw [target.inv_hom_id, Category.comp_id]

/-- The positive augmented coordinates commute with the unaugmented row map. -/
theorem augmentedOriginalIso_naturality (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) (p : ℤ) (m : ℕ) :
    ((augmentedBicomplexMap (hε := hε) (hδ := hδ) u v w).f p).f ((m + 1 : ℕ) : ℤ) ≫
        (augmentedOriginalIso Q B δ hδ p m).hom =
      (augmentedOriginalIso P A ε hε p m).hom ≫
        ((originalBicomplexMap u).f p).f (m : ℤ) := by
  let augmentedSource := augmentedSuccIso P A ε hε p m
  let augmentedTarget := augmentedSuccIso Q B δ hδ p m
  let originalSource := originalPointIso P p m
  let originalTarget := originalPointIso Q p m
  let component : (P.X m).X p ⟶ (Q.X m).X p := (u.f m).f p
  simp only [augmentedBicomplexMap, originalBicomplexMap, HomologicalComplex₂.flipFunctor,
    HomologicalComplex.extendMap_f _ ComplexShape.embeddingDownNatToInt
      (rfl : ((m + 1 : ℕ) : ℤ) = m + 1),
    HomologicalComplex.extendMap_f _ ComplexShape.embeddingDownNatToInt
      (rfl : (m : ℤ) = m), rowsMap_f_succ, HomologicalComplex.comp_f]
  change (augmentedSource.hom ≫ component ≫ augmentedTarget.inv) ≫
      (augmentedTarget.hom ≫ originalTarget.inv) =
    (augmentedSource.hom ≫ originalSource.inv) ≫
      (originalSource.hom ≫ component ≫ originalTarget.inv)
  calc
    _ = augmentedSource.hom ≫ component ≫ originalTarget.inv := by
      simp only [Category.assoc, augmentedTarget.inv_hom_id_assoc]
    _ = _ := by
      simp only [Category.assoc, originalSource.inv_hom_id_assoc]

variable [(originalBicomplex P).HasTotal (ComplexShape.down ℤ)]
  [(originalBicomplex Q).HasTotal (ComplexShape.down ℤ)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal P).X (n - 1)) (A.X n)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal Q).X (n - 1)) (B.X n)]

/-- The unaugmented total map is the total map of the unaugmented bicomplex map. -/
abbrev originalTotalMap (u : P ⟶ Q) : originalTotal P ⟶ originalTotal Q :=
  HomologicalComplex₂.total.map (originalBicomplexMap u) (ComplexShape.down ℤ)

/-- The augmented total map is the total map of the augmented bicomplex map. -/
abbrev augmentedTotalMap (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) :
    augmentedTotal P A ε hε ⟶ augmentedTotal Q B δ hδ :=
  HomologicalComplex₂.total.map
    (augmentedBicomplexMap (hε := hε) (hδ := hδ) u v w) (ComplexShape.down ℤ)

end HomologicalComplex₂.NatRowAugmentation
