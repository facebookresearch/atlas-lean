/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.NonpositiveTensorSummands

/-!
# Regrading the tensor differential

For nonnegative chain complexes of modules over a commutative ring, regrading preserves
the first differential and the Koszul sign of the second differential. The term differentiating
a degree-zero factor disappears on both sides of the comparison.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Limits HomologicalComplex

namespace HomologicalComplex.NonpositiveTensor

universe u
variable {k : Type u} [CommRing k] (K L : ChainComplex (ModuleCat.{u} k) ℕ)

private lemma leftPart {i j n : ℤ} (h : i + j = n) {p q t : ℕ} (hp : -(p : ℤ) = i)
    (hq : -(q : ℤ) = j) (ht : p + q = t + 1) :
    (nonpos K).d i (i + 1) ▷ (nonpos L).X j ≫ tensorPiece K L (i + 1) j (n + 1) (by omega) =
      ((nonposIso K hp).hom ⊗ₘ (nonposIso L hq).hom) ≫
        (if hp₀ : p = 0 then 0 else
          (K.d p (p - 1) ⊗ₘ 𝟙 (L.X q)) ≫ ιTensorObj K L (p - 1) q t (by omega)) ≫
            (nonposIso (K.tensorObj L) (p := t) (i := n + 1) (by omega)).inv := by
  by_cases hp₀ : p = 0
  · have hh : ¬ (i + 1 ≤ 0 ∧ j ≤ 0) := by omega
    simp [tensorPiece, hh, hp₀]
  · have hi' : -((p - 1 : ℕ) : ℤ) = i + 1 := by omega
    rw [dite_eq_right hp₀, tensorPiece_eq K L _ hi' hq (show p - 1 + q = t by omega),
      K.extend_d_eq (ComplexShape.embeddingUpIntLE 0) (i := p) (j := p - 1)
        (by simpa using hp) (by simpa using hi')]
    simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.assoc,
      Category.id_comp, Category.comp_id, Iso.inv_hom_id]

private lemma rightPart {i j n : ℤ} (h : i + j = n) {p q t : ℕ} (hp : -(p : ℤ) = i)
    (hq : -(q : ℤ) = j) (ht : p + q = t + 1) :
    (nonpos K).X i ◁ (nonpos L).d j (j + 1) ≫ tensorPiece K L i (j + 1) (n + 1) (by omega) =
      ((nonposIso K hp).hom ⊗ₘ (nonposIso L hq).hom) ≫
        (if hq₀ : q = 0 then 0 else
          (𝟙 (K.X p) ⊗ₘ L.d q (q - 1)) ≫ ιTensorObj K L p (q - 1) t (by omega)) ≫
            (nonposIso (K.tensorObj L) (p := t) (i := n + 1) (by omega)).inv := by
  by_cases hq₀ : q = 0
  · have hh : ¬ (i ≤ 0 ∧ j + 1 ≤ 0) := by omega
    simp [tensorPiece, hh, hq₀]
  · have hj' : -((q - 1 : ℕ) : ℤ) = j + 1 := by omega
    rw [dite_eq_right hq₀, tensorPiece_eq K L _ hp hj' (show p + (q - 1) = t by omega),
      L.extend_d_eq (ComplexShape.embeddingUpIntLE 0) (i := q) (j := q - 1)
        (by simpa using hq) (by simpa using hj')]
    simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.assoc,
      Category.id_comp, Category.comp_id, Iso.inv_hom_id]

private lemma piece_leibniz {i j n : ℤ} (h : i + j = n) :
    tensorPiece K L i j n h ≫ (nonpos (K.tensorObj L)).d n (n + 1) =
      (nonpos K).d i (i + 1) ▷ (nonpos L).X j ≫ tensorPiece K L (i + 1) j (n + 1) (by omega) +
      i.negOnePow • ((nonpos K).X i ◁ (nonpos L).d j (j + 1) ≫
        tensorPiece K L i (j + 1) (n + 1) (by omega)) := by
  by_cases hi : 0 < i
  · apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    have hK := CochainComplex.isZero_of_isStrictlyLE (nonpos K) 0 i hi
    rw [(ModuleCat.subsingleton_of_isZero hK).elim x 0, TensorProduct.zero_tmul]
    simp
  by_cases hj : 0 < j
  · apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    have hL := CochainComplex.isZero_of_isStrictlyLE (nonpos L) 0 j hj
    rw [(ModuleCat.subsingleton_of_isZero hL).elim y 0, TensorProduct.tmul_zero]
    simp
  by_cases hn : 0 < n + 1
  · have hKL := CochainComplex.isZero_of_isStrictlyLE (nonpos (K.tensorObj L)) 0 (n + 1) hn
    exact hKL.eq_of_tgt _ _
  let p := (-i).toNat
  let q := (-j).toNat
  let t := (-(n + 1)).toNat
  have hp : -(p : ℤ) = i := by dsimp [p]; omega
  have hq : -(q : ℤ) = j := by dsimp [q]; omega
  have ht : p + q = t + 1 := by dsimp [p, q, t]; omega
  have hs (f : (nonpos K).X i ⊗ (nonpos L).X j ⟶ (nonpos (K.tensorObj L)).X (n + 1)) :
      i.negOnePow • f = ((-1 : ℤ) ^ p) • f := by
    rw [Units.smul_def, show (i.negOnePow : ℤ) = (-1 : ℤ) ^ p by
      rw [← hp, Int.negOnePow_neg, Int.coe_negOnePow_natCast]]
  rw [tensorPiece_eq K L h hp hq ht,
    (K.tensorObj L).extend_d_eq (ComplexShape.embeddingUpIntLE 0) (i := t + 1) (j := t)
      (by simp; omega) (by simp; omega), leftPart K L h hp hq ht, rightPart K L h hp hq ht, hs]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (ιTensorObj K L p q (t + 1) ht), ιTensorObj_comp_d_down_nat,
    Preadditive.add_comp, Preadditive.comp_add]
  split_ifs <;> simp [Category.assoc]

/-- Tensoring two extensions maps to the extension of their chain tensor product. -/
def tensorExtension : nonpos K ⊗ nonpos L ⟶ nonpos (K.tensorObj L) where
  f := tensorComponent K L
  comm' i j hij := by
    obtain rfl : j = i + 1 := hij.symm
    apply mapBifunctor.hom_ext
    intro p q h
    change ιTensorObj (nonpos K) (nonpos L) p q i h ≫ tensorComponent K L i ≫ _ =
      ιTensorObj (nonpos K) (nonpos L) p q i h ≫ _ ≫ tensorComponent K L (i + 1)
    unfold tensorComponent
    rw [ι_mapBifunctorDesc_assoc, ι_tensorObj_d'_assoc (nonpos K) (nonpos L) h rfl rfl rfl,
      Preadditive.add_comp, Linear.units_smul_comp]
    simp only [Category.assoc, ι_mapBifunctorDesc]
    exact piece_leibniz K L h

/-- On one bidegree summand the comparison is just the original tensor inclusion,
conjugated by the three identifications of terms. -/
@[reassoc]
lemma ι_tensorExtension {i j n : ℤ} (h : i + j = n) {p q t : ℕ} (hp : -(p : ℤ) = i)
    (hq : -(q : ℤ) = j) (ht : p + q = t) :
    ιTensorObj (nonpos K) (nonpos L) i j n h ≫ (tensorExtension K L).f n =
      ((nonposIso K hp).hom ⊗ₘ (nonposIso L hq).hom) ≫ ιTensorObj K L p q t ht ≫
        (nonposIso (K.tensorObj L) (p := t) (by omega)).inv := by
  change ιTensorObj (nonpos K) (nonpos L) i j n h ≫ tensorComponent K L n = _
  unfold tensorComponent
  rw [ι_mapBifunctorDesc]
  exact tensorPiece_eq K L h hp hq ht

end HomologicalComplex.NonpositiveTensor
