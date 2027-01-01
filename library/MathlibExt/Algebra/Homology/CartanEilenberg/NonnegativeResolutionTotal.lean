/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Embedding.Restriction
public import MathlibExt.Algebra.Homology.CartanEilenberg.MixedResolutionTotalShape
public import MathlibExt.Algebra.Homology.Embedding.DownNatToInt
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public meta import Lean.Elab.Tactic.Omega

/-!
# Restricting the supported resolution axis of the native total

The inclusion is the identity on the retained diagonal summands. Its
inverse sends the negative resolution summands to zero. The signs on
both sides are the actual signs of the integer and integer–natural totals.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped CategoryTheory.ProjectiveResolution

namespace HomologicalComplex₂

local notation "cZ" => ComplexShape.down ℤ
local notation "cN" => ComplexShape.down ℕ

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- Keep the coefficient degree and restrict the resolution degree along the natural cast. -/
abbrev restrictResolutionAxis (K : HomologicalComplex₂ C cZ cZ) :
    HomologicalComplex₂ C cZ cN :=
  ((ComplexShape.embeddingDownNatToInt.restrictionFunctor C).mapHomologicalComplex cZ).obj K

variable (K : HomologicalComplex₂ C cZ cZ)
variable [K.HasTotal cZ] [(restrictResolutionAxis K).HasTotal cZ]

/-- Inclusion of the natural resolution summands into the actual integer total. -/
def resolutionTotalInclusionComponent (n : ℤ) :
    ((restrictResolutionAxis K).total cZ).X n ⟶ (K.total cZ).X n :=
  (restrictResolutionAxis K).totalDesc (fun p q h => K.ιTotal cZ p (q : ℤ) n h)

@[reassoc]
theorem ι_resolutionTotalInclusionComponent (p : ℤ) (q : ℕ) (n : ℤ)
    (h : p + (q : ℤ) = n) :
    (restrictResolutionAxis K).ιTotal cZ p q n h ≫ resolutionTotalInclusionComponent K n =
      K.ιTotal cZ p (q : ℤ) n h := by
  exact (restrictResolutionAxis K).ι_totalDesc (c₁₂ := cZ) (i₁₂ := n)
    (fun i j hij => K.ιTotal cZ i (j : ℤ) n hij) p q h

/-- Discard the negative resolution summands in the integer total. -/
def resolutionTotalProjectionComponent (n : ℤ) :
    (K.total cZ).X n ⟶ ((restrictResolutionAxis K).total cZ).X n :=
  K.totalDesc (fun p q h => by
    cases q with
    | ofNat r => exact (restrictResolutionAxis K).ιTotal cZ p r n h
    | negSucc r => exact 0)

@[reassoc]
theorem ι_resolutionTotalProjectionComponent (p : ℤ) (q : ℕ) (n : ℤ)
    (h : p + (q : ℤ) = n) :
    K.ιTotal cZ p (q : ℤ) n h ≫ resolutionTotalProjectionComponent K n =
      (restrictResolutionAxis K).ιTotal cZ p q n h := by
  let f : ∀ (i j : ℤ) (_ : i + j = n),
      (K.X i).X j ⟶ ((restrictResolutionAxis K).total cZ).X n :=
    fun i j hij => by
      cases j with
      | ofNat r => exact (restrictResolutionAxis K).ιTotal cZ i r n hij
      | negSucc r => exact 0
  change K.ιTotal cZ p (Int.ofNat q) n h ≫ K.totalDesc (c₁₂ := cZ) (i₁₂ := n) f =
    (restrictResolutionAxis K).ιTotal cZ p q n h
  exact (K.ι_totalDesc (c₁₂ := cZ) (i₁₂ := n) f p (Int.ofNat q) h).trans (by rfl)

private theorem resolutionTotalInclusion_d₁ (p : ℤ) (q : ℕ) (n m : ℤ)
    (h : p + (q : ℤ) = n) (hnm : m + 1 = n) :
    (restrictResolutionAxis K).d₁ cZ p q m ≫ resolutionTotalInclusionComponent K m =
      K.d₁ cZ p (q : ℤ) m := by
  have hp : (ComplexShape.down ℤ).Rel p (p - 1) := by change p - 1 + 1 = p; omega
  have ht : p - 1 + (q : ℤ) = m := by omega
  rw [(restrictResolutionAxis K).d₁_eq cZ hp q m ht,
    K.d₁_eq cZ hp (q : ℤ) m ht]
  simp only [Linear.units_smul_comp, Category.assoc, ι_resolutionTotalInclusionComponent]
  let g := (K.d p (p - 1)).f (q : ℤ) ≫ K.ιTotal cZ (p - 1) (q : ℤ) m ht
  change (1 : ℤˣ) • g = (1 : ℤˣ) • g
  rfl

variable (hNonnegative : ∀ p q : ℤ, q < 0 → IsZero ((K.X p).X q))

include hNonnegative in
private theorem resolutionTotalInclusion_d₂ (p : ℤ) (q : ℕ) (n m : ℤ)
    (h : p + (q : ℤ) = n) (hnm : m + 1 = n) :
    (restrictResolutionAxis K).d₂ cZ p q m ≫ resolutionTotalInclusionComponent K m =
      K.d₂ cZ p (q : ℤ) m := by
  cases q with
  | zero =>
    have hz : ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by
      intro hz
      change (ComplexShape.down ℕ).next 0 + 1 = 0 at hz
      omega
    rw [(restrictResolutionAxis K).d₂_eq_zero cZ p 0 m hz, zero_comp]
    have hRel : (ComplexShape.down ℤ).Rel 0 (-1) := rfl
    have hd : (K.X p).d 0 (-1) = 0 :=
      (hNonnegative p (-1) (by decide)).eq_zero_of_tgt _
    have hzero : K.d₂ cZ p (0 : ℤ) m = 0 := by
      rw [K.d₂_eq' cZ p hRel m, hd, zero_comp, smul_zero]
    exact hzero.symm
  | succ q =>
    have hRelNat : (ComplexShape.down ℕ).Rel (q + 1) q := rfl
    have hRelInt : (ComplexShape.down ℤ).Rel ((q + 1 : ℕ) : ℤ) (q : ℤ) := by
      change (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ)
      omega
    have ht : p + (q : ℤ) = m := by omega
    rw [(restrictResolutionAxis K).d₂_eq cZ p hRelNat m ht, K.d₂_eq cZ p hRelInt m ht]
    simp only [Linear.units_smul_comp, Category.assoc, ι_resolutionTotalInclusionComponent]
    let g := (K.X p).d (((q + 1 : ℕ) : ℤ)) (q : ℤ) ≫ K.ιTotal cZ p (q : ℤ) m ht
    change p.negOnePow • g = p.negOnePow • g
    rfl

private def resolutionTotalComponentIso (n : ℤ) :
    ((restrictResolutionAxis K).total cZ).X n ≅ (K.total cZ).X n where
  hom := resolutionTotalInclusionComponent K n
  inv := resolutionTotalProjectionComponent K n
  hom_inv_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    let ιNat : (K.X p).X (q : ℤ) ⟶ ((restrictResolutionAxis K).total cZ).X n :=
      (restrictResolutionAxis K).ιTotal cZ p q n h
    let ιInt : (K.X p).X (q : ℤ) ⟶ (K.total cZ).X n :=
      K.ιTotal cZ p (q : ℤ) n h
    let incl := resolutionTotalInclusionComponent K n
    let proj := resolutionTotalProjectionComponent K n
    have hi : ιNat ≫ incl = ιInt := ι_resolutionTotalInclusionComponent K p q n h
    have hp : ιInt ≫ proj = ιNat := ι_resolutionTotalProjectionComponent K p q n h
    change ιNat ≫ (incl ≫ proj) = ιNat ≫ 𝟙 _
    exact Eq.trans (Category.assoc ιNat incl proj).symm
      (Eq.trans (congrArg (fun t => t ≫ proj) hi) (hp.trans (Category.comp_id ιNat).symm))
  inv_hom_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    cases q with
    | ofNat r =>
      let ιInt : (K.X p).X (Int.ofNat r) ⟶ (K.total cZ).X n :=
        K.ιTotal cZ p (Int.ofNat r) n h
      let ιNat : (K.X p).X (Int.ofNat r) ⟶ ((restrictResolutionAxis K).total cZ).X n :=
        (restrictResolutionAxis K).ιTotal cZ p r n h
      let incl := resolutionTotalInclusionComponent K n
      let proj := resolutionTotalProjectionComponent K n
      have hp : ιInt ≫ proj = ιNat := ι_resolutionTotalProjectionComponent K p r n h
      have hi : ιNat ≫ incl = ιInt := ι_resolutionTotalInclusionComponent K p r n h
      change ιInt ≫ (proj ≫ incl) = ιInt ≫ 𝟙 _
      exact Eq.trans (Category.assoc ιInt proj incl).symm
        (Eq.trans (congrArg (fun t => t ≫ incl) hp) (hi.trans (Category.comp_id ιInt).symm))
    | negSucc r =>
      exact (hNonnegative p (Int.negSucc r) (by omega)).eq_of_src _ _

/-- Restriction of the supported resolution axis is an isomorphism of the two native signed totals. -/
@[no_expose]
def restrictResolutionTotalIso :
    (restrictResolutionAxis K).total cZ ≅ K.total cZ :=
  HomologicalComplex.Hom.isoOfComponents (resolutionTotalComponentIso K hNonnegative) (by
    intro n m hnm
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    have hDegree : p + (q : ℤ) = n := h
    have hStep : m + 1 = n := hnm
    let cell := (K.X p).X (q : ℤ)
    let naturalTotal := (restrictResolutionAxis K).total cZ
    let integerTotal := K.total cZ
    let ιNat : cell ⟶ naturalTotal.X n := (restrictResolutionAxis K).ιTotal cZ p q n h
    let ιInt : cell ⟶ integerTotal.X n := K.ιTotal cZ p (q : ℤ) n h
    let incl := resolutionTotalInclusionComponent K
    let nat₁ : cell ⟶ naturalTotal.X m := (restrictResolutionAxis K).d₁ cZ p q m
    let nat₂ : cell ⟶ naturalTotal.X m := (restrictResolutionAxis K).d₂ cZ p q m
    let int₁ : cell ⟶ integerTotal.X m := K.d₁ cZ p (q : ℤ) m
    let int₂ : cell ⟶ integerTotal.X m := K.d₂ cZ p (q : ℤ) m
    have hi : ιNat ≫ incl n = ιInt := ι_resolutionTotalInclusionComponent K p q n hDegree
    have h₁ : nat₁ ≫ incl m = int₁ := resolutionTotalInclusion_d₁ K p q n m hDegree hStep
    have h₂ : nat₂ ≫ incl m = int₂ :=
      resolutionTotalInclusion_d₂ K hNonnegative p q n m hDegree hStep
    have hDirections : (nat₁ + nat₂) ≫ incl m = int₁ + int₂ := by
      rw [Preadditive.add_comp, h₁, h₂]
    have hInteger : ιInt ≫ integerTotal.d n m = int₁ + int₂ := by
      change K.ιTotal cZ p (q : ℤ) n h ≫ (K.total cZ).d n m =
        K.d₁ cZ p (q : ℤ) m + K.d₂ cZ p (q : ℤ) m
      simp only [total_d, Preadditive.comp_add, ι_D₁, ι_D₂]
    have hNatural : ιNat ≫ naturalTotal.d n m = nat₁ + nat₂ := by
      change (restrictResolutionAxis K).ιTotal cZ p q n h ≫
          ((restrictResolutionAxis K).total cZ).d n m =
        (restrictResolutionAxis K).d₁ cZ p q m + (restrictResolutionAxis K).d₂ cZ p q m
      simp only [total_d, Preadditive.comp_add, ι_D₁, ι_D₂]
    have hLeft : ιNat ≫ (incl n ≫ integerTotal.d n m) = int₁ + int₂ :=
      Eq.trans (Category.assoc ιNat (incl n) (integerTotal.d n m)).symm
        (Eq.trans (congrArg (fun t => t ≫ integerTotal.d n m) hi) hInteger)
    have hRight : ιNat ≫ (naturalTotal.d n m ≫ incl m) = (nat₁ + nat₂) ≫ incl m :=
      Eq.trans (Category.assoc ιNat (naturalTotal.d n m) (incl m)).symm
        (congrArg (fun t => t ≫ incl m) hNatural)
    change ιNat ≫ (incl n ≫ integerTotal.d n m) = ιNat ≫ (naturalTotal.d n m ≫ incl m)
    exact Eq.trans hLeft (Eq.trans hDirections.symm hRight.symm))

@[reassoc]
theorem ι_restrictResolutionTotalIso_hom_f (p : ℤ) (q : ℕ) (n : ℤ)
    (h : p + (q : ℤ) = n) :
    (restrictResolutionAxis K).ιTotal cZ p q n h ≫
        (restrictResolutionTotalIso K hNonnegative).hom.f n =
      K.ιTotal cZ p (q : ℤ) n h :=
  ι_resolutionTotalInclusionComponent K p q n h

end HomologicalComplex₂
