/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.CochainTwoColumnMappingCocone
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Tactic

/-!
# The native connecting map of a two-column band

The lower column has terms `Lⁿ⁻¹` and the original differential of `L`.
Together with the first projection it gives a degreewise split short exact
sequence. The native connecting map is computed by the explicit signed
cycle representative `(-1)ⁿ x fⁿ`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C]
  {K L : CochainComplex C ℤ} (f : K ⟶ L)

/-- The index-translated lower column with the original differential. -/
def twoColumnLower : CochainComplex C ℤ :=
  CochainComplex.of (fun n : ℤ => L.X (n - 1))
    (fun n => by simpa only [add_sub_cancel_right] using L.d (n - 1) n)
    (fun n => by
      let step (i j k : ℤ) (h : k = j) : L.X i ⟶ L.X k :=
        (congrArg (fun q : ℤ => L.X i ⟶ L.X q) h).mpr (L.d i j)
      have square (j k : ℤ) (hj : j = n) (hk : k = n + 1) :
          step (n - 1) n j hj ≫ step j (n + 1) k hk = 0 := by
        subst j
        subst k
        exact L.d_comp_d (n - 1) n (n + 1)
      change step (n - 1) n (n + 1 - 1) (add_sub_cancel_right n 1) ≫
        step (n + 1 - 1) (n + 1) (n + 1 + 1 - 1) (add_sub_cancel_right (n + 1) 1) = 0
      exact square (n + 1 - 1) (n + 1 + 1 - 1)
        (add_sub_cancel_right n 1) (add_sub_cancel_right (n + 1) 1))

private theorem twoColumnLower_d_transport (n m : ℤ) (h : n + 1 = m) :
    (twoColumnLower (L := L)).d n m =
      (congrArg (fun j : ℤ => L.X (n - 1) ⟶ L.X j) (show m - 1 = n by omega)).mpr
        (L.d (n - 1) n) := by
  subst m
  let family : ℤ → C := fun j => L.X (j - 1)
  let step (j : ℤ) : family j ⟶ family (j + 1) :=
    (congrArg (fun k : ℤ => family j ⟶ L.X k) (add_sub_cancel_right j 1)).mpr
      (L.d (j - 1) j)
  unfold twoColumnLower
  exact CochainComplex.of_d family step n

private theorem twoColumnBand_d_succ_transport (n : ℤ) :
    (twoColumnBand f).d n (n + 1) =
      (congrArg (fun j : ℤ => K.X n ⊞ L.X (n - 1) ⟶ K.X (n + 1) ⊞ L.X j)
        (add_sub_cancel_right n 1)).mpr (twoColumnStep f n (n - 1)) := by
  let family : ℤ → C := fun j => K.X j ⊞ L.X (j - 1)
  let step (j : ℤ) : family j ⟶ family (j + 1) :=
    (congrArg (fun k : ℤ => family j ⟶ K.X (j + 1) ⊞ L.X k)
      (add_sub_cancel_right j 1)).mpr (twoColumnStep f j (j - 1))
  unfold twoColumnBand
  exact CochainComplex.of_d family step n

/-- The original lower-column inclusion is a cochain map. -/
def twoColumnInr : twoColumnLower (L := L) ⟶ twoColumnBand f where
  f n := (biprod.inr : L.X (n - 1) ⟶ K.X n ⊞ L.X (n - 1))
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    let source : L.X (i - 1) ⟶ K.X i ⊞ L.X (i - 1) := biprod.inr
    let target : L.X (i + 1 - 1) ⟶ K.X (i + 1) ⊞ L.X (i + 1 - 1) := biprod.inr
    have transported (k : ℤ) (hk : k = i) :
        source ≫ (congrArg (fun q : ℤ => K.X i ⊞ L.X (i - 1) ⟶ K.X (i + 1) ⊞ L.X q)
          hk).mpr (twoColumnStep f i (i - 1)) =
        (congrArg (fun q : ℤ => L.X (i - 1) ⟶ L.X q) hk).mpr (L.d (i - 1) i) ≫
          (biprod.inr : L.X k ⟶ K.X (i + 1) ⊞ L.X k) := by
      subst k
      change source ≫ twoColumnStep f i (i - 1) =
        L.d (i - 1) i ≫ (biprod.inr : L.X i ⟶ K.X (i + 1) ⊞ L.X i)
      apply biprod.hom_ext
      · simp only [source, Category.assoc, twoColumnStep_fst, biprod.inr_fst_assoc,
          biprod.inr_fst, comp_zero, zero_comp]
      · simp only [source, Category.assoc, twoColumnStep_snd, Preadditive.comp_add,
          biprod.inr_fst_assoc, biprod.inr_snd_assoc, biprod.inr_snd, zero_comp,
          zero_add, Category.id_comp, Category.comp_id]
    exact (congrArg (fun g : (twoColumnBand f).X i ⟶ (twoColumnBand f).X (i + 1) => source ≫ g)
      (twoColumnBand_d_succ_transport f i)).trans
      ((transported (i + 1 - 1) (add_sub_cancel_right i 1)).trans
        (congrArg (fun g : L.X (i - 1) ⟶ L.X (i + 1 - 1) => g ≫ target)
          (twoColumnLower_d_transport (L := L) i (i + 1) rfl).symm))

/-- The original lower column, two-column band and upper column form a short complex. -/
def twoColumnShortComplex : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (twoColumnInr f) (twoColumnFst f) (by
    apply HomologicalComplex.hom_ext
    intro n
    change (biprod.inr : L.X (n - 1) ⟶ K.X n ⊞ L.X (n - 1)) ≫
      (biprod.fst : K.X n ⊞ L.X (n - 1) ⟶ K.X n) = 0
    exact biprod.inr_fst)

/-- Every degree has the original binary-biproduct splitting. -/
def twoColumnDegreewiseSplitting (n : ℤ) :
    ((twoColumnShortComplex f).map (eval C (.up ℤ) n)).Splitting where
  r := (biprod.snd : K.X n ⊞ L.X (n - 1) ⟶ L.X (n - 1))
  s := (biprod.inl : K.X n ⟶ K.X n ⊞ L.X (n - 1))
  f_r := by
    change (biprod.inr : L.X (n - 1) ⟶ K.X n ⊞ L.X (n - 1)) ≫
      (biprod.snd : K.X n ⊞ L.X (n - 1) ⟶ L.X (n - 1)) = 𝟙 (L.X (n - 1))
    exact biprod.inr_snd
  s_g := by
    change (biprod.inl : K.X n ⟶ K.X n ⊞ L.X (n - 1)) ≫
      (biprod.fst : K.X n ⊞ L.X (n - 1) ⟶ K.X n) = 𝟙 (K.X n)
    exact biprod.inl_fst
  id := by
    change (biprod.snd : K.X n ⊞ L.X (n - 1) ⟶ L.X (n - 1)) ≫ biprod.inr +
      (biprod.fst : K.X n ⊞ L.X (n - 1) ⟶ K.X n) ≫ biprod.inl = 𝟙 (K.X n ⊞ L.X (n - 1))
    exact (add_comm _ _).trans (biprod.total (X := K.X n) (Y := L.X (n - 1)))

/-- The two-column sequence is short exact by its actual degreewise splittings. -/
theorem twoColumnShortComplex_shortExact : (twoColumnShortComplex f).ShortExact :=
  shortExact_of_degreewise_shortExact (twoColumnShortComplex f)
    (fun n => (twoColumnDegreewiseSplitting f n).shortExact)

/-- The differential of an upper-column cycle has its signed original map component. -/
def twoColumnBoundaryRepresentative (n : ℤ) :
    K.cycles n ⟶ (twoColumnLower (L := L)).X (n + 1) :=
  (congrArg (fun j : ℤ => K.cycles n ⟶ L.X j) (add_sub_cancel_right n 1)).mpr
    ((n.negOnePow : ℤ) • (K.iCycles n ≫ f.f n))

/-- The signed representative is exactly the original lifted upper-cycle differential. -/
theorem twoColumnBoundaryRepresentative_inr (n : ℤ) :
    twoColumnBoundaryRepresentative f n ≫ (twoColumnInr f).f (n + 1) =
      (K.iCycles n ≫ biprod.inl) ≫ (twoColumnBand f).d n (n + 1) := by
  let lift : K.cycles n ⟶ K.X n ⊞ L.X (n - 1) := K.iCycles n ≫ biprod.inl
  let representative : K.cycles n ⟶ L.X n := (n.negOnePow : ℤ) • (K.iCycles n ≫ f.f n)
  have transported (j : ℤ) (hj : j = n) :
      (congrArg (fun k : ℤ => K.cycles n ⟶ L.X k) hj).mpr representative ≫
        (biprod.inr : L.X j ⟶ K.X (n + 1) ⊞ L.X j) =
      lift ≫ (congrArg (fun k : ℤ => K.X n ⊞ L.X (n - 1) ⟶ K.X (n + 1) ⊞ L.X k)
        hj).mpr (twoColumnStep f n (n - 1)) := by
    subst j
    change representative ≫ (biprod.inr : L.X n ⟶ K.X (n + 1) ⊞ L.X n) =
      lift ≫ twoColumnStep f n (n - 1)
    apply biprod.hom_ext
    · simp only [lift, Category.assoc, biprod.inr_fst, comp_zero, twoColumnStep_fst,
        biprod.inl_fst_assoc, Category.id_comp, iCycles_d]
    · simp only [lift, representative, Category.assoc, biprod.inr_snd, Category.comp_id,
        twoColumnStep_snd, Preadditive.comp_add, biprod.inl_fst_assoc,
        biprod.inl_snd_assoc, zero_comp, comp_zero, add_zero, Category.id_comp, Preadditive.comp_zsmul]
  exact (transported (n + 1 - 1) (add_sub_cancel_right n 1)).trans
    (congrArg (fun g : (twoColumnBand f).X n ⟶ (twoColumnBand f).X (n + 1) => lift ≫ g)
      (twoColumnBand_d_succ_transport f n).symm)

/-- The signed representative is a lower-column cycle. -/
theorem twoColumnBoundaryRepresentative_isCycle (n : ℤ) :
    twoColumnBoundaryRepresentative f n ≫
      (twoColumnLower (L := L)).d (n + 1) (n + 2) = 0 := by
  let representative : K.cycles n ⟶ L.X n := (n.negOnePow : ℤ) • (K.iCycles n ≫ f.f n)
  have transported (j k : ℤ) (hj : j = n) (hk : k = n + 1) :
      (congrArg (fun q : ℤ => K.cycles n ⟶ L.X q) hj).mpr representative ≫
        (congrArg (fun q : ℤ => L.X j ⟶ L.X q) hk).mpr (L.d j (n + 1)) = 0 := by
    subst j
    subst k
    change ((n.negOnePow : ℤ) • (K.iCycles n ≫ f.f n)) ≫ L.d n (n + 1) = 0
    simp only [Preadditive.zsmul_comp, Category.assoc, f.comm n (n + 1),
      iCycles_d_assoc, zero_comp, smul_zero]
  exact (congrArg (fun d : L.X (n + 1 - 1) ⟶ L.X (n + 2 - 1) =>
      twoColumnBoundaryRepresentative f n ≫ d)
    (twoColumnLower_d_transport (L := L) (n + 1) (n + 2) (by omega))).trans
    (transported (n + 1 - 1) (n + 2 - 1) (add_sub_cancel_right n 1) (by omega))

/-- The original signed lower-column cycle determined by the upper-column lift. -/
def twoColumnBoundaryCycle (n : ℤ) : K.cycles n ⟶ (twoColumnLower (L := L)).cycles (n + 1) :=
  (twoColumnLower (L := L)).liftCycles (twoColumnBoundaryRepresentative f n) (n + 2)
    ((ComplexShape.up ℤ).next_eq' (by change (n + 1) + 1 = n + 2; omega))
    (twoColumnBoundaryRepresentative_isCycle f n)

/-- Native `δ_eq` computes the actual two-column connecting map from its signed cycle. -/
theorem twoColumn_homologyπ_δ (n : ℤ) :
    K.homologyπ n ≫
        (twoColumnShortComplex_shortExact f).δ n (n + 1) (by rfl) =
      twoColumnBoundaryCycle f n ≫ (twoColumnLower (L := L)).homologyπ (n + 1) := by
  let S := twoColumnShortComplex f
  let hS : S.ShortExact := twoColumnShortComplex_shortExact f
  have hj : (ComplexShape.up ℤ).Rel n (n + 1) := by rfl
  have hk : (ComplexShape.up ℤ).next (n + 1) = n + 2 :=
    (ComplexShape.up ℤ).next_eq' (by change (n + 1) + 1 = n + 2; omega)
  let x₃ : K.cycles n ⟶ S.X₃.X n := K.iCycles n
  let i : K.X n ⟶ K.X n ⊞ L.X (n - 1) := biprod.inl
  let p : K.X n ⊞ L.X (n - 1) ⟶ K.X n := biprod.fst
  let x₂ : K.cycles n ⟶ S.X₂.X n := K.iCycles n ≫ i
  let x₁ : K.cycles n ⟶ S.X₁.X (n + 1) := twoColumnBoundaryRepresentative f n
  have hx₃ : x₃ ≫ S.X₃.d n (n + 1) = 0 := K.iCycles_d n (n + 1)
  have hx₂ : x₂ ≫ S.g.f n = x₃ := by
    change (K.iCycles n ≫ i) ≫ p = K.iCycles n
    have hip : i ≫ p = 𝟙 (K.X n) := biprod.inl_fst
    exact (Category.assoc (K.iCycles n) i p).trans
      ((congrArg (fun g : K.X n ⟶ K.X n => K.iCycles n ≫ g) hip).trans (Category.comp_id _))
  have hx₁ : x₁ ≫ S.f.f (n + 1) = x₂ ≫ S.X₂.d n (n + 1) :=
    twoColumnBoundaryRepresentative_inr f n
  let upper : K.cycles n ⟶ K.cycles n :=
    K.liftCycles (K.iCycles n) (n + 1) ((ComplexShape.up ℤ).next_eq' hj) (K.iCycles_d n (n + 1))
  have hid : upper = 𝟙 (K.cycles n) := by
    apply (cancel_mono (K.iCycles n)).mp
    exact (K.liftCycles_i (i := n) (K.iCycles n) (n + 1) ((ComplexShape.up ℤ).next_eq' hj)
      (K.iCycles_d n (n + 1))).trans (Category.id_comp (K.iCycles n)).symm
  have h := hS.δ_eq n (n + 1) hj x₃ hx₃ x₂ hx₂ x₁ hx₁ (n + 2) hk
  change upper ≫ K.homologyπ n ≫ hS.δ n (n + 1) hj =
    twoColumnBoundaryCycle f n ≫ (twoColumnLower (L := L)).homologyπ (n + 1) at h
  rw [hid, Category.id_comp] at h
  exact h

end CochainComplex
