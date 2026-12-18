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
    (fun n => by simpa only [add_sub_cancel_right] using L.d_comp_d (n - 1) n (n + 1))

/-- The original lower-column inclusion is a cochain map. -/
def twoColumnInr : twoColumnLower (L := L) ⟶ twoColumnBand f where
  f n := biprod.inr
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    simp [twoColumnLower, twoColumnBand, twoColumnStep, CochainComplex.of_d]

/-- The original lower column, two-column band and upper column form a short complex. -/
def twoColumnShortComplex : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (twoColumnInr f) (twoColumnFst f) (by
    ext n
    simp [twoColumnInr, twoColumnFst])

/-- Every degree has the original binary-biproduct splitting. -/
def twoColumnDegreewiseSplitting (n : ℤ) :
    ((twoColumnShortComplex f).map (eval C (.up ℤ) n)).Splitting where
  r := biprod.snd
  s := biprod.inl
  f_r := by simp [twoColumnShortComplex, twoColumnInr]
  s_g := by simp [twoColumnShortComplex, twoColumnFst]
  id := by
    change biprod.snd ≫ biprod.inr + biprod.fst ≫ biprod.inl = 𝟙 _
    ext <;> simp [Preadditive.comp_add, Preadditive.add_comp]

/-- The two-column sequence is short exact by its actual degreewise splittings. -/
theorem twoColumnShortComplex_shortExact : (twoColumnShortComplex f).ShortExact :=
  shortExact_of_degreewise_shortExact (twoColumnShortComplex f)
    (fun n => (twoColumnDegreewiseSplitting f n).shortExact)

/-- The differential of an upper-column cycle has its signed original map component. -/
def twoColumnBoundaryRepresentative (n : ℤ) :
    K.cycles n ⟶ (twoColumnLower (L := L)).X (n + 1) := by
  simpa only [twoColumnLower, add_sub_cancel_right] using
    (n.negOnePow : ℤ) • (K.iCycles n ≫ f.f n)

/-- The signed representative is exactly the original lifted upper-cycle differential. -/
theorem twoColumnBoundaryRepresentative_inr (n : ℤ) :
    twoColumnBoundaryRepresentative f n ≫ (twoColumnInr f).f (n + 1) =
      (K.iCycles n ≫ biprod.inl) ≫ (twoColumnBand f).d n (n + 1) := by
  apply biprod.hom_ext
  · simp [twoColumnBoundaryRepresentative, twoColumnInr, twoColumnBand, twoColumnStep,
      Category.assoc]
  · simp [twoColumnBoundaryRepresentative, twoColumnInr, twoColumnBand, twoColumnStep,
      Category.assoc, Preadditive.comp_zsmul, Preadditive.zsmul_comp]

/-- The signed representative is a lower-column cycle. -/
theorem twoColumnBoundaryRepresentative_isCycle (n : ℤ) :
    twoColumnBoundaryRepresentative f n ≫
      (twoColumnLower (L := L)).d (n + 1) (n + 2) = 0 := by
  have hstep : (n + 1) + 1 = n + 2 := by omega
  have hindex : n + 2 - 1 = n + 1 := by omega
  simp [twoColumnBoundaryRepresentative, twoColumnLower, Category.assoc,
    Preadditive.zsmul_comp, f.comm n (n + 1), hstep, hindex]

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
  have hi : K.liftCycles (K.iCycles n) (n + 1)
      ((ComplexShape.up ℤ).next_eq' (by rfl)) (by simp) = 𝟙 (K.cycles n) := by
    rw [← cancel_mono (K.iCycles n)]
    simp
  have h := (twoColumnShortComplex_shortExact f).δ_eq n (n + 1) (by rfl)
    (K.iCycles n) (by simp) (K.iCycles n ≫ biprod.inl)
    (by simp [twoColumnShortComplex, twoColumnFst, Category.assoc])
    (twoColumnBoundaryRepresentative f n) (twoColumnBoundaryRepresentative_inr f n)
    (n + 2) ((ComplexShape.up ℤ).next_eq' (by change (n + 1) + 1 = n + 2; omega))
  simpa only [hi, Category.id_comp, twoColumnShortComplex, twoColumnBoundaryCycle] using h

end CochainComplex
