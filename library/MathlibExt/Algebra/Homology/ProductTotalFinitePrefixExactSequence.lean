/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalTailIntervalCharts
public import MathlibExt.Algebra.Homology.ProductTotalFinitePrefixLastRow

/-!
# The original added-row finite-prefix exact sequence

The native interval quotient sequence of the arrows `p+2 → p+1 → 0`
has exactly the original last-row and prefix-cutoff maps in the existing
product-band charts. Those earned map equations transport its native
short exactness; no new interval or tower factory is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject HomologicalComplex Opposite

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "b" => productTotalNatDiagonal M
local notation "a" => productTotalNatEarlier M
local notation "hr" => productTotalNatDifferential_rows M hneg
local notation "F" => productTotalNativeTailFunctor M hneg
local notation "u" p => productTotalAdjacentUpperArrow p
local notation "g" p => productTotalFinitePrefixTailArrow p
local notation "D" p => mk₂ (u p) (g (p + 1))
local notation "S" p => intervalQuotientSequence F (D p)
local notation "ε₁" p => productTotalTailIntervalQuotientIso M hneg (mk₁ (u p))
local notation "ε₂" p => productTotalTailIntervalQuotientIso M hneg (mk₁ (g (p + 2)))
local notation "ε₃" p => productTotalTailIntervalQuotientIso M hneg (mk₁ (g (p + 1)))
local notation "j" p => productTotalFinitePrefixLastRow M hneg (p + 1)
local notation "ρ" p => countableProductBandIntervalMap K X χ b a hr
  0 (p + 2) (Nat.zero_le _) 0 (p + 1) (Nat.zero_le _) (le_refl 0)
    (Nat.le_succ (p + 1))

/-- The first native interval-sequence map is the original last-row inclusion. -/
theorem productTotalFinitePrefixSequence_f (p : ℕ) :
    (ε₁ p).hom ≫ j p = (S p).f ≫ (ε₂ p).hom := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  rw [← intervalQuotientSequence_f]
  simpa only [productTotalFinitePrefixLastRow] using
    productTotalTailIntervalQuotientIso_naturality M hneg
      (mk₁ (u p)) (mk₁ (g (p + 2)))
      ((mapFunctorArrows (OrderDual ℤ) 0 1 0 2 2).app (D p))

/-- The last native interval-sequence map is the original interval prefix cutoff. -/
theorem productTotalFinitePrefixSequence_g (p : ℕ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    (ε₂ p).hom ≫ ρ p = (S p).g ≫ (ε₃ p).hom := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  rw [← intervalQuotientSequence_g]
  exact productTotalTailIntervalQuotientIso_naturality M hneg
    (mk₁ (g (p + 2))) (mk₁ (g (p + 1)))
    ((mapFunctorArrows (OrderDual ℤ) 0 2 1 2 2).app (D p))

/-- The actual original last-row inclusion has zero composite with the prefix cutoff. -/
theorem productTotalFinitePrefixSequence_comp_zero (p : ℕ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    j p ≫ ρ p = 0 := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  apply (cancel_epi (ε₁ p).hom).1
  simp only [comp_zero]
  calc
    (ε₁ p).hom ≫ (j p ≫ ρ p) = ((ε₁ p).hom ≫ j p) ≫ ρ p :=
      (Category.assoc _ _ _).symm
    _ = ((S p).f ≫ (ε₂ p).hom) ≫ ρ p := by rw [productTotalFinitePrefixSequence_f]
    _ = (S p).f ≫ ((ε₂ p).hom ≫ ρ p) := Category.assoc _ _ _
    _ = (S p).f ≫ ((S p).g ≫ (ε₃ p).hom) := by
      rw [productTotalFinitePrefixSequence_g]
    _ = 0 := by rw [← Category.assoc, (S p).zero, zero_comp]

/-- The native monic-diagram sequence earns short exactness of the actual prefix maps. -/
theorem productTotalFinitePrefixSequence_shortExact (p : ℕ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    (ShortComplex.mk (j p) (ρ p)
      (productTotalFinitePrefixSequence_comp_zero M hneg p)).ShortExact := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  let T := ShortComplex.mk (j p) (ρ p)
    (productTotalFinitePrefixSequence_comp_zero M hneg p)
  let e : S p ≅ T := ShortComplex.isoMk (ε₁ p) (ε₂ p) (ε₃ p)
    (productTotalFinitePrefixSequence_f M hneg p)
    (productTotalFinitePrefixSequence_g M hneg p)
  exact ShortComplex.shortExact_of_iso e
    (intervalQuotientSequence_shortExact F
      (fun {_ _} f => productTotalNativeTailFunctor_map_mono M hneg f) (D p))

/-- The native boundary of the actual prefix sequence is the existing original prefix boundary. -/
theorem productTotalFinitePrefixSequence_δ (p : ℕ) (n : ℤ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    (productTotalFinitePrefixSequence_shortExact M hneg p).δ n (n + 1) (by rfl) =
      productTotalFinitePrefixBoundary M hneg p n := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  let T := ShortComplex.mk (j p) (ρ p)
    (productTotalFinitePrefixSequence_comp_zero M hneg p)
  let hS := intervalQuotientSequence_shortExact F
    (fun {_ _} f => productTotalNativeTailFunctor_map_mono M hneg f) (D p)
  let hT : T.ShortExact := productTotalFinitePrefixSequence_shortExact M hneg p
  let e : S p ≅ T := ShortComplex.isoMk (ε₁ p) (ε₂ p) (ε₃ p)
    (productTotalFinitePrefixSequence_f M hneg p)
    (productTotalFinitePrefixSequence_g M hneg p)
  have h := HomologicalComplex.HomologySequence.δ_naturality e.hom hS hT
    n (n + 1) (by rfl)
  change hS.δ n (n + 1) (by rfl) ≫ homologyMap (ε₁ p).hom (n + 1) =
    homologyMap (ε₃ p).hom n ≫ hT.δ n (n + 1) (by rfl) at h
  apply (cancel_epi (homologyMap (ε₃ p).hom n)).1
  change homologyMap (ε₃ p).hom n ≫ hT.δ n (n + 1) (by rfl) =
    homologyMap (ε₃ p).hom n ≫ (homologyMap (ε₃ p).inv n ≫
      hS.δ n (n + 1) (by rfl) ≫ homologyMap (ε₁ p).hom (n + 1))
  calc
    _ = hS.δ n (n + 1) (by rfl) ≫ homologyMap (ε₁ p).hom (n + 1) := h.symm
    _ = (homologyMap (ε₃ p).hom n ≫ homologyMap (ε₃ p).inv n) ≫
        (hS.δ n (n + 1) (by rfl) ≫ homologyMap (ε₁ p).hom (n + 1)) := by
      rw [← homologyMap_comp, Iso.hom_inv_id, homologyMap_id, Category.id_comp]
    _ = _ := Category.assoc _ _ _

/-- The actual prefix cutoff kills the original connecting map. -/
theorem productTotalFinitePrefixSequence_comp_δ (p : ℕ) (n : ℤ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    homologyMap (ρ p) n ≫ productTotalFinitePrefixBoundary M hneg p n = 0 := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  simpa only [productTotalFinitePrefixSequence_δ] using
    (productTotalFinitePrefixSequence_shortExact M hneg p).comp_δ n (n + 1) (by rfl)

/-- The original prefix boundary kills the next actual last-row inclusion. -/
theorem productTotalFinitePrefixSequence_δ_comp (p : ℕ) (n : ℤ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    productTotalFinitePrefixBoundary M hneg p n ≫ homologyMap (j p) (n + 1) = 0 := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  simpa only [productTotalFinitePrefixSequence_δ] using
    (productTotalFinitePrefixSequence_shortExact M hneg p).δ_comp n (n + 1) (by rfl)

/-- The last-row and original cutoff homology maps occupy the native exact middle position. -/
theorem productTotalFinitePrefixSequence_homology_exact₂ (p : ℕ) (n : ℤ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    (ShortComplex.mk (homologyMap (j p) n) (homologyMap (ρ p) n)
      (by rw [← homologyMap_comp, productTotalFinitePrefixSequence_comp_zero,
        homologyMap_zero])).Exact := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  exact (productTotalFinitePrefixSequence_shortExact M hneg p).homology_exact₂ n

/-- The original prefix cutoff and boundary occupy the native exact third position. -/
theorem productTotalFinitePrefixSequence_homology_exact₃ (p : ℕ) (n : ℤ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    (ShortComplex.mk (homologyMap (ρ p) n) (productTotalFinitePrefixBoundary M hneg p n)
      (productTotalFinitePrefixSequence_comp_δ M hneg p n)).Exact := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  simpa only [productTotalFinitePrefixSequence_δ] using
    (productTotalFinitePrefixSequence_shortExact M hneg p).homology_exact₃ n (n + 1) (by rfl)

/-- The original prefix boundary and next last-row map occupy the native exact first position. -/
theorem productTotalFinitePrefixSequence_homology_exact₁ (p : ℕ) (n : ℤ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    (ShortComplex.mk (productTotalFinitePrefixBoundary M hneg p n)
      (homologyMap (j p) (n + 1))
      (productTotalFinitePrefixSequence_δ_comp M hneg p n)).Exact := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  simpa only [productTotalFinitePrefixSequence_δ] using
    (productTotalFinitePrefixSequence_shortExact M hneg p).homology_exact₁ n (n + 1) (by rfl)

end HomologicalComplex₂
