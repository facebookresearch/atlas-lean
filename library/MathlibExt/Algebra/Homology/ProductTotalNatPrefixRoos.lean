/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalPrefixLimit
public import MathlibExt.Algebra.Homology.ProductTotalHomologyFiltration
public import MathlibExt.Algebra.Homology.SequentialComplexRoos
public import Mathlib.CategoryTheory.Limits.Final
public meta import Mathlib.Tactic

/-!
# The original product total in the natural-prefix Roos sequence

The natural depth embedding is initial. Restricting the original limiting
integer-prefix cone along it gives the same total as the natural-prefix limit.
Actual finite-prefix zero extensions give sections in each degree; they need
not be cochain sections. These sections make the original Roos difference epic.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Limits

/-- Embed natural inverse-tower depths into the original dual integer depths. -/
def nonnegativePrefixEmbedding : ℕᵒᵖ ⥤ OrderDual ℤ where
  obj n := ((unop n : ℕ) : ℤ)
  map {n m} f := homOfLE (by
    have h := leOfHom f.unop
    change ((unop m : ℕ) : ℤ) ≤ ((unop n : ℕ) : ℤ)
    omega)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Every original integer depth receives natural depths, and those depths
are connected by the actual ordered transition maps. -/
instance nonnegativePrefixEmbedding_initial : nonnegativePrefixEmbedding.Initial where
  out z := by
    have hz : nonnegativePrefixEmbedding.obj (op (z : ℤ).toNat) ⟶ z :=
      homOfLE (by change (z : ℤ) ≤ ((z : ℤ).toNat : ℤ); omega)
    letI : Nonempty (CostructuredArrow nonnegativePrefixEmbedding z) :=
      ⟨CostructuredArrow.mk hz⟩
    apply isConnected_of_zigzag
    refine fun a b => ⟨[b], ?_⟩
    simp only [List.isChain_cons_cons, Zag, List.isChain_singleton, and_true,
      ne_eq, not_false_eq_true, List.getLast_cons, List.getLast_singleton', reduceCtorEq]
    by_cases h : unop a.left ≤ unop b.left
    · right
      exact ⟨CostructuredArrow.homMk (homOfLE h).op (Subsingleton.elim _ _)⟩
    · left
      have h' : unop b.left ≤ unop a.left := le_of_not_ge h
      exact ⟨CostructuredArrow.homMk (homOfLE h').op (Subsingleton.elim _ _)⟩

end CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

local instance natPrefixFamily_hasProduct (i : ℤ) : HasProduct (productTotalNatFamily M i) :=
  productTotalNatHasProduct M hneg i

local notation "K" => (M.total (.down ℤ)).unop
local notation "χ" i => productTotalNatTermIso M hneg i

/-- The actual prefix tower restricted to natural depths. -/
def productTotalNatPrefixFunctor : ℕᵒᵖ ⥤ HomologicalComplex C (ComplexShape.down ℤ).symm :=
  nonnegativePrefixEmbedding ⋙ productTotalNativePrefixFunctor M hneg

/-- The natural-depth cone retains the same original total and prefix maps. -/
def productTotalNatPrefixCone : Cone (productTotalNatPrefixFunctor M hneg) :=
  (productTotalNativePrefixCone M hneg).whisker nonnegativePrefixEmbedding

/-- Every natural cone leg is the original finite-prefix projection. -/
@[simp]
theorem productTotalNatPrefixCone_π_app (n : ℕ) :
    (productTotalNatPrefixCone M hneg).π.app (op n) =
      productTotalPrefixProjection M hneg n := rfl

/-- Initial restriction preserves the original limiting complex cone. -/
def productTotalNatPrefixConeIsLimit : IsLimit (productTotalNatPrefixCone M hneg) :=
  (Functor.Initial.isLimitWhiskerEquiv nonnegativePrefixEmbedding
    (productTotalNativePrefixCone M hneg)).symm (productTotalNativePrefixConeIsLimit M hneg)

instance productTotalNatPrefixFunctor_hasLimit : HasLimit (productTotalNatPrefixFunctor M hneg) :=
  HasLimit.mk ⟨productTotalNatPrefixCone M hneg, productTotalNatPrefixConeIsLimit M hneg⟩

/-- The natural-prefix limit is the same original chosen product total. -/
def productTotalNatPrefixLimitIso : limit (productTotalNatPrefixFunctor M hneg) ≅ K :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _)
    (productTotalNatPrefixConeIsLimit M hneg)

/-- The inverse chart has exactly the original cochain prefix projections. -/
@[reassoc (attr := simp)]
theorem productTotalNatPrefixLimitIso_inv_projection (n : ℕ) :
    (productTotalNatPrefixLimitIso M hneg).inv ≫
        limit.π (productTotalNatPrefixFunctor M hneg) (op n) =
      productTotalPrefixProjection M hneg n :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ (op n)

/-- Zero extension to the original total, followed by the larger prefix,
gives the actual degreewise section of a successor prefix transition. -/
def productTotalNatPrefixSection (n : ℕ) (i : ℤ) :
    ((productTotalNatPrefixFunctor M hneg).obj (op n)).X i ⟶
      ((productTotalNatPrefixFunctor M hneg).obj (op (n + 1))).X i :=
  Pi.finitePrefixSection n (productTotalNatFamily M i) ≫ (χ i).inv ≫
    (productTotalPrefixProjection M hneg (n + 1)).f i

/-- The constructed degreewise sections retain the original transition maps. -/
theorem productTotalNatPrefixSection_transition (n : ℕ) (i : ℤ) :
    productTotalNatPrefixSection M hneg n i ≫
        ((productTotalNatPrefixFunctor M hneg).map (homOfLE (Nat.le_succ n)).op).f i = 𝟙 _ := by
  have h := (productTotalNatPrefixCone M hneg).w (homOfLE (Nat.le_succ n)).op
  rw [productTotalNatPrefixCone_π_app, productTotalNatPrefixCone_π_app] at h
  have hi : (productTotalPrefixProjection M hneg (n + 1)).f i ≫
      ((productTotalNatPrefixFunctor M hneg).map (homOfLE (Nat.le_succ n)).op).f i =
      (productTotalPrefixProjection M hneg n).f i := by
    simpa only [HomologicalComplex.comp_f] using
      congrArg (fun f : K ⟶ (productTotalNatPrefixFunctor M hneg).obj (op n) => f.f i) h
  unfold productTotalNatPrefixSection
  rw [Category.assoc, Category.assoc, hi]
  change Pi.finitePrefixSection n (productTotalNatFamily M i) ≫ (χ i).inv ≫
      ((χ i).hom ≫ Pi.finitePrefixProjection n (productTotalNatFamily M i)) = 𝟙 _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact Pi.finitePrefixSection_projection n (productTotalNatFamily M i)

/-- Each original natural-prefix transition component has its constructed graded section. -/
def productTotalNatPrefixTransitionSplitEpi (n : ℕ) (i : ℤ) :
    SplitEpi (((productTotalNatPrefixFunctor M hneg).map (homOfLE (Nat.le_succ n)).op).f i) where
  section_ := productTotalNatPrefixSection M hneg n i
  id := productTotalNatPrefixSection_transition M hneg n i

/-- The actual original prefix transition components are epimorphisms. -/
theorem productTotalNatPrefixTransition_epi (n : ℕ) (i : ℤ) :
    Epi (((productTotalNatPrefixFunctor M hneg).map (homOfLE (Nat.le_succ n)).op).f i) :=
  (productTotalNatPrefixTransitionSplitEpi M hneg n i).epi

section Roos

variable [HasCountableProducts C]

attribute [local instance] HomologicalComplex.complexCountableProductsForRoos

/-- Actual original prefix transition sections make the complex Roos difference epic. -/
theorem productTotalNatPrefixDifference_epi :
    Epi (sequentialDifference (productTotalNatPrefixFunctor M hneg)) :=
  HomologicalComplex.epi_sequentialDifference_of_degreewise_sections
    (productTotalNatPrefixFunctor M hneg) (productTotalNatPrefixSection M hneg)
    (productTotalNatPrefixSection_transition M hneg)

/-- The native Roos sequence computes the actual original natural-prefix limit. -/
def productTotalNatPrefixRoosShortExact :
    (sequentialLimitShortComplex (productTotalNatPrefixFunctor M hneg)).ShortExact :=
  HomologicalComplex.sequentialComplexRoosShortExact (productTotalNatPrefixFunctor M hneg)
    (productTotalNatPrefixSection M hneg) (productTotalNatPrefixSection_transition M hneg)

end Roos

end HomologicalComplex₂
