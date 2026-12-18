/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CountableProductTail
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# The exact sequence and connecting map of a product prefix

The original projection onto a computed finite prefix gives the short exact
sequence from its native tail kernel to the original complex and then the
prefix complex. Each component projection has its specified zero extension
as a section. These sections need not commute with the differentials.

The connecting homomorphism is represented by applying the original
differential to the zero extension of a prefix cycle and lifting that result
to the actual tail kernel. Restriction between two prefixes gives the native
naturality square for these connecting maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I}
  (K : HomologicalComplex C c) (X : I → ℕ → C)
  [∀ i, HasProduct (X i)] (χ : ∀ i, K.X i ≅ ∏ᶜ X i)
  (b : ∀ i j n, X i n ⟶ X j n)
  (a : ∀ i j n, (k : Fin n) → X i k.val ⟶ X j n)
  (hrow : ∀ i j n, K.d i j ≫ (χ j).hom ≫ Pi.π (X j) n =
    (χ i).hom ≫ (Pi.π (X i) n ≫ b i j n +
      ∑ k : Fin n, Pi.π (X i) k.val ≫ a i j n k))
  (N : ℕ) [∀ i, HasProduct (fun k : Fin N => X i k.val)]

local notation "Q" => countableProductPrefix K X χ b a hrow N
local notation "p" => countableProductPrefixProjection K X χ b a hrow N
local notation "T" => kernel p
local notation "κ" => kernel.ι p
local notation "s" i => productPrefixSection K X χ N i

/-- The chosen zero extension splits each original component projection. -/
def productPrefixComponentSplit (i : I) :
    SplitEpi (productPrefixProjection K X χ N i) where
  section_ := s i
  id := by
    change (Pi.finitePrefixSection N (X i) ≫ (χ i).inv) ≫
      ((χ i).hom ≫ Pi.finitePrefixProjection N (X i)) = _
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
      Pi.finitePrefixSection_projection N (X i)

/-- The specified component section retains the original cochain projection. -/
@[reassoc (attr := simp)]
theorem productPrefixSection_projection_f (i : I) : s i ≫ p.f i = 𝟙 _ :=
  (productPrefixComponentSplit K X χ N i).id

/-- The components are split epic through their original zero extensions. -/
instance countableProductPrefixProjection_component_isSplitEpi (i : I) :
    IsSplitEpi (p.f i) :=
  IsSplitEpi.mk' (productPrefixComponentSplit K X χ N i)

/-- The original component splitting proves epicity, without a chain section. -/
theorem countableProductPrefixProjection_component_epi (i : I) : Epi (p.f i) :=
  (productPrefixComponentSplit K X χ N i).epi

/-- The tail, original complex and computed prefix form the native kernel sequence. -/
abbrev countableProductPrefixSequence : ShortComplex (HomologicalComplex C c) :=
  ShortComplex.kernelSequence p

/-- The actual product-prefix kernel sequence is short exact. -/
theorem countableProductPrefixSequence_shortExact :
    (countableProductPrefixSequence K X χ b a hrow N).ShortExact where
  exact := ShortComplex.kernelSequence_exact p
  mono_f := inferInstanceAs (Mono κ)
  epi_g := inferInstanceAs (Epi p)

/-- Every original component retains the native kernel, projection and exactness. -/
theorem countableProductPrefixSequence_component_shortExact (i : I) :
    ((countableProductPrefixSequence K X χ b a hrow N).map (eval C c i)).ShortExact :=
  (shortExact_iff_degreewise_shortExact _).mp
    (countableProductPrefixSequence_shortExact K X χ b a hrow N) i

/-- The differential of a zero-extended prefix cycle lies in the actual tail kernel. -/
theorem countableProductPrefixExtendedBoundary_zero {A : C} (i j : I)
    (x : A ⟶ Q.X i) (hx : x ≫ Q.d i j = 0) :
    (x ≫ s i ≫ K.d i j) ≫ p.f j = 0 := by
  simp only [Category.assoc]
  rw [← p.comm i j, productPrefixSection_projection_f_assoc, Category.id_comp, hx]

/-- Lift the differential of the specified zero extension to the native tail component. -/
def countableProductPrefixBoundaryLift {A : C} (i j : I)
    (x : A ⟶ Q.X i) (hx : x ≫ Q.d i j = 0) : A ⟶ T.X j := by
  let h := countableProductPrefixSequence_component_shortExact K X χ b a hrow N j
  letI := h.mono_f
  exact h.exact.lift (x ≫ s i ≫ K.d i j)
    (countableProductPrefixExtendedBoundary_zero K X χ b a hrow N i j x hx)

/-- The tail lift retains the original differential of the zero extension. -/
@[reassoc (attr := simp)]
theorem countableProductPrefixBoundaryLift_ι {A : C} (i j : I)
    (x : A ⟶ Q.X i) (hx : x ≫ Q.d i j = 0) :
    countableProductPrefixBoundaryLift K X χ b a hrow N i j x hx ≫ κ.f j =
      x ≫ s i ≫ K.d i j := by
  let h := countableProductPrefixSequence_component_shortExact K X χ b a hrow N j
  letI := h.mono_f
  exact h.exact.lift_f (x ≫ s i ≫ K.d i j)
    (countableProductPrefixExtendedBoundary_zero K X χ b a hrow N i j x hx)

/-- The original square-zero differential makes the lifted tail boundary a cycle. -/
theorem countableProductPrefixBoundaryLift_cycle {A : C} (i j k : I)
    (x : A ⟶ Q.X i) (hx : x ≫ Q.d i j = 0) :
    countableProductPrefixBoundaryLift K X χ b a hrow N i j x hx ≫ T.d j k = 0 := by
  letI : Mono (κ.f k) :=
    (countableProductPrefixSequence_component_shortExact K X χ b a hrow N k).mono_f
  apply (cancel_mono (κ.f k)).1
  rw [zero_comp, Category.assoc, ← κ.comm j k, ← Category.assoc,
    countableProductPrefixBoundaryLift_ι]
  simp only [Category.assoc, K.d_comp_d, comp_zero]

/-- The native connecting map of the actual tail-prefix short exact sequence. -/
def countableProductPrefixConnecting (i j : I) (hij : c.Rel i j) :
    Q.homology i ⟶ T.homology j :=
  (countableProductPrefixSequence_shortExact K X χ b a hrow N).δ i j hij

/-- Original homology classes that lift to the whole complex have zero connecting image. -/
@[reassoc (attr := simp)]
theorem countableProductPrefix_comp_connecting (i j : I) (hij : c.Rel i j) :
    homologyMap p i ≫ countableProductPrefixConnecting K X χ b a hrow N i j hij = 0 :=
  (countableProductPrefixSequence_shortExact K X χ b a hrow N).comp_δ i j hij

/-- The connecting class becomes zero under the original tail inclusion. -/
@[reassoc (attr := simp)]
theorem countableProductPrefixConnecting_comp (i j : I) (hij : c.Rel i j) :
    countableProductPrefixConnecting K X χ b a hrow N i j hij ≫ homologyMap κ j = 0 :=
  (countableProductPrefixSequence_shortExact K X χ b a hrow N).δ_comp i j hij

/-- The connecting homomorphism sends an original prefix cycle to the class of the
differential of its specified zero extension, in the actual tail kernel. -/
theorem countableProductPrefixConnecting_eq_zeroExtension {A : C}
    (i j : I) (hij : c.Rel i j) (x : A ⟶ Q.X i) (hx : x ≫ Q.d i j = 0) :
    Q.liftCycles x j (c.next_eq' hij) hx ≫ Q.homologyπ i ≫
        countableProductPrefixConnecting K X χ b a hrow N i j hij =
      T.liftCycles (countableProductPrefixBoundaryLift K X χ b a hrow N i j x hx)
          (c.next j) rfl
          (countableProductPrefixBoundaryLift_cycle K X χ b a hrow N i j (c.next j) x hx) ≫
        T.homologyπ j := by
  apply (countableProductPrefixSequence_shortExact K X χ b a hrow N).δ_eq
    i j hij x hx (x ≫ s i) _
    (countableProductPrefixBoundaryLift K X χ b a hrow N i j x hx)
    (countableProductPrefixBoundaryLift_ι K X χ b a hrow N i j x hx) (c.next j) rfl
  rw [Category.assoc, productPrefixSection_projection_f, Category.comp_id]

section Restriction

variable (M : ℕ) [∀ i, HasProduct (fun k : Fin M => X i k.val)] (hNM : N ≤ M)

/-- Restriction from a larger prefix gives the original map of tail-prefix sequences. -/
def countableProductPrefixSequenceMap :
    countableProductPrefixSequence K X χ b a hrow M ⟶
      countableProductPrefixSequence K X χ b a hrow N where
  τ₁ := countableProductTailMap K X χ b a hrow N M hNM
  τ₂ := 𝟙 K
  τ₃ := countableProductPrefixRestriction K X χ b a hrow N M hNM
  comm₁₂ := by
    simpa only [Category.comp_id] using
      countableProductTailMap_ι K X χ b a hrow N M hNM
  comm₂₃ := by
    simpa only [Category.id_comp] using
      (countableProductPrefixProjection_restriction K X χ b a hrow N M hNM).symm

/-- The same original prefix restriction and tail inclusion commute with the native
connecting homomorphisms at every pair of related complex indices. -/
@[reassoc]
theorem countableProductPrefixConnecting_naturality (i j : I) (hij : c.Rel i j) :
    homologyMap (countableProductPrefixRestriction K X χ b a hrow N M hNM) i ≫
        countableProductPrefixConnecting K X χ b a hrow N i j hij =
      countableProductPrefixConnecting K X χ b a hrow M i j hij ≫
        homologyMap (countableProductTailMap K X χ b a hrow N M hNM) j :=
  (HomologySequence.δ_naturality
    (countableProductPrefixSequenceMap K X χ b a hrow N M hNM)
    (countableProductPrefixSequence_shortExact K X χ b a hrow M)
    (countableProductPrefixSequence_shortExact K X χ b a hrow N) i j hij).symm

end Restriction

end HomologicalComplex
