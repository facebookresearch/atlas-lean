/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientProducts
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Coefficient exactness in actual product-complex models

The three cochain complexes and their maps are the actual supplied models.
Each degree is identified with the prescribed product of coefficient cells,
and the two original maps have their componentwise product formulas. Exact
products and short exactness of every coefficient cell then earn short
exactness of the cochain sequence. Actual cell splittings provide an alternative
which does not require exact products.

The term isomorphisms normalize underlying modules, not derived outcomes.
Cell exactness must be established, for example by flat ground tensor terms or
an actual split coefficient sequence; it is not automatic for arbitrary tensor
factors. The resulting connecting map is the native snake map.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v w

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
    {I : Type w} [HasProducts.{w} C]

/-- The actual degreewise sequence is isomorphic to its prescribed product cell sequence. -/
def coefficientProductDegreeIso (S : ShortComplex (CochainComplex C ℤ))
    (cells : ℤ → I → ShortComplex C)
    (e₁ : ∀ n, S.X₁.X n ≅ ∏ᶜ (fun i => (cells n i).X₁))
    (e₂ : ∀ n, S.X₂.X n ≅ ∏ᶜ (fun i => (cells n i).X₂))
    (e₃ : ∀ n, S.X₃.X n ≅ ∏ᶜ (fun i => (cells n i).X₃))
    (hf : ∀ n, S.f.f n ≫ (e₂ n).hom = (e₁ n).hom ≫ Limits.Pi.map (fun i => (cells n i).f))
    (hg : ∀ n, S.g.f n ≫ (e₃ n).hom = (e₂ n).hom ≫ Limits.Pi.map (fun i => (cells n i).g))
    (n : ℤ) :
    S.map (eval C (.up ℤ) n) ≅ ShortComplex.coefficientPi (cells n) :=
  ShortComplex.isoMk (e₁ n) (e₂ n) (e₃ n) (hf n).symm (hg n).symm

/-- Exact products and actual cell short exactness prove short exactness of the product-model sequence. -/
theorem coefficientProduct_shortExact (S : ShortComplex (CochainComplex C ℤ))
    (cells : ℤ → I → ShortComplex C)
    (e₁ : ∀ n, S.X₁.X n ≅ ∏ᶜ (fun i => (cells n i).X₁))
    (e₂ : ∀ n, S.X₂.X n ≅ ∏ᶜ (fun i => (cells n i).X₂))
    (e₃ : ∀ n, S.X₃.X n ≅ ∏ᶜ (fun i => (cells n i).X₃))
    (hf : ∀ n, S.f.f n ≫ (e₂ n).hom = (e₁ n).hom ≫ Limits.Pi.map (fun i => (cells n i).f))
    (hg : ∀ n, S.g.f n ≫ (e₃ n).hom = (e₂ n).hom ≫ Limits.Pi.map (fun i => (cells n i).g))
    (hcells : ∀ n i, (cells n i).ShortExact)
    [HasExactLimitsOfShape (Discrete I) C] : S.ShortExact := by
  apply (shortExact_iff_degreewise_shortExact S).2
  intro n
  exact ShortComplex.shortExact_of_iso
    (coefficientProductDegreeIso S cells e₁ e₂ e₃ hf hg n).symm
    (ShortComplex.coefficientPi_shortExact (cells n) (hcells n))

/-- Supplied cell splittings earn the product-model short exact sequence without AB4Star. -/
theorem coefficientProduct_shortExact_of_splittings (S : ShortComplex (CochainComplex C ℤ))
    (cells : ℤ → I → ShortComplex C)
    (e₁ : ∀ n, S.X₁.X n ≅ ∏ᶜ (fun i => (cells n i).X₁))
    (e₂ : ∀ n, S.X₂.X n ≅ ∏ᶜ (fun i => (cells n i).X₂))
    (e₃ : ∀ n, S.X₃.X n ≅ ∏ᶜ (fun i => (cells n i).X₃))
    (hf : ∀ n, S.f.f n ≫ (e₂ n).hom = (e₁ n).hom ≫ Limits.Pi.map (fun i => (cells n i).f))
    (hg : ∀ n, S.g.f n ≫ (e₃ n).hom = (e₂ n).hom ≫ Limits.Pi.map (fun i => (cells n i).g))
    (splittings : ∀ n i, (cells n i).Splitting) : S.ShortExact := by
  apply (shortExact_iff_degreewise_shortExact S).2
  intro n
  exact ShortComplex.shortExact_of_iso
    (coefficientProductDegreeIso S cells e₁ e₂ e₃ hf hg n).symm
    (ShortComplex.coefficientPi_shortExact_of_splitting (cells n) (splittings n))

/-- The cohomological connecting map of the actual product short exact sequence has degree n to n+1. -/
def coefficientProductConnecting (S : ShortComplex (CochainComplex C ℤ))
    (hS : S.ShortExact) (n : ℤ) : S.X₃.homology n ⟶ S.X₁.homology (n + 1) :=
  hS.δ n (n + 1) (by rfl)

/-- The connecting map is natural: for a map `φ` of short exact sequences of cochain complexes, the
connecting map of `S` followed by the map induced by `φ.τ₁` is the map induced by `φ.τ₃` followed by
the connecting map of `T`. -/
@[reassoc]
theorem coefficientProductConnecting_naturality {S T : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) (n : ℤ) :
    coefficientProductConnecting S hS n ≫ homologyMap φ.τ₁ (n + 1) =
      homologyMap φ.τ₃ n ≫ coefficientProductConnecting T hT n :=
  HomologySequence.δ_naturality φ hS hT n (n + 1) (by rfl)

/-- The native middle homology window is exact for the actual product sequence. -/
theorem coefficientProduct_homology_exact (S : ShortComplex (CochainComplex C ℤ))
    (hS : S.ShortExact) (n : ℤ) :
    (S.map (homologyFunctor C (.up ℤ) n)).Exact :=
  hS.homology_exact₂ n

/-- The actual homology class of a cohomological product-model cycle. -/
def coefficientProductCycleClass (K : CochainComplex C ℤ) (n : ℤ) {A : C}
    (a : A ⟶ K.X n) (ha : a ≫ K.d n (n + 1) = 0) : A ⟶ K.homology n :=
  K.liftCycles a (n + 1)
    ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk n (n + 1) rfl)) ha ≫ K.homologyπ n

/-- A raw product reader killing incoming boundaries descends through the original quotient. -/
def coefficientProductClassReadout (K : CochainComplex C ℤ) (n : ℤ) {A : C}
    (r : K.X n ⟶ A) (hr : K.d ((ComplexShape.up ℤ).prev n) n ≫ r = 0) :
    K.homology n ⟶ A :=
  (K.sc n).descHomology (K.iCycles n ≫ r) (by
    rw [← Category.assoc]
    change (K.toCycles ((ComplexShape.up ℤ).prev n) n ≫ K.iCycles n) ≫ r = 0
    rw [K.toCycles_i]
    exact hr)

/-- The original cycle quotient evaluates through the descended raw product reader. -/
@[reassoc]
theorem coefficientProductCycleClass_readout (K : CochainComplex C ℤ) (n : ℤ) {A B : C}
    (a : A ⟶ K.X n) (ha : a ≫ K.d n (n + 1) = 0)
    (r : K.X n ⟶ B) (hr : K.d ((ComplexShape.up ℤ).prev n) n ≫ r = 0) :
    coefficientProductCycleClass K n a ha ≫ coefficientProductClassReadout K n r hr = a ≫ r := by
  have hNext : (ComplexShape.up ℤ).next n = n + 1 :=
    (ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk n (n + 1) rfl)
  let x : A ⟶ K.cycles n := K.liftCycles a (n + 1) hNext ha
  have hRead : K.homologyπ n ≫ coefficientProductClassReadout K n r hr =
      K.iCycles n ≫ r := by
    dsimp only [coefficientProductClassReadout]
    change (K.sc n).homologyπ ≫ _ = K.iCycles n ≫ r
    exact (K.sc n).π_descHomology _ _
  have hCycle : x ≫ K.iCycles n = a := K.liftCycles_i a (n + 1) hNext ha
  change (x ≫ K.homologyπ n) ≫ coefficientProductClassReadout K n r hr = a ≫ r
  rw [Category.assoc, hRead, ← Category.assoc, hCycle]

/-- A real right cycle, middle lift and divided boundary calculate the product connecting class. -/
theorem coefficientProductConnecting_cycleClass (S : ShortComplex (CochainComplex C ℤ))
    (hS : S.ShortExact) (n : ℤ) {A : C}
    (a₃ : A ⟶ S.X₃.X n) (ha₃ : a₃ ≫ S.X₃.d n (n + 1) = 0)
    (a₂ : A ⟶ S.X₂.X n) (ha₂ : a₂ ≫ S.g.f n = a₃)
    (a₁ : A ⟶ S.X₁.X (n + 1)) (ha₁ : a₁ ≫ S.f.f (n + 1) = a₂ ≫ S.X₂.d n (n + 1))
    (hc₁ : a₁ ≫ S.X₁.d (n + 1) (n + 2) = 0) :
    coefficientProductCycleClass S.X₃ n a₃ ha₃ ≫ coefficientProductConnecting S hS n =
      coefficientProductCycleClass S.X₁ (n + 1) a₁ (by
        have hDegree : (n + 1) + 1 = n + 2 := add_assoc n 1 1
        rw [hDegree]
        exact hc₁) := by
  have hDegree : (n + 1) + 1 = n + 2 := add_assoc n 1 1
  have hCycle : a₁ ≫ S.X₁.d (n + 1) ((n + 1) + 1) = 0 := by
    rw [hDegree]
    exact hc₁
  have hRel : (ComplexShape.up ℤ).Rel n (n + 1) := ComplexShape.up_mk n (n + 1) rfl
  have hNext₃ : (ComplexShape.up ℤ).next n = n + 1 := (ComplexShape.up ℤ).next_eq' hRel
  have hNext₁ : (ComplexShape.up ℤ).next (n + 1) = (n + 1) + 1 :=
    (ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (n + 1) ((n + 1) + 1) rfl)
  let x₃ : A ⟶ S.X₃.cycles n := S.X₃.liftCycles a₃ (n + 1) hNext₃ ha₃
  let x₁ : A ⟶ S.X₁.cycles (n + 1) := S.X₁.liftCycles a₁ ((n + 1) + 1) hNext₁ hCycle
  have hδ : x₃ ≫ S.X₃.homologyπ n ≫ hS.δ n (n + 1) hRel =
      x₁ ≫ S.X₁.homologyπ (n + 1) :=
    hS.δ_eq n (n + 1) hRel a₃ ha₃ a₂ ha₂ a₁ ha₁ ((n + 1) + 1) hNext₁
  change (x₃ ≫ S.X₃.homologyπ n) ≫ hS.δ n (n + 1) hRel = x₁ ≫ S.X₁.homologyπ (n + 1)
  exact (Category.assoc x₃ (S.X₃.homologyπ n) (hS.δ n (n + 1) hRel)).trans hδ

end HomologicalComplex
