/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.HilbertSumLinear
public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.Basic
public import MathlibExt.Analysis.CStarAlgebra.CStarMatrix.LpPositive

/-!
# Completely positive contraction families and Hilbert sums

Uniformly contractive CP maps from a nonunital C-star algebra into arbitrary
nonunital coefficient algebras give a CP map into their bounded lp∞ family.
For operator-valued coordinates, composition with the coordinate Hilbert
direct-sum representation gives the CP map on the original Hilbert sum.
The family need not be multiplicative or unital. Unit conclusions are stated
separately; empty indices, zero fibres and independent universes are included.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped CStarAlgebra ENNReal

namespace CompletelyPositiveMap

universe uA uI uB uH
variable {I : Type uI}

section NonUnital
variable {A : Type uA} [NonUnitalCStarAlgebra A]

section Family
variable {B : I → Type uB} [∀ i, NonUnitalCStarAlgebra (B i)]

/-- For nonunital C-star algebras A,Bᵢ and CP contractions φᵢ, the family
map a↦(φᵢ(a)) is CP in the original canonical spectral orders. -/
def lpFamily (phi : ∀ i, Canonical A (B i))
    (hBound : ∀ i a, ‖phi i a‖ ≤ ‖a‖) : Canonical A (lp B ∞) := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  letI : PartialOrder (lp B ∞) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (lp B ∞) := CStarAlgebra.spectralOrderedRing _
  exact
    { toLinearMap := lpFamilyLinearMap phi hBound
      map_cstarMatrix_nonneg' := fun k M hM => by
        apply CStarMatrix.nonneg_of_lpCoordinate_nonneg
        intro i
        let : PartialOrder (B i) := CStarAlgebra.spectralOrder _
        let : StarOrderedRing (B i) := CStarAlgebra.spectralOrderedRing _
        have h := (phi i).map_cstarMatrix_nonneg M hM
        have hCoordinate :
            CStarMatrix.lpCoordinate (M.map (lpFamilyLinearMap phi hBound).toFun) i =
              M.map (phi i) := by
          apply CStarMatrix.ext
          intro a b
          rfl
        rw [hCoordinate]
        exact h }

/-- The CP bounded-family map has the original coordinate φᵢ(a). -/
@[simp]
theorem lpFamily_apply (phi : ∀ i, Canonical A (B i))
    (hBound : ∀ i a, ‖phi i a‖ ≤ ‖a‖) (a : A) (i : I) :
    lpFamily phi hBound a i = phi i a := rfl
end Family

section Hilbert
variable {H : I → Type uH}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

/-- Operator-valued CP contractions give a CP map on lp H 2 through the
existing nonunital Hilbert direct sum of coordinate evaluations. -/
def hilbertSum (phi : ∀ i, Canonical A (H i →L[ℂ] H i))
    (hBound : ∀ i a, ‖phi i a‖ ≤ ‖a‖) : Canonical A (lp H 2 →L[ℂ] lp H 2) := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  letI : PartialOrder (lp (fun i => H i →L[ℂ] H i) ∞) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (lp (fun i => H i →L[ℂ] H i) ∞) := CStarAlgebra.spectralOrderedRing _
  letI : PartialOrder (lp H 2 →L[ℂ] lp H 2) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (lp H 2 →L[ℂ] lp H 2) := CStarAlgebra.spectralOrderedRing _
  exact CompletelyPositiveMap.comp
    (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap
      (NonUnitalStarAlgHom.hilbertDirectSum
        (fun i => lp.evalNonUnitalStarAlgHom (B := fun j => H j →L[ℂ] H j) i)))
    (lpFamily phi hBound)

/-- The Hilbert-sum CP map has every original coordinate (Φ(a)z)ᵢ=φᵢ(a)(zᵢ). -/
@[simp]
theorem hilbertSum_apply (phi : ∀ i, Canonical A (H i →L[ℂ] H i))
    (hBound : ∀ i a, ‖phi i a‖ ≤ ‖a‖) (a : A) (z : lp H 2) (i : I) :
    hilbertSum phi hBound a z i = phi i a (z i) := rfl

/-- The underlying linear map is the same canonical Hilbert-sum composition. -/
theorem hilbertSum_toLinearMap (phi : ∀ i, Canonical A (H i →L[ℂ] H i))
    (hBound : ∀ i a, ‖phi i a‖ ≤ ‖a‖) :
    letI : PartialOrder A := CStarAlgebra.spectralOrder A
    letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    letI : PartialOrder (lp H 2 →L[ℂ] lp H 2) := CStarAlgebra.spectralOrder _
    letI : StarOrderedRing (lp H 2 →L[ℂ] lp H 2) := CStarAlgebra.spectralOrderedRing _
    (hilbertSum phi hBound).toLinearMap = hilbertSumLinearMap phi hBound := rfl

/-- If the coordinate maps satisfy `∀ i a, ‖phi i a‖ ≤ ‖a‖` (the hypothesis `hBound`), then the
original Hilbert-sum CP map is contractive at every source element. -/
theorem norm_hilbertSum_apply_le (phi : ∀ i, Canonical A (H i →L[ℂ] H i))
    (hBound : ∀ i a, ‖phi i a‖ ≤ ‖a‖) (a : A) :
    ‖hilbertSum phi hBound a‖ ≤ ‖a‖ :=
  norm_hilbertSumLinearMap_apply_le phi hBound a

/-- Uniformly contractive Hilbert-sum CP maps are continuous. -/
theorem continuous_hilbertSum (phi : ∀ i, Canonical A (H i →L[ℂ] H i))
    (hBound : ∀ i a, ‖phi i a‖ ≤ ‖a‖) : Continuous (hilbertSum phi hBound) :=
  continuous_hilbertSumLinearMap phi hBound
end Hilbert
end NonUnital

section Unit
variable {A : Type uA} [CStarAlgebra A]
variable {H : I → Type uH}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

/-- When the source and coordinate maps are unital, the same bound-based
CP map preserves one. Empty families and zero fibres retain this equality. -/
theorem hilbertSum_one (phi : ∀ i, Canonical A (H i →L[ℂ] H i))
    (hBound : ∀ i a, ‖phi i a‖ ≤ ‖a‖) (hUnit : ∀ i, phi i 1 = 1) :
    hilbertSum phi hBound 1 = 1 := hilbertSumLinearMap_one phi hBound hUnit
end Unit

end CompletelyPositiveMap
