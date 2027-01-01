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

public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.Canonical
public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.FiniteGram

/-!
# Completely positive maps from finite Gram inequalities

A complex-linear map between nonunital C-star algebras is completely positive
if all its finite coefficient Gram forms are nonnegative. The constructor
preserves the input linear map and uses the canonical source and target orders.
The algebras may be zero, and the finite Gram condition includes size zero.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators CStarAlgebra NNReal

namespace CompletelyPositiveMap

universe uA uB uJ

section QuadraticForm

variable {A : Type uA} [NonUnitalSemiring A] [StarRing A] [Module ℂ A]
variable {B : Type uB} [NonUnitalSemiring B] [StarRing B] [Module ℂ B]

private theorem quadraticForm_map_star_mul_self
    (phi : A →ₗ[ℂ] B) (k : ℕ) (R : CStarMatrix (Fin k) (Fin k) A) (b : Fin k → B) :
    (∑ i : Fin k, ∑ j : Fin k, star (b i) * ((star R * R).map phi) i j * b j) =
      ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k,
        star (b i) * phi (star (R r i) * R r j) * b j := by
  classical
  have hEntry (i j : Fin k) : ((star R * R).map phi) i j =
      ∑ r : Fin k, phi (star (R r i) * R r j) := by
    simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum]
  calc
    (∑ i : Fin k, ∑ j : Fin k, star (b i) * ((star R * R).map phi) i j * b j) =
        ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin k,
          star (b i) * phi (star (R r i) * R r j) * b j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hEntry, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k,
        star (b i) * phi (star (R r i) * R r j) * b j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k,
        star (b i) * phi (star (R r i) * R r j) * b j := Finset.sum_comm

end QuadraticForm

variable {A : Type uA} [NonUnitalCStarAlgebra A]
variable {B : Type uB} [NonUnitalCStarAlgebra B]

section CanonicalGramCriterion

private local instance gramSourceOrder : PartialOrder A := CStarAlgebra.spectralOrder A

private local instance gramSourceStarOrder : StarOrderedRing A :=
  CStarAlgebra.spectralOrderedRing A

private local instance gramTargetOrder : PartialOrder B := CStarAlgebra.spectralOrder B

private local instance gramTargetStarOrder : StarOrderedRing B :=
  CStarAlgebra.spectralOrderedRing B

private theorem map_nonneg_of_finiteGram
    (phi : A →ₗ[ℂ] B)
    (hGram : ∀ (n : ℕ) (a : Fin n → A) (b : Fin n → B),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, star (b i) * phi (star (a i) * a j) * b j)
    (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A) (hM : 0 ≤ M) :
    0 ≤ M.map phi := by
  let : Module ℝ (CStarMatrix (Fin k) (Fin k) A) :=
    Module.complexToReal (CStarMatrix (Fin k) (Fin k) A)
  let : IsScalarTower ℝ (CStarMatrix (Fin k) (Fin k) A)
      (CStarMatrix (Fin k) (Fin k) A) := IsScalarTower.complexToReal
  let : SMulCommClass ℝ (CStarMatrix (Fin k) (Fin k) A)
      (CStarMatrix (Fin k) (Fin k) A) := SMulCommClass.complexToReal
  apply CStarMatrix.nonneg_of_quadraticForm_nonneg (M.map phi)
  intro b
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  rw [hR, quadraticForm_map_star_mul_self]
  exact Finset.sum_nonneg fun r _ => hGram k (fun i => R r i) b

end CanonicalGramCriterion

/-- For nonunital complex C-star algebras A and B, a complex-linear map φ satisfying every finite
Gram inequality ∑ᵢⱼ bᵢ* φ(aᵢ* aⱼ) bⱼ ≥ 0 defines a CP map in canonical spectral orders. Its
linear map is φ; zero algebras and size zero are included. -/
def ofFiniteGram
    (phi : A →ₗ[ℂ] B)
    (hGram : ∀ (n : ℕ) (a : Fin n → A) (b : Fin n → B),
      letI : PartialOrder B := CStarAlgebra.spectralOrder B
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, star (b i) * phi (star (a i) * a j) * b j) :
    Canonical A B := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  letI : PartialOrder B := CStarAlgebra.spectralOrder B
  letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  exact
    { toLinearMap := phi
      map_cstarMatrix_nonneg' := by
        exact map_nonneg_of_finiteGram phi hGram }

/-- For nonunital complex C-star algebras A and B, let φ : A → B be complex-linear and satisfy all
finite Gram inequalities. The underlying linear map of the resulting canonical CP map is
exactly φ. -/
@[simp]
theorem ofFiniteGram_toLinearMap
    (phi : A →ₗ[ℂ] B)
    (hGram : ∀ (n : ℕ) (a : Fin n → A) (b : Fin n → B),
      letI : PartialOrder B := CStarAlgebra.spectralOrder B
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, star (b i) * phi (star (a i) * a j) * b j) :
    letI : PartialOrder A := CStarAlgebra.spectralOrder A
    letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    letI : PartialOrder B := CStarAlgebra.spectralOrder B
    letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
    (ofFiniteGram phi hGram).toLinearMap = phi := rfl

/-- For nonunital complex C-star algebras A and B, a complex-linear map φ satisfying all finite
Gram inequalities, and any a ∈ A, the resulting canonical CP map evaluates to φ(a). -/
@[simp]
theorem ofFiniteGram_apply
    (phi : A →ₗ[ℂ] B)
    (hGram : ∀ (n : ℕ) (a : Fin n → A) (b : Fin n → B),
      letI : PartialOrder B := CStarAlgebra.spectralOrder B
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, star (b i) * phi (star (a i) * a j) * b j)
    (a : A) : ofFiniteGram phi hGram a = phi a := rfl

end CompletelyPositiveMap
