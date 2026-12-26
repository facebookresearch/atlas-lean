/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Perm.CyclicNormElement
public import MathlibExt.Combinatorics.Perm.EulerianCyclicAverage
public import MathlibExt.Combinatorics.Perm.IntegralConvolution
public import Mathlib.Tactic.NormNum

/-!
# Integral convolution at two and the signed cyclic norm

For an arbitrary commutative ring, the signed stable-sort sum for two labels intertwines
the cyclic norm on a word with the fixed-head copy of the stable-sort sum on its tail.
The rotation coefficient identity is an equality of natural sorting-fiber cardinalities.

Reference: J.-L. Loday, *Cyclic Homology*, Grundlehren der mathematischen
Wissenschaften 301, Springer, 1992 (2nd ed. 1998), Section 4.5.
-/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace Equiv.Perm

private abbrev twoLabelSortFiberCard (n : ℕ) (σ : Perm (Fin n)) : ℕ :=
  Fintype.card {f : Fin n → Fin 2 // Tuple.sort f = σ}

private theorem twoLabelSortFiberCard_rat (n : ℕ) (σ : Perm (Fin n)) :
    (twoLabelSortFiberCard n σ : ℚ) = (descentBinomialPolynomial n (descentNumber σ)).eval 2 := by
  unfold twoLabelSortFiberCard
  cases n with
  | zero =>
    letI : Unique {f : Fin 0 → Fin 2 // Tuple.sort f = σ} :=
      { default := ⟨Fin.elim0, Subsingleton.elim _ _⟩
        uniq := fun _ => Subtype.ext (funext fun i => Fin.elim0 i) }
    rw [Fintype.card_unique]
    simp [descentBinomialPolynomial_eq_prod]
  | succ n =>
    rw [card_sortFiber]
    have hn : 0 < n + 1 := Nat.succ_pos n
    have h :=
      descentBinomialPolynomial_eval_succ (n + 1) (descentNumber σ) 1 (descentNumber_lt σ hn)
    have hparam : ((1 : ℕ) : ℚ) + 1 = 2 := by norm_num
    have hdegree : n + 1 + 1 = n + 2 := rfl
    rw [hparam, hdegree] at h
    exact h.symm

private theorem twoLabelSortFiberCard_rotation_sum (n : ℕ) (r₀ : Fin (n + 1)) (π : Perm (Fin n)) :
    (∑ r : Fin (n + 1), twoLabelSortFiberCard (n + 1)
      ((finRotate (n + 1) ^ r₀.val * headFixingHom n π) * (finRotate (n + 1) ^ r.val)⁻¹)) =
      2 * twoLabelSortFiberCard n π := by
  apply Nat.cast_injective (R := ℚ)
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, twoLabelSortFiberCard_rat] using
    descentBinomial_rotation_average_two_inverse n r₀ π

universe u

variable (R : Type u) [CommRing R]

private theorem sign_cancel_rotation (n : ℕ) (σ : Perm (Fin (n + 1))) (r : Fin (n + 1)) :
    (((σ * (finRotate (n + 1) ^ r.val)⁻¹).sign : ℤ) : R) *
      (((finRotate (n + 1) ^ r.val).sign : ℤ) : R) = ((σ.sign : ℤ) : R) := by
  have h : (σ * (finRotate (n + 1) ^ r.val)⁻¹) * finRotate (n + 1) ^ r.val = σ := by
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have hs := congrArg (fun π : Perm (Fin (n + 1)) => ((π.sign : ℤ) : R)) h
  simpa only [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul] using hs

private theorem twoLabelConvolution_mul_norm_sum (n : ℕ) :
    integralConvolutionElement R (n + 1) 2 * signedCyclicNormElement R n =
      ∑ σ : Perm (Fin (n + 1)), MonoidAlgebra.single σ
        ((∑ r : Fin (n + 1),
          (twoLabelSortFiberCard (n + 1) (σ * (finRotate (n + 1) ^ r.val)⁻¹) : R)) *
          ((σ.sign : ℤ) : R)) := by
  classical
  rw [integralConvolutionElement_eq_fiber_sum, signedCyclicNormElement, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
  rw [Finset.sum_comm]
  have hinner (r : Fin (n + 1)) :
      (∑ π : Perm (Fin (n + 1)),
        MonoidAlgebra.single (π * finRotate (n + 1) ^ r.val)
          (((twoLabelSortFiberCard (n + 1) π : R) * ((π.sign : ℤ) : R)) *
            (((finRotate (n + 1) ^ r.val).sign : ℤ) : R))) =
        ∑ σ : Perm (Fin (n + 1)), MonoidAlgebra.single σ
          ((twoLabelSortFiberCard (n + 1) (σ * (finRotate (n + 1) ^ r.val)⁻¹) : R) *
            ((σ.sign : ℤ) : R)) := by
    let e : Perm (Fin (n + 1)) ≃ Perm (Fin (n + 1)) :=
      Equiv.mulRight (finRotate (n + 1) ^ r.val)
    rw [← e.symm.sum_comp]
    apply Finset.sum_congr rfl
    intro σ _
    have he : e.symm σ = σ * (finRotate (n + 1) ^ r.val)⁻¹ := rfl
    rw [he]
    change MonoidAlgebra.single
      ((σ * (finRotate (n + 1) ^ r.val)⁻¹) * finRotate (n + 1) ^ r.val) _ = _
    rw [mul_assoc, inv_mul_cancel, mul_one, mul_assoc, sign_cancel_rotation]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_mul]
  exact (map_sum (MonoidAlgebra.singleAddHom σ) _ Finset.univ).symm

private theorem norm_mul_headFixing_twoLabelConvolution_sum (n : ℕ) :
    signedCyclicNormElement R n * headFixingGroupRingMap R n (integralConvolutionElement R n 2) =
      ∑ r : Fin (n + 1), ∑ π : Perm (Fin n),
        MonoidAlgebra.single (finRotate (n + 1) ^ r.val * headFixingHom n π)
          ((twoLabelSortFiberCard n π : R) *
            (((finRotate (n + 1) ^ r.val * headFixingHom n π).sign : ℤ) : R)) := by
  classical
  rw [signedCyclicNormElement, integralConvolutionElement_eq_fiber_sum, map_sum, Finset.sum_mul]
  simp_rw [headFixingGroupRingMap_single, Finset.mul_sum, MonoidAlgebra.single_mul_single]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro π _
  congr 1
  have hhead : (headFixingHom n π).sign = π.sign := headFixingPermutation_sign n π
  rw [Equiv.Perm.sign_mul, hhead]
  simp only [Units.val_mul, Int.cast_mul]
  ring

/-- The two-label signed convolution on a word followed by the signed cyclic norm equals
twice the norm followed by the two-label convolution on the tail, with its first letter fixed.
This identity holds over any commutative ring and includes the empty tail. -/
theorem integralConvolutionElement_two_norm (n : ℕ) :
    integralConvolutionElement R (n + 1) 2 * signedCyclicNormElement R n =
      (2 : R) • (signedCyclicNormElement R n *
        headFixingGroupRingMap R n (integralConvolutionElement R n 2)) := by
  classical
  rw [twoLabelConvolution_mul_norm_sum, sum_rotationHead n,
    norm_mul_headFixing_twoLabelConvolution_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r₀ _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro π _
  have hWeight :
      (∑ r : Fin (n + 1), (twoLabelSortFiberCard (n + 1)
        ((finRotate (n + 1) ^ r₀.val * headFixingHom n π) * (finRotate (n + 1) ^ r.val)⁻¹) : R)) =
        (2 : R) * (twoLabelSortFiberCard n π : R) := by
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun m : ℕ => (m : R)) (twoLabelSortFiberCard_rotation_sum n r₀ π)
  rw [hWeight, MonoidAlgebra.smul_single, smul_eq_mul, mul_assoc]

end Equiv.Perm
