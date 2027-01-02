/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.MorseLabels
public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.InverseComplex
public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.Triangular

/-!
# Inverting the matched block over the group ring

The unique pivot incidence is a signed identity. Every other lower cell
in the boundary has smaller Morse rank, so the matched block is bijective
even though its basis in any one degree need not be finite.
-/

@[expose] public section

noncomputable section

namespace ThompsonCubical.Morse

open ThompsonPL

/-- Insert the upper basis vectors. -/
def upperIn (n : ℕ) : (Pair n →₀ GroupRing) →ₗ[GroupRing] Chains (n + 1) :=
  Finsupp.lmapDomain GroupRing GroupRing Subtype.val

/-- Project onto the lower basis vectors. -/
def lowerOut (n : ℕ) : Chains n →ₗ[GroupRing] (Pair n →₀ GroupRing) :=
  Finsupp.lcomapDomain lower (lower_injective n)

/-- The matched part of the differential. -/
def matchedBlock (n : ℕ) : (Pair n →₀ GroupRing) →ₗ[GroupRing] (Pair n →₀ GroupRing) :=
  (lowerOut n).comp ((boundary n).comp (upperIn n))

private abbrev rank {n : ℕ} (u : Pair n) := morseRank (gapList (lower u))

private theorem distinct_face {n : ℕ} {u v : Pair n} (hr : rank u ≤ rank v)
    (k : Fin (n + 1)) (a : Bool) (hk : a = true ∨ k ≠ slot u) : faceLabel u.val k a ≠ lower v := by
  intro e
  have eq := congrArg gapList e
  rw [gapList_face] at eq
  have hp : a = true ∨ k.val ≠ neutral (gapList u.val) := hk.imp_right (fun h e ↦ h (Fin.ext e))
  have hlt := nonpivot_decreases (paired u) k.val a hp (eq ▸ paired_lower v)
  rw [eq] at hlt
  exact (not_lt_of_ge hr) hlt

private lemma basis_face {n : ℕ} (k : Fin (n + 1)) (a : Bool) (σ : Label (n + 1)) :
    faceMap k a (Finsupp.single σ 1) = Finsupp.single (faceLabel σ k a)
      (MonoidAlgebra.of ℤ splitGroup (faceCoeff σ k a)) := by
  simp [faceMap]

private theorem matched_coeff {n : ℕ} (u v : Pair n) (h : rank u ≤ rank v) [DecidableEq (Pair n)] :
    matchedBlock n (Finsupp.single u 1) v =
      if u = v then (-1 : ℤ) ^ (slot u).val • (-1 : GroupRing) else 0 := by
  classical
  change boundary n (Finsupp.mapDomain _ (Finsupp.single u 1)) (lower v) = _
  rw [Finsupp.mapDomain_single]
  simp only [boundary, LinearMap.sum_apply, LinearMap.smul_apply, diffFace, LinearMap.sub_apply,
    basis_face, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.sub_apply]
  rw [Finset.sum_eq_single (slot u)]
  · have hno := distinct_face h (slot u) true (Or.inl rfl)
    rw [Finsupp.single_eq_of_ne (Ne.symm hno)]
    change _ • (0 - Finsupp.single (lower u) (MonoidAlgebra.of ℤ splitGroup 1) (lower v)) = _
    by_cases huv : u = v
    · subst v
      simp only [map_one, Finsupp.single_eq_same, zero_sub, ite_true]
    · have hl := (lower_injective n).ne huv
      simp [huv, hl]
  · intro k _ hk
    have ht := distinct_face h k true (Or.inl rfl)
    have hf := distinct_face h k false (Or.inr hk)
    rw [Finsupp.single_eq_of_ne (Ne.symm ht), Finsupp.single_eq_of_ne (Ne.symm hf), sub_zero,
      smul_zero]
  · simp

/-- The matched block of the differential over the group ring is a linear isomorphism. -/
theorem matchedBlock_bijective (n : ℕ) : Function.Bijective (matchedBlock n) := by
  classical
  apply ThompsonMorse.signed_triangular_bijective rank
  · intro u
    rw [matched_coeff u u (le_refl _), ite_eq_left (rfl : u = u)]
    rcases neg_one_pow_eq_or ℤ (slot u).val with h | h <;> simp [h]
  · intro u v h hr
    simpa [h] using matched_coeff u v hr

/-- Lift a chain to upper coordinates by inverting its lower boundary coordinates. -/
def liftLower (n : ℕ) : Chains n →ₗ[GroupRing] (Pair n →₀ GroupRing) :=
  (LinearEquiv.ofBijective _ (matchedBlock_bijective n)).symm.toLinearMap.comp (lowerOut n)

/-- The degree-raising cancellation operator. -/
def contraction (n : ℕ) : Chains n →ₗ[GroupRing] Chains (n + 1) :=
  (upperIn n).comp (liftLower n)

/-- Taking the boundary after lifting recovers exactly the lower coordinates. -/
theorem lower_boundary_contraction {n : ℕ} (x : Chains n) :
    lowerOut n (boundary n (contraction n x)) = lowerOut n x :=
  (LinearEquiv.ofBijective _ (matchedBlock_bijective n)).apply_symm_apply _

/-- Lifting the boundary of an upper chain recovers the upper chain itself. -/
theorem contraction_boundary_upper {n : ℕ} (a : Pair n →₀ GroupRing) :
    contraction n (boundary n (upperIn n a)) = upperIn n a := congrArg (upperIn n)
      ((LinearEquiv.ofBijective _ (matchedBlock_bijective n)).symm_apply_apply a)

end ThompsonCubical.Morse
