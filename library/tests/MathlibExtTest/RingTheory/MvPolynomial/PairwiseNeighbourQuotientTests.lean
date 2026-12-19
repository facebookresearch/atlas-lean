/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.MvPolynomial.PairwiseNeighbourQuotient
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for the based pairwise-neighbour coordinate quotient
-/

noncomputable section

namespace PairwiseNeighbour

-- In degree zero there are no displacement variables; even with two coordinates the
-- unique point in an integer algebra is the tuple at the origin.
example {A : Type*} [CommRing A] [Algebra ℤ A] :
    Unique (CoordinateRing ℤ 0 (Fin 2) →ₐ[ℤ] A) where
  default := lift (R := ℤ) (p := fun _ _ ↦ 0) ⟨fun _ ↦ rfl, by simp⟩
  uniq f := algHom_ext ℤ fun b _ ↦ Fin.elim0 b

private def intEdge : Fin 2 → Fin 1 → DualNumber ℤ :=
  fun v _ ↦ ![0, DualNumber.eps] v

private theorem intEdge_isBased : IsBasedPairwise intEdge := by
  refine isBasedPairwise_iff.mpr ⟨by simp [intEdge], ?_, ?_⟩
  · intro b i j
    fin_cases b
    simp [intEdge]
  · intro b c h
    exact False.elim ((Fin.not_lt_zero b) (Subsingleton.elim c 0 ▸ h))

-- The degree-one coordinate is nonzero: it evaluates to ε in the dual numbers over ℤ.
example : coord ℤ (0 : Fin 1) (0 : Fin 1) ≠ 0 := by
  intro h
  have heps : (DualNumber.eps : DualNumber ℤ) = 0 := by
    simpa [intEdge] using congrArg (lift (R := ℤ) intEdge_isBased) h
  simpa using congrArg TrivSqZeroExt.snd heps

private abbrev DoubleDual := DualNumber (DualNumber (ZMod 2))

private abbrev inner : DoubleDual := TrivSqZeroExt.inl (DualNumber.eps : DualNumber (ZMod 2))

private abbrev outer : DoubleDual := DualNumber.eps

private theorem inner_mul_inner : inner * inner = 0 := by
  apply TrivSqZeroExt.ext <;> simp

private theorem inner_mul_outer_ne_zero : inner * outer ≠ 0 := by
  intro h
  simpa using congrArg (fun x : DoubleDual ↦ x.snd.snd) h

private theorem doubleDual_two : (2 : DoubleDual) = 0 := by
  have h : ((2 : ℕ) : ZMod 2) = 0 := by decide
  have hmap := congrArg (algebraMap (ZMod 2) DoubleDual) h
  rwa [map_natCast, map_zero] at hmap

private def charTwoLine : Fin 3 → Fin 1 → DoubleDual := fun v _ ↦ ![0, inner, outer] v

private theorem charTwoLine_isBased : IsBasedPairwise charTwoLine := by
  refine isBasedPairwise_iff.mpr ⟨by simp [charTwoLine], ?_, ?_⟩
  · intro b i j
    fin_cases b <;> simp [charTwoLine, inner_mul_inner]
  · intro b c h i j
    have hb : b = 0 := by omega
    have hc : c = 1 := by omega
    subst b
    subst c
    change inner * outer + inner * outer = 0
    rw [← two_mul, doubleDual_two, zero_mul]

-- In characteristic two the diagonal mixed sum vanishes without either summand vanishing.
example : coord (ZMod 2) (0 : Fin 2) (0 : Fin 1) * coord (ZMod 2) (1 : Fin 2) (0 : Fin 1) ≠ 0 := by
  intro h
  apply inner_mul_outer_ne_zero
  simpa [charTwoLine] using congrArg (lift (R := ZMod 2) charTwoLine_isBased) h

private def separate : Fin 3 → Fin 2 → DoubleDual :=
  ![![0, 0], ![inner, 0], ![0, outer]]

-- Putting the same two square-zero elements in different coordinate directions gives
-- individually square-zero displacements that are not pairwise neighbours.
example :
    (∀ (b : Fin 2) (i j : Fin 2), separate b.succ i * separate b.succ j = 0) ∧
      ¬ IsBasedPairwise separate := by
  refine ⟨?_, ?_⟩
  · intro b i j
    fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [separate, inner_mul_inner]
  · intro hp
    apply inner_mul_outer_ne_zero
    have hm := (isBasedPairwise_iff.mp hp).2.2 (0 : Fin 2) 1 (by decide) 0 1
    simpa [separate] using hm

end PairwiseNeighbour
