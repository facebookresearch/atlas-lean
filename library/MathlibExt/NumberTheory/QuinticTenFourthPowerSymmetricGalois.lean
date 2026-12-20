/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AbelRuffini
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The full symmetric Galois group of an explicit quintic

## References
* Robert B. Ash, [*Abstract Algebra: The Basic Graduate Year*, Chapter 6](https://web.archive.org/web/20210519211936id_/https://faculty.math.illinois.edu/~r-ash/Algebra/Chapter6.pdf),
  Example 6.8.5, p. 26.
-/

namespace MetaMathlibExt
open Polynomial Ideal Set
noncomputable section
private abbrev f (R : Type*) [CommRing R] : R[X] := X^5 - C 10 * X^4 + C 2
private lemma irr : Irreducible (f ℚ) := by
  have M : (f ℤ).Monic := by unfold f; monicity!
  have D : (f ℤ).degree = 5 := by unfold f; compute_degree!
  have e : (f ℤ).map (Int.castRingHom ℚ) = f ℚ := by simp [f,map_ofNat]
  rw [← e, ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast M.isPrimitive]
  apply irreducible_of_eisenstein_criterion (P := span {(2 : ℤ)}) _ _ _ _ _ M.isPrimitive
  · rw [span_singleton_prime (by decide)]; exact Int.prime_iff_natAbs_prime.mpr (by decide)
  · rw [M.leadingCoeff,mem_span_singleton]; decide
  · intro n hn; rw [D] at hn; norm_cast at hn; rw [mem_span_singleton]
    interval_cases n <;> norm_num [f,coeff_X_pow,coeff_C_mul,coeff_C]
  · rw [D]; decide
  · rw [span_singleton_pow,mem_span_singleton]; norm_num [f]
private lemma upper : Fintype.card ((f ℚ).rootSet ℝ) ≤ 3 := by
  have D : (f ℚ).derivative = C 5 * X^3 * (X-C 8) := by
    simp [f,map_ofNat]; ring
  have hn : (f ℚ).derivative ≠ 0 := by
    rw [D]; exact mul_ne_zero (mul_ne_zero (by simp) (by simp)) (X_sub_C_ne_zero _)
  let s := ({0,8} : Finset ℝ)
  have h : ((f ℚ).derivative.rootSet ℝ) ⊆ (s:Set ℝ) := by
    intro x hx; rw [mem_rootSet_of_ne hn,D] at hx
    simp [map_ofNat] at hx; simpa [s,sub_eq_zero] using hx
  have hsub := Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ h)
  have hsize : Fintype.card (s : Set ℝ) = 2 := by simp [s]
  exact (card_rootSet_le_derivative _).trans (by omega)
private lemma lower : 2 ≤ Fintype.card ((f ℚ).rootSet ℝ) := by
  let F (x : ℝ) := aeval x (f ℚ)
  have val (x : ℝ) : F x = x^5-10*x^4+2 := by simp [F,f,map_ofNat]
  have hc : ∀ S : Set ℝ, ContinuousOn F S := fun _ ↦ (f ℚ).continuousOn_aeval
  have h0 : (0:ℝ) < F 0 := by norm_num [val]
  obtain ⟨x,hx,hxr⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 0) (hc _)
    (show (0:ℝ) ∈ Icc (F (-1)) (F 0) by norm_num [val])
  obtain ⟨y,hy,hyr⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) (hc _)
    (show (0:ℝ) ∈ Icc (F 1) (F 0) by norm_num [val])
  have hn : x ≠ y := by intro e; subst y; have hz := le_antisymm hx.2 hy.1; rw [hz] at hxr; linarith
  have h : (({x,y}:Finset ℝ):Set ℝ) ⊆ (f ℚ).rootSet ℝ := by
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.insert_subset_iff,
      Set.singleton_subset_iff,
      mem_rootSet_of_ne irr.ne_zero]; exact ⟨hxr,hyr⟩
  simpa [hn] using Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ h)

/-- **The quintic $X^5-10X^4+2$ has symmetric Galois group and no root solvable by radicals.**
Over the rational numbers, this polynomial is irreducible. The Galois action on its five
complex roots gives every permutation, so the Galois group is not solvable and no complex
root belongs to the field of elements obtainable by radicals over the rationals.

Source: R. B. Ash, [*Abstract Algebra: The Basic Graduate Year*, Chapter 6](https://web.archive.org/web/20210519211936id_/https://faculty.math.illinois.edu/~r-ash/Algebra/Chapter6.pdf),
Example 6.8.5, p. 26 identifies the group as $S_5$ and states failure of radical solvability. -/
public theorem quintic_ten_fourth_power_symmetric_galois :
    let p : ℚ[X] := X ^ 5 - C 10 * X ^ 4 + C 2
    letI : Fact (p.map (algebraMap ℚ ℂ)).Splits := ⟨IsAlgClosed.splits _⟩
    Irreducible p ∧ Fintype.card (p.rootSet ℂ) = 5 ∧ Function.Bijective (Gal.galActionHom p ℂ) ∧
      ¬ Group.IsSolvable p.Gal ∧ ∀ z : ℂ, aeval z p = 0 → z ∉ solvableByRad ℚ ℂ := by
  let : Fact ((f ℚ).map (algebraMap ℚ ℂ)).Splits := ⟨IsAlgClosed.splits _⟩
  have deg : (f ℚ).natDegree = 5 := by unfold f; compute_degree!
  have card := card_rootSet_eq_natDegree (K := ℂ) irr.separable (IsAlgClosed.splits _)
  rw [deg] at card
  have full := Gal.galActionHom_bijective_of_prime_degree' irr (deg ▸ Nat.prime_five)
    (by have := upper; omega) (by have := lower; omega)
  have ns : ¬ Group.IsSolvable (f ℚ).Gal := by
    intro H
    apply Equiv.Perm.not_isSolvable ((f ℚ).rootSet ℂ) _ (Group.isSolvable_of_surjective full.2)
    rw [Cardinal.mk_fintype,card]; norm_num
  exact ⟨irr,card,full,ns,fun _ h r ↦ ns (isSolvable_gal_of_irreducible r irr h)⟩

end
end MetaMathlibExt
