/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# An Artin–Schreier polynomial splits or is irreducible

Let `K` be a field of prime characteristic `p` and `a ∈ K`. If `a = b ^ p - b` for some `b ∈ K`
(that is, `a` is a value of the Artin–Schreier map `℘`), then `X ^ p - X - a` splits over `K`.
Otherwise `X ^ p - X - a` is irreducible over `K`, and adjoining a root `α` gives a Galois
extension `K(α) / K` of degree `p` with cyclic Galois group.

For a root `α`, `β ^ p - β - a = (β - α) ^ p - (β - α)`, so the roots of `X ^ p - X - a` are the
`α + c` with `c` in the prime field. If the minimal polynomial of a root `α` in a splitting field
had degree `d < p`, the sum of its roots, `d α` plus elements of the prime field, would lie in `K`,
so `α` would lie in `K`, a contradiction. The polynomial is separable (its derivative is `-1`) and
`K(α)` is its splitting field, so `K(α) / K` is Galois of prime degree `p`, hence cyclic.

## Main results

* `Polynomial.artinSchreier_splits_or_irreducible`

## References

* *Field Theory*, Math 552, University of Tennessee, Theorem 2.6.5(2), p. 26,
  https://web.math.utk.edu/~lfinotti/s08/m552/statements.pdf.
* K. Conrad, *Linear Independence of Characters*, Theorem 5.13 and its proof, pp. 14–15,
  https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf.
-/

@[expose] public section

open IntermediateField

namespace Polynomial

section

variable {K : Type*} [Field K] (p : ℕ)

private lemma artinSchreier_key [Fact p.Prime]
    {L : Type*} [Field L] [Algebra K L] [CharP L p] {a : K} {α : L}
    (hα : α ^ p - α - algebraMap K L a = 0) (β : L) :
    β ^ p - β - algebraMap K L a = (β - α) ^ p - (β - α) := by
  rw [sub_pow_char]
  linear_combination hα

private lemma artinSchreier_monic [Fact p.Prime] (a : K) : (X ^ p - X - C a : K[X]).Monic := by
  rw [sub_sub]
  refine monic_X_pow_sub ?_
  rw [degree_X_add_C]
  exact_mod_cast (Fact.out : p.Prime).one_lt

private lemma artinSchreier_natDegree [Fact p.Prime]
    (a : K) : (X ^ p - X - C a : K[X]).natDegree = p := by
  rw [natDegree_sub_C, natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt]

private lemma artinSchreier_separable [CharP K p] (a : K) : (X ^ p - X - C a : K[X]).Separable := by
  rw [separable_def]
  have h : derivative (X ^ p - X - C a : K[X]) = -1 := by
    simp [derivative_X_pow]
  rw [h]
  exact isCoprime_one_right.neg_right

private lemma artinSchreier_map_eq [Fact p.Prime]
    {L : Type*} [Field L] [Algebra K L] [CharP L p] {a : K}
    {α : L} (hα : α ^ p - α - algebraMap K L a = 0) :
    (X ^ p - X - C a : K[X]).map (algebraMap K L) = (X ^ p - X : L[X]).comp (X - C α) := by
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, sub_comp, pow_comp, X_comp]
  rw [sub_pow_char, ← C_pow]
  have ha : algebraMap K L a = α ^ p - α := by linear_combination -hα
  rw [ha, C_sub]
  ring

private lemma artinSchreier_root_mem_bot [Fact p.Prime]
    {L : Type*} [Field L] [Algebra K L] [CharP L p]
    {a : K} {α : L} (hα : α ^ p - α - algebraMap K L a = 0) {β : L}
    (hβ : β ∈ (X ^ p - X - C a : K[X]).rootSet L) : β - α ∈ (⊥ : Subfield L) := by
  rw [mem_rootSet_of_ne (artinSchreier_monic p a).ne_zero] at hβ
  simp only [map_sub, map_pow, aeval_X, aeval_C] at hβ
  rw [artinSchreier_key p hα, sub_eq_zero] at hβ
  rwa [Subfield.mem_bot_iff_pow_eq_self (F := L) (p := p)]

end

/-- **An Artin–Schreier polynomial splits or is irreducible.** Let `K` be a field of prime
characteristic `p` and `a ∈ K`. If `a = b ^ p - b` for some `b ∈ K`, then `X ^ p - X - a` splits
over `K`. If there is no such `b`, then `X ^ p - X - a` is irreducible over `K`, and for every root
`α` of it in a field extension `L` of `K`, `K(α) / K` is a Galois extension of degree `p` whose
Galois group is cyclic.

Source: *Field Theory*, Math 552, University of Tennessee, Theorem 2.6.5(2), p. 26,
https://web.math.utk.edu/~lfinotti/s08/m552/statements.pdf; K. Conrad, *Linear Independence of
Characters*, Theorem 5.13 and its proof, pp. 14–15, and the paragraph after Example 5.16, p. 15,
https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf. The proof is derived here. -/
theorem artinSchreier_splits_or_irreducible {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] [CharP K p] (a : K) :
    ((∃ b : K, b ^ p - b = a) → (X ^ p - X - C a : K[X]).Splits) ∧
      ((¬ ∃ b : K, b ^ p - b = a) → Irreducible (X ^ p - X - C a : K[X]) ∧
        ∀ α : L, α ^ p - α - algebraMap K L a = 0 →
          IsGalois K K⟮α⟯ ∧ Module.finrank K K⟮α⟯ = p ∧ IsCyclic Gal(K⟮α⟯/K)) := by
  constructor
  · rintro ⟨b, rfl⟩
    have h : (X ^ p - X - C (b ^ p - b) : K[X]) = (X ^ p - X : K[X]).comp (X - C b) := by
      simp only [sub_comp, pow_comp, X_comp]
      rw [sub_pow_char, ← C_pow, C_sub]
      ring
    rw [h]
    exact (splits_X_pow_char_sub_X K p).comp_X_sub_C b
  intro hna
  have hirr : Irreducible (X ^ p - X - C a : K[X]) := by
    let E := (X ^ p - X - C a : K[X]).SplittingField
    have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
    have hsplitE : ((X ^ p - X - C a : K[X]).map (algebraMap K E)).Splits :=
      SplittingField.splits _
    have hdeg0 : ((X ^ p - X - C a : K[X]).map (algebraMap K E)).degree ≠ 0 := by
      rw [degree_map, degree_eq_natDegree (artinSchreier_monic p a).ne_zero,
        artinSchreier_natDegree]
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    obtain ⟨α, hα0⟩ := hsplitE.exists_eval_eq_zero hdeg0
    have hαa : aeval α (X ^ p - X - C a : K[X]) = 0 := by
      rwa [aeval_def, eval₂_eq_eval_map]
    have hα : α ^ p - α - algebraMap K E a = 0 := by
      simpa using hαa
    have hint : IsIntegral K α := .of_finite K α
    have hqP : minpoly K α ∣ (X ^ p - X - C a : K[X]) := minpoly.dvd K α hαa
    have hqd : (minpoly K α).natDegree = p := by
      have hle := natDegree_le_of_dvd hqP (artinSchreier_monic p a).ne_zero
      rw [artinSchreier_natDegree] at hle
      by_contra hne
      have hlt : (minpoly K α).natDegree < p := lt_of_le_of_ne hle hne
      have hpos : 0 < (minpoly K α).natDegree := minpoly.natDegree_pos hint
      have hqs : ((minpoly K α).map (algebraMap K E)).Splits :=
        hsplitE.of_dvd (map_ne_zero (artinSchreier_monic p a).ne_zero) (map_dvd _ hqP)
      have hsum := hqs.nextCoeff_eq_neg_sum_roots_of_monic ((minpoly.monic hint).map _)
      have hroot : ∀ r ∈ ((minpoly K α).map (algebraMap K E)).roots,
          r - α ∈ (algebraMap K E).fieldRange := by
        intro r hr
        have hrP : r ∈ (X ^ p - X - C a : K[X]).rootSet E := by
          rw [mem_rootSet_of_ne (artinSchreier_monic p a).ne_zero, aeval_def,
            eval₂_eq_eval_map]
          have hr' := (mem_roots (map_ne_zero (minpoly.ne_zero hint))).mp hr
          obtain ⟨g, hg⟩ := map_dvd (algebraMap K E) hqP
          rw [hg, eval_mul, hr'.eq_zero, zero_mul]
        exact (bot_le : (⊥ : Subfield E) ≤ (algebraMap K E).fieldRange)
          (artinSchreier_root_mem_bot p hα hrP)
      have hcard : ((minpoly K α).map (algebraMap K E)).roots.card =
          (minpoly K α).natDegree := by
        rw [← hqs.natDegree_eq_card_roots, natDegree_map]
      have hsumR : ((minpoly K α).map (algebraMap K E)).roots.sum ∈
          (algebraMap K E).fieldRange := by
        rw [← neg_neg (Multiset.sum _), ← hsum, nextCoeff_map (algebraMap K E).injective]
        exact neg_mem ⟨_, rfl⟩
      have hdecomp : ((minpoly K α).map (algebraMap K E)).roots.sum =
          (((minpoly K α).map (algebraMap K E)).roots.map (· - α)).sum +
            ((minpoly K α).natDegree : E) * α := by
        rw [← hcard, ← nsmul_eq_mul, ← Multiset.sum_replicate, ← Multiset.map_const',
          ← Multiset.sum_map_add]
        simp
      have hdiff : (((minpoly K α).map (algebraMap K E)).roots.map (· - α)).sum ∈
          (algebraMap K E).fieldRange := by
        refine multiset_sum_mem _ fun x hx => ?_
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
        exact hroot r hr
      have hdα : ((minpoly K α).natDegree : E) * α ∈ (algebraMap K E).fieldRange := by
        have h := sub_mem hsumR hdiff
        rwa [hdecomp, add_sub_cancel_left] at h
      have hdne : ((minpoly K α).natDegree : E) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff E p]
        exact Nat.not_dvd_of_pos_of_lt hpos hlt
      have hαR : α ∈ (algebraMap K E).fieldRange := by
        have h := mul_mem (inv_mem (natCast_mem (algebraMap K E).fieldRange
          (minpoly K α).natDegree)) hdα
        rwa [← mul_assoc, inv_mul_cancel₀ hdne, one_mul] at h
      obtain ⟨b, hb⟩ := hαR
      apply hna
      refine ⟨b, (algebraMap K E).injective ?_⟩
      rw [map_sub, map_pow, hb]
      linear_combination hα
    have hqeq : (X ^ p - X - C a : K[X]) = minpoly K α :=
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (artinSchreier_monic p a) hqP
        (by rw [hqd, artinSchreier_natDegree])
    rw [hqeq]
    exact minpoly.irreducible hint
  refine ⟨hirr, fun α hα => ?_⟩
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hαa : aeval α (X ^ p - X - C a : K[X]) = 0 := by simpa using hα
  have hint : IsIntegral K α := ⟨_, artinSchreier_monic p a, by rwa [← aeval_def]⟩
  have hmin : (X ^ p - X - C a : K[X]) = minpoly K α :=
    minpoly.eq_of_irreducible_of_monic hirr hαa (artinSchreier_monic p a)
  have hfin : Module.finrank K K⟮α⟯ = p := by
    rw [adjoin.finrank hint, ← hmin, artinSchreier_natDegree]
  have : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hint
  have hsplit : ((X ^ p - X - C a : K[X]).map (algebraMap K L)).Splits := by
    rw [artinSchreier_map_eq p hα]
    exact (splits_X_pow_char_sub_X L p).comp_X_sub_C α
  have hmem : ∀ x ∈ (X ^ p - X - C a : K[X]).rootSet L, x ∈ K⟮α⟯ := by
    intro x hx
    have h := artinSchreier_root_mem_bot p hα hx
    have hx' : x = α + (x - α) := by ring
    rw [hx']
    exact add_mem (mem_adjoin_simple_self K α)
      ((bot_le : (⊥ : Subfield L) ≤ (K⟮α⟯).toSubfield) h)
  have hsf : IsSplittingField K K⟮α⟯ (X ^ p - X - C a) := by
    rw [IntermediateField.isSplittingField_iff]
    refine ⟨splits_of_splits hsplit hmem, le_antisymm ?_ ?_⟩
    · rw [adjoin_simple_le_iff]
      refine subset_adjoin K _ ?_
      rw [mem_rootSet_of_ne (artinSchreier_monic p a).ne_zero]
      exact hαa
    · rw [adjoin_le_iff]
      exact hmem
  have hgal : IsGalois K K⟮α⟯ := IsGalois.of_separable_splitting_field (artinSchreier_separable p a)
  refine ⟨hgal, hfin, ?_⟩
  have hcard : Nat.card Gal(K⟮α⟯/K) = p := by
    rw [IsGalois.card_aut_eq_finrank, hfin]
  exact isCyclic_of_prime_card hcard

end Polynomial
