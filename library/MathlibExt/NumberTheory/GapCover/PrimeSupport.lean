/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

/-!
# Products over selected primes

A mask selects a subset of a finite family of primes. In the square of a
truncated sum, the two masks each satisfy the original product bound. Their
union has product at most the square of the bound. A pair excluded by either
cutoff has logarithmic cost at least the logarithm of the bound.
-/

open Finset Real

namespace MathlibExt.NumberTheory.GapCover

variable {I : Type*} [Fintype I] [DecidableEq I] (r : I → ℕ)

/-- Product of the entries selected by a Boolean mask. -/
@[expose] public def maskProd (s : I → Bool) : ℕ :=
  ∏ i, if s i then r i else 1

/-- Masks with product at most `R`. -/
@[expose] public def masks (R : ℕ) : Finset (I → Bool) :=
  {s | maskProd r s ≤ R}

/-- Pairs of masks with both products at most `R`, grouped by coordinate. -/
@[expose] public def pairedMasks (R : ℕ) : Finset (I → Bool × Bool) :=
  ((masks r R) ×ˢ (masks r R)).map
    (Equiv.arrowProdEquivProdArrow I (fun _ => Bool) (fun _ => Bool)).symm.toEmbedding

/-- Coordinates selected by at least one of the two masks. -/
@[expose] public def used (s : I → Bool × Bool) : Finset I :=
  {i | s i ≠ (false, false)}

/-- Summation over paired masks amounts to summing over each mask separately. -/
public theorem sum_pairedMasks (R : ℕ) (f : (I → Bool × Bool) → ℝ) :
    ∑ s ∈ pairedMasks r R, f s =
      ∑ s ∈ masks r R, ∑ t ∈ masks r R, f (fun i => (s i, t i)) := by
  rw [pairedMasks, sum_map, sum_product]
  rfl

/-- Membership requires exactly the two individual product bounds. -/
public theorem mem_pairedMasks {R : ℕ} {s : I → Bool × Bool} :
    s ∈ pairedMasks r R ↔
      maskProd r (fun i => (s i).1) ≤ R ∧ maskProd r (fun i => (s i).2) ≤ R := by
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => Bool) (fun _ => Bool)
  change s ∈ ((masks r R) ×ˢ (masks r R)).map e.symm.toEmbedding ↔ _
  rw [mem_map_equiv, Equiv.symm_symm, mem_product]
  simp [masks, e, Equiv.arrowProdEquivProdArrow]

variable [∀ i, Fact (r i).Prime]

omit [Fintype I] [DecidableEq I] in
/-- For distinct primes, the product over a finite subset determines that subset. -/
public theorem prime_prod_injective (hr : Function.Injective r) :
    Function.Injective (fun s : Finset I => ∏ i ∈ s, r i) := by
  have h (s : Finset I) : (∏ i ∈ s, r i).primeFactors = s.image r := by
    rw [← prod_image (f := fun p => p) hr.injOn]
    apply Nat.primeFactors_prod
    intro p hp
    obtain ⟨i, -, rfl⟩ := mem_image.mp hp
    exact Fact.out
  intro s t hst
  have hi : s.image r = t.image r := (h s).symm.trans ((congrArg Nat.primeFactors hst).trans (h t))
  exact image_injective hr hi

/-- For distinct primes there are at most `R` masks with product at most `R`. -/
public theorem card_masks_le (hr : Function.Injective r) (R : ℕ) : (masks r R).card ≤ R := by
  suffices (masks r R).card ≤ (Icc 1 R).card by simpa using this
  refine card_le_card_of_injOn (maskProd r) (fun s hs => mem_Icc.mpr ⟨?_, (mem_filter.mp hs).2⟩)
    (fun s _ t _ h => ?_)
  · change 0 < ∏ i, if s i then r i else 1
    apply prod_pos
    intro i _
    split
    · exact (Fact.out : (r i).Prime).pos
    · simp
  · simp only [maskProd, ← prod_filter] at h
    have he := prime_prod_injective r hr h
    funext i
    have hi := Finset.ext_iff.mp he i
    simpa using hi

/-- With prime entries, the product on the union of two retained masks is at most `R²`. -/
public theorem used_prod_le {R : ℕ} {s : I → Bool × Bool} (hs : s ∈ pairedMasks r R) :
    ∏ i ∈ used s, r i ≤ R ^ 2 := by
  obtain ⟨ha, hb⟩ := (mem_pairedMasks r).mp hs
  rw [used, prod_filter, sq]
  refine le_trans ?_ (Nat.mul_le_mul ha hb)
  rw [maskProd, maskProd, ← prod_mul_distrib]
  apply prod_le_prod
  intro i _
  have h : 1 ≤ r i := (Fact.out : (r i).Prime).pos
  rcases s i with ⟨(_|_), (_|_)⟩ <;> simp [Nat.le_mul_of_pos_right _ h]

/-- If a pair of masks of primes is excluded at a positive cutoff `R`, the sum of
the logarithms over their union is at least `log R`. -/
public theorem log_le_used {R : ℕ} (hR : 0 < R) {s : I → Bool × Bool}
    (hs : s ∉ pairedMasks r R) :
    log R ≤ ∑ i, if s i = (false, false) then 0 else log (r i) := by
  have h : ∀ t : I → Bool, (∀ i, s i = (false, false) → t i = false) →
      R < maskProd r t → log R ≤ ∑ i, if s i = (false, false) then 0 else log (r i) := by
    intro t ht hlt
    refine (log_le_log (by positivity) (Nat.cast_le.mpr hlt.le)).trans ?_
    rw [maskProd, Nat.cast_prod, log_prod]
    · apply sum_le_sum
      intro i _
      have hn : 0 ≤ log (r i) := log_nonneg (by exact_mod_cast (Fact.out : (r i).Prime).one_le)
      by_cases hi : s i = (false, false)
      · simp [ht i hi, hi]
      · split <;> simp [hn]
    · intro i _
      have hp := (Fact.out : (r i).Prime).pos
      split <;> positivity
  rw [mem_pairedMasks, not_and_or] at hs
  rcases hs with hs | hs
  · exact h (fun i => (s i).1) (fun i hi => by simp [hi]) (lt_of_not_ge hs)
  · exact h (fun i => (s i).2) (fun i hi => by simp [hi]) (lt_of_not_ge hs)

end MathlibExt.NumberTheory.GapCover
