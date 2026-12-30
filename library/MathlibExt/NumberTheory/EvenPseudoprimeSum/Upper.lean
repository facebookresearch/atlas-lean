/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.PrimeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform bound and summability

Partition the halves of the even pseudoprimes by largest prime
factor. The small-prime estimate and the sum of the other fiber
estimates leave a strict margin. Taking halves is injective on the
original subtype, so the bound passes to its finite sums and gives
summability by nonnegativity.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset

/-- For any finite set of halves `m` of even pseudoprimes, the
sum of `1 / (2m)` is strictly below `577 / 100000`. -/
theorem halves_bound (s : Finset ℕ) (hs : ∀ m ∈ s, IsEvenPseudoprime (2 * m)) :
    (∑ m ∈ s, 1 / (2 * (m : ℝ))) < 577 / 100000 := by
  let f := fun m : ℕ => m.primeFactors.sup id
  have hf (m) (h : m ∈ s) : f m ∈ m.primeFactors := by
    have hm := (hs m h).two_lt
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hn : m.primeFactors.Nonempty := ⟨p, hp.mem_primeFactors hd (by omega)⟩
    simpa [f] using sup_mem_of_nonempty (f := id) hn
  have hle (m q : ℕ) (h : q ∈ m.primeFactors) : q ≤ f m := le_sup (f := id) h
  let t := s.filter fun m => ¬f m < 1024
  have ht (p) (h : p ∈ t.image f) : Allowed p ∧ 1024 ≤ p := by
    obtain ⟨m, hm, rfl⟩ := mem_image.mp h
    obtain ⟨hm', h₁⟩ := mem_filter.mp hm
    exact ⟨(factor_info (hs m hm') (hf m hm')).1, le_of_not_gt h₁⟩
  have h₁ := Small.reciprocal (s.filter fun m => f m < 1024)
    (fun m h => hs m (mem_filter.mp h).1)
    (fun m h q hq => (hle m q hq).trans_lt (mem_filter.mp h).2)
  have h₂ : (∑ m ∈ t, 1 / (2 * (m : ℝ))) < 55 / 10000 := by
    rw [← sum_fiberwise_of_maps_to (g := f) (t := t.image f) (fun m h => mem_image_of_mem f h)]
    refine lt_of_le_of_lt (sum_le_sum ?_) (prime_bound _ ht)
    intro p hp
    apply fiber_bound (ht p hp).2 (ht p hp).1
    intro m h
    obtain ⟨hm, rfl⟩ := mem_filter.mp h
    have h' := (mem_filter.mp hm).1
    exact ⟨hs m h', hf m h', hle m⟩
  rw [← sum_filter_add_sum_filter_not s (fun m => f m < 1024)]
  exact (add_lt_add h₁ h₂).trans_eq (by norm_num)

/-- The reciprocal sum on any finite subset of the even
pseudoprimes is bounded by `577 / 100000`. -/
theorem finite_bound (s : Finset evenPseudoprimes) :
    (∑ n ∈ s, 1 / (n.val : ℝ)) ≤ 577 / 100000 := by
  let f := fun n : evenPseudoprimes => n.val / 2
  have he (n : evenPseudoprimes) : 2 * f n = n.val :=
    Nat.mul_div_cancel' (Even.two_dvd (IsEvenPseudoprime.even n.property))
  have hi : Set.InjOn f ↑s := by
    intro n _ m _ h
    exact Subtype.ext ((he n).symm.trans ((congrArg (2 * ·) h).trans (he m)))
  have h := halves_bound (s.image f) (by
    intro m hm
    obtain ⟨n, _, rfl⟩ := mem_image.mp hm
    rw [he]
    exact n.property)
  rw [sum_image hi] at h
  have h' (n) : 2 * (f n : ℝ) = n.val := by exact_mod_cast he n
  simpa only [h'] using h.le

/-- The real reciprocals of the even pseudoprimes form a summable family. -/
theorem summable : Summable (fun n : evenPseudoprimes => 1 / (n.val : ℝ)) :=
  summable_of_sum_le (fun _ => by positivity) finite_bound

/-- The real sum of the reciprocals of the even pseudoprimes is
strictly less than `59 / 10000`. -/
theorem upper : (∑' n : evenPseudoprimes, 1 / (n.val : ℝ)) < 59 / 10000 :=
  (summable.tsum_le_of_sum_le finite_bound).trans_lt (by norm_num)

end MathlibExt.NumberTheory.EvenPseudoprimeSum
