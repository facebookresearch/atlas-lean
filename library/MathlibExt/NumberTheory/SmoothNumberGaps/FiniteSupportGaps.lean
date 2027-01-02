/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Choose
import MathlibExt.NumberTheory.SmoothNumberGaps.FourthPowerGap

/-!
# Small gaps on a fixed finite support

Split the prime exponents into multiples of four and remainders. The latter
give bounded coefficients, so a finite maximum of fourth-power gap bounds
suffices for the whole support.
-/

open Finset

namespace MathlibExt.NumberTheory.SmoothNumberGaps

private theorem split_fourth {S : Finset ℕ} {x : ℕ} (hx : 0 < x) (hs : x.primeFactors ⊆ S) :
    ∃ a u : ℕ, 0 < a ∧ a ≤ ∏ p ∈ S, (p + 1) ^ 3 ∧ x = a * u ^ 4 := by
  let a := ∏ p ∈ x.primeFactors, p ^ (x.factorization p % 4)
  let u := ∏ p ∈ x.primeFactors, p ^ (x.factorization p / 4)
  have he : x = a * u ^ 4 := by
    refine (Nat.prod_primeFactors_pow_factorization hx.ne').trans ?_
    unfold a u
    rw [← prod_pow, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    rw [← pow_mul, ← pow_add, Nat.mul_comm (_ / 4), Nat.mod_add_div]
  refine ⟨a, u, Nat.pos_of_mul_pos_right (he ▸ hx), ?_, he⟩
  calc
    a ≤ ∏ p ∈ x.primeFactors, (p + 1) ^ 3 := by
      refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p _ => ?_)
      exact (Nat.pow_le_pow_left (Nat.le_succ p) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos p) (by omega))
    _ ≤ _ := prod_mono_set_of_one_le₀ (fun p : ℕ => one_le_pow₀ (Nat.succ_pos p)) hs

/-- Fix a finite set of naturals `S` and a natural bound `H`. Among positive
integers `x < y ≤ x + H` whose prime factors all lie in `S`, the smaller
integer `x` is bounded in terms of `S` and `H`. -/
public theorem finite_support_gap_bound (S : Finset ℕ) (H : ℕ) :
    ∃ N : ℕ, ∀ x y : ℕ, 0 < x → x < y → y ≤ x + H →
      x.primeFactors ⊆ S → y.primeFactors ⊆ S → x ≤ N := by
  choose! N hN using fun a d : ℕ => fun ha : 0 < a => fun hd : 0 < d =>
    fourth_power_gap_bound ha hd H
  let T := range ((∏ p ∈ S, (p + 1) ^ 3) + 1)
  refine ⟨(T ×ˢ T).sup (fun t => N t.1 t.2), fun x y hx hxy hh hs ht => ?_⟩
  obtain ⟨d, v, hd, hdT, rfl⟩ := split_fourth hx hs
  obtain ⟨a, u, ha, haT, rfl⟩ := split_fourth (hx.trans hxy) ht
  have hm : (a, d) ∈ T ×ˢ T :=
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le haT), mem_range.mpr (Nat.lt_succ_of_le hdT)⟩
  exact (hN a d ha hd u v hxy hh).trans (le_sup (f := fun t => N t.1 t.2) hm)

end MathlibExt.NumberTheory.SmoothNumberGaps
