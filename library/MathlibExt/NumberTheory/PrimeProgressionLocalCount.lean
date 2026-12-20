/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The local obstruction count for arithmetic progressions
-/

namespace ZMod
open Finset

open scoped Classical in
/-- **Local obstruction for a progression of primes.** For $k\ge1$ and prime $p$, the number of
ordered pairs $(a,d)$ modulo $p$ for which some $a+jd$ with $0\le j<k$ vanishes modulo $p$ is
$1+(p-1)\min(k,p)$. This counts residue pairs, not actual prime progressions.

Source: A. Granville, [*Prime Number Patterns*](https://dms.umontreal.ca/~andrew/PDF/PrimePattMonthly.pdf), §4.1, p. 292, computation of $\omega(p)$ around (4.3). -/
public theorem prime_progression_bad_pairs (p k : ℕ) [Fact p.Prime] (hk : 0 < k) :
    (univ.filter (fun u : ZMod p × ZMod p => ∃ j < k, u.1 + (j : ZMod p)*u.2 = 0)).card =
      1 + (p - 1) * min k p := by
  classical
  let P (a d : ZMod p) := ∃ j < k, a + (j : ZMod p)*d = 0
  have fiber (d : ZMod p) : ((univ : Finset (ZMod p)).filter (P · d)).card =
      if d = 0 then 1 else min k p := by
    split_ifs with hd
    · subst d
      have h₀ : univ.filter (P · (0 : ZMod p)) = {0} := by
        ext x; simp [P, show ∃ j : ℕ, j < k from ⟨0,hk⟩]
      rw [h₀, card_singleton]
    · let g (j : ℕ) := -((j : ZMod p)*d)
      have he : univ.filter (P · d) = (range (min k p)).image g := by
        ext a; simp only [mem_filter, mem_univ, true_and, mem_image, mem_range, P]
        constructor
        · rintro ⟨j,hj,h⟩
          refine ⟨j%p, lt_min ((Nat.mod_le _ _).trans_lt hj) (Nat.mod_lt _ (NeZero.pos p)), ?_⟩
          simpa [g] using (eq_neg_of_add_eq_zero_left h).symm
        · rintro ⟨j,hj,rfl⟩; exact ⟨j,(lt_min_iff.mp hj).1, by simp [g]⟩
      rw [he, card_image_of_injOn, card_range]
      intro i hi j hj hij
      have e : (i : ZMod p) = j := mul_right_cancel₀ hd (neg_injective hij)
      have h := congrArg ZMod.val e
      simpa only [val_natCast_of_lt (lt_min_iff.mp (mem_range.mp hi)).2,
        val_natCast_of_lt (lt_min_iff.mp (mem_range.mp hj)).2] using h
  change (univ.filter (fun u : ZMod p × ZMod p => P u.1 u.2)).card = _
  rw [card_filter, Fintype.sum_prod_type, sum_comm]
  simp_rw [← card_filter, fiber]
  have h₀ : univ.filter (fun x : ZMod p => x = 0) = {0} := by ext; simp
  have h₁ : univ.filter (fun x : ZMod p => ¬ x = 0) = univ.erase 0 := by ext; simp
  rw [sum_ite, h₀, h₁]; simp [card_erase_of_mem, ZMod.card]

end ZMod
