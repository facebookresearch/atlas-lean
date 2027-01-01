/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.DecyclingSetFMoves
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Defs
import MathlibExt.Combinatorics.Enumerative.IdentityProductNecklaceComplete
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Size of the Mykkeltveit set

The canonical set has one representative per rotation class even at widths one and two.
Its exact size gives bounds on the scale `σ^w / w` and a lower bound for every universal
hitting set, independent of the length of the walks it hits.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.MykkeltveitDecyclingSet

open Finset MetaMathlibExt MetaMathlibExt.UniversalHittingSet
open Domains.Biology.ComputationalBiology.DecyclingSetFMoves

variable {σ w : ℕ} [NeZero w]

/-- Over an alphabet of size `σ ≥ 2`, the size of the canonical Mykkeltveit set at any
positive width is the totient-weighted necklace count.

Source: H. Zheng, C. Kingsford, G. Marçais, *Lower density selection schemes via small
universal hitting sets with short remaining path length*, Journal of Computational Biology
28(4) (2021), 395–409, Sections 2.1–2.2 and 3.1–3.4 (not read; unverified). -/
theorem mykkeltveitSet_ncard (hσ : 2 ≤ σ) :
    ((mykkeltveitSet σ w).ncard : ℚ) =
      (1 / (w : ℚ)) * ∑ d ∈ w.divisors, (d.totient : ℚ) * (σ : ℚ) ^ (w / d) := by
  have : NeZero σ := ⟨by omega⟩
  rw [IsMinimumDecyclingSet.ncard_eq mykkeltveitSet_isMinimumDecyclingSet]
  -- The product restriction is vacuous for the full group.
  have h := productInNecklace_count (Multiplicative (Fin σ)) Set.univ
    (fun _ _ _ ↦ Set.mem_univ _) w (NeZero.pos w)
  have hs : {O : Set (Fin w → Multiplicative (Fin σ)) | ∃ x,
      (List.ofFn x).prod ∈ (Set.univ : Set (Multiplicative (Fin σ))) ∧ O = tupleRotationOrbit x} =
      Set.range tupleRotationOrbit := by
    ext O
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_range, eq_comm]
  rw [hs] at h
  simp only [Set.mem_univ, Set.ofPred_true, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, Fintype.card_fin] at h
  refine h.trans (congrArg ((1 / (w : ℚ)) * ·) ?_)
  rw [← Nat.sum_div_divisors w (fun d ↦ (d.totient : ℚ) * (σ : ℚ) ^ (w / d))]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd' := Nat.pos_of_mem_divisors hd
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (NeZero.ne w), mul_assoc,
    ← pow_succ', Nat.sub_add_cancel hd']

/-- For `σ ≥ 2`, uniform bounds on the representative count at every positive width. Multiplying by
`w` avoids rounding the scale `σ^w / w`. -/
theorem mykkeltveitSet_ncard_bounds (hσ : 2 ≤ σ) :
    σ ^ w ≤ w * (mykkeltveitSet σ w).ncard ∧ w * (mykkeltveitSet σ w).ncard ≤ 2 * σ ^ w := by
  have hw := NeZero.pos w
  have he : w * (mykkeltveitSet σ w).ncard = ∑ d ∈ w.divisors, d.totient * σ ^ (w / d) := by
    have h := mykkeltveitSet_ncard (w := w) hσ
    rw [one_div, ← div_eq_inv_mul, eq_div_iff (by positivity), mul_comm] at h
    exact_mod_cast h
  rw [he, ← add_sum_erase _ _ (Nat.one_mem_divisors.mpr hw.ne'), Nat.totient_one,
    Nat.div_one, one_mul]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  -- Every nonidentity rotation fixes at most σ^(w/2) words.
  have hsum : ∑ d ∈ w.divisors.erase 1, d.totient * σ ^ (w / d) ≤ w * σ ^ (w / 2) := by
    calc
      _ ≤ ∑ d ∈ w.divisors.erase 1, d.totient * σ ^ (w / 2) := by
        refine sum_le_sum fun d hd ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
        obtain ⟨hd₁, hd₂⟩ := mem_erase.mp hd
        have := Nat.pos_of_mem_divisors hd₂
        exact Nat.div_le_div_left (by omega) (by decide)
      _ ≤ ∑ d ∈ w.divisors, d.totient * σ ^ (w / 2) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ ↦ Nat.zero_le _)
      _ = _ := by rw [← sum_mul, Nat.sum_totient]
  have hp : w ≤ σ ^ (w - w / 2) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show w - w / 2 ≠ 0 by omega)
    rw [hm, pow_succ]
    have hl : m < σ ^ m := Nat.lt_pow_self hσ
    exact le_trans (show w ≤ σ ^ m * 2 by omega) (Nat.mul_le_mul_left _ hσ)
  have hbound : w * σ ^ (w / 2) ≤ σ ^ w := by
    simpa only [← pow_add, Nat.sub_add_cancel (by omega : w / 2 ≤ w)] using
      Nat.mul_le_mul_right (σ ^ (w / 2)) hp
  omega

/-- Any set meeting all walks of a given length in the order-`w` de Bruijn graph over
`σ ≥ 2` letters has relative size at least `1/w`. -/
theorem one_div_le_relativeSize (hσ : 2 ≤ σ) {A : Set (Fin w → Fin σ)} {l : ℕ}
    (hA : HitsWalks A l) : 1 / (w : ℝ) ≤ relativeSize A := by
  have h := mykkeltveitSet_isMinimumDecyclingSet.2 A
    (isDecyclingSet_iff_exists_hitsWalks.mpr ⟨l, hA⟩)
  have ht := (mykkeltveitSet_ncard_bounds (w := w) hσ).1.trans (Nat.mul_le_mul_left _ h)
  have hw := NeZero.pos w
  rw [relativeSize, Fintype.card_fin, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, mul_comm]
  exact_mod_cast ht

end Domains.Biology.ComputationalBiology.MykkeltveitDecyclingSet
