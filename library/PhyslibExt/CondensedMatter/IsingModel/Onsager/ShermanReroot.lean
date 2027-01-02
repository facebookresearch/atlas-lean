/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanOrbitSum
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanSplit
import Mathlib.Algebra.Group.Fin.Basic

/-!

# Rerooting closed walks

Rotations of cyclic sequences, visit counts, and the rerooting identity for loop sums.

## i. Overview

The loop sum over cyclic sequences of length `n` that visit a directed edge `e` and avoid `r`,
divided by `n`, equals the sum over such sequences rooted at `e` (`v 0 = e`) with each term divided
by the number of visits to `e`. The proof marks one of the `n` positions, rotates the marked
position to the start, and uses that loop weights and visit counts are invariant under rotation. The
visit count equals the number of first-return factors of the rooted walk.

## ii. Key results

- `ons_rotate` : rotation of a cyclic sequence by `k` steps
- `ons_visitCount` : the number of visits of a sequence to `e`
- `ons_loopSum_div_length_eq_rerooted` : the rerooting identity
- `ons_firstReturnFactors_length` : visit count equals the number of first-return factors

## iii. Table of contents

- A. Rotations
- B. Visit counts
- C. Rerooting

## iv. References

- S. Sherman, *Combinatorial aspects of the Ising model for ferromagnetism. I. A conjecture of
  Feynman on paths and graphs*, J. Math. Phys. 1 (1960) 202-217

-/

@[expose] public section

namespace StatMech.Onsager

open Matrix BigOperators Finset

variable {E : Type*} [Fintype E] [DecidableEq E]
variable {n : ℕ} [NeZero n]

/-! ## A. Rotations -/

/-- Rotation of a cyclic sequence by `k` steps: `(ons_rotate k v) j = v (j + k)`. -/
def ons_rotate (k : Fin n) (v : Fin n → E) : Fin n → E :=
  fun j => v (j + k)

omit [Fintype E] [DecidableEq E] [NeZero n] in
@[simp] lemma ons_rotate_apply (k j : Fin n) (v : Fin n → E) :
    ons_rotate k v j = v (j + k) := rfl

omit [Fintype E] [DecidableEq E] in
@[simp] lemma ons_rotate_zero (k : Fin n) (v : Fin n → E) :
    ons_rotate k v 0 = v k := by
  simp [ons_rotate]

/-- Rotation by `k` as an equivalence of `Fin n → E`, with inverse the rotation by `-k`. -/
def ons_rotateEquiv (k : Fin n) : (Fin n → E) ≃ (Fin n → E) where
  toFun := ons_rotate k
  invFun := ons_rotate (-k)
  left_inv v := by
    funext j
    simp [ons_rotate, add_assoc]
  right_inv v := by
    funext j
    simp [ons_rotate, add_assoc]

omit [Fintype E] [DecidableEq E] in
lemma ons_rotate_eq_iterate (k : Fin n) (v : Fin n → E) :
    ons_rotate k v = ons_cyclicShift^[k.val] v := by
  rw [ons_cyclicShift_iterate_apply]
  funext j
  unfold ons_rotate
  congr 1
  apply Fin.ext
  simp

lemma ons_loopWeight_rotate (Lambda : Matrix E E ℂ) (k : Fin n) (v : Fin n → E) :
    ons_loopWeight Lambda (ons_rotate k v) = ons_loopWeight Lambda v := by
  rw [ons_rotate_eq_iterate]
  exact ons_iterate_inv (ons_loopWeight_cyclicShift Lambda) v k.val

/-! ## B. Visit counts -/

/-- The number of positions `k` with `v k = e`. -/
def ons_visitCount (e : E) (v : Fin n → E) : ℕ :=
  Fintype.card {k : Fin n // v k = e}

omit [Fintype E] [NeZero n] in
lemma ons_visitCount_eq_card_filter (e : E) (v : Fin n → E) :
    ons_visitCount e v = (Finset.univ.filter fun k : Fin n => v k = e).card := by
  unfold ons_visitCount
  rw [← Finset.card_subtype]
  simp

omit [Fintype E] [NeZero n] in
lemma ons_visitCount_pos_iff (e : E) (v : Fin n → E) :
    0 < ons_visitCount e v ↔ ∃ k, v k = e := by
  rw [ons_visitCount_eq_card_filter, Finset.card_pos]
  rw [Finset.filter_nonempty_iff]
  simp

omit [Fintype E] in
lemma ons_visitCount_rotate (e : E) (k : Fin n) (v : Fin n → E) :
    ons_visitCount e (ons_rotate k v) = ons_visitCount e v := by
  unfold ons_visitCount
  apply Fintype.card_congr
  exact
    { toFun := fun j => ⟨j.1 + k, j.2⟩
      invFun := fun j => ⟨j.1 - k, by
        simpa [ons_rotate, sub_add_cancel] using j.2⟩
      left_inv := fun j => by ext; simp
      right_inv := fun j => by ext; simp }

omit [Fintype E] [DecidableEq E] in
lemma ons_avoids_rotate (r : E) (k : Fin n) (v : Fin n → E) :
    (∀ j, ons_rotate k v j ≠ r) ↔ ∀ j, v j ≠ r := by
  constructor
  · intro h j
    have := h (j - k)
    simpa [ons_rotate, sub_add_cancel] using this
  · intro h j
    exact h (j + k)

/-! ## C. Rerooting -/

/-- The rooted term: the loop weight of `v` divided by its number of visits to `e`, when `v` starts
at `e` and avoids `r`. -/
private noncomputable def ons_rerootTerm (Lambda : Matrix E E ℂ) (e r : E)
    (v : Fin n → E) : ℂ :=
  if (∀ j, v j ≠ r) ∧ v 0 = e then
    ons_loopWeight Lambda v / (ons_visitCount e v : ℂ)
  else 0

/-- The marked term: as `ons_rerootTerm`, with position `k` marked instead of position `0`. -/
private noncomputable def ons_markedTerm (Lambda : Matrix E E ℂ) (e r : E)
    (k : Fin n) (v : Fin n → E) : ℂ :=
  if (∀ j, v j ≠ r) ∧ v k = e then
    ons_loopWeight Lambda v / (ons_visitCount e v : ℂ)
  else 0

private lemma ons_sum_marks_recovers_weight (Lambda : Matrix E E ℂ) (e r : E)
    (v : Fin n → E) :
    (∑ k : Fin n, ons_markedTerm Lambda e r k v) =
      if (∀ j, v j ≠ r) ∧ (∃ k, v k = e) then ons_loopWeight Lambda v else 0 := by
  by_cases hav : ∀ j, v j ≠ r
  · simp only [ons_markedTerm, and_iff_right hav, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, ← ons_visitCount_eq_card_filter, ← ons_visitCount_pos_iff]
    split_ifs with h
    · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h.ne')
    · rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero, zero_mul]
  · simp [ons_markedTerm, hav]

lemma ons_loopSum_div_length_eq_rerooted (Lambda : Matrix E E ℂ) (e r : E) :
    (∑ v ∈ Finset.univ.filter (fun v : Fin n → E =>
        (∃ k, v k = e) ∧ ∀ j, v j ≠ r), ons_loopWeight Lambda v) / (n : ℂ) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin n → E =>
        v 0 = e ∧ ∀ j, v j ≠ r),
        ons_loopWeight Lambda v / (ons_visitCount e v : ℂ) := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hdouble :
      (∑ v : Fin n → E, ∑ k : Fin n, ons_markedTerm Lambda e r k v) =
        (n : ℂ) * ∑ v : Fin n → E, ons_rerootTerm Lambda e r v := by
    rw [Finset.sum_comm]
    trans ∑ _k : Fin n, ∑ v : Fin n → E, ons_rerootTerm Lambda e r v
    · refine Finset.sum_congr rfl fun k _ => Fintype.sum_equiv (ons_rotateEquiv k) _ _ fun v => ?_
      simp only [ons_markedTerm, ons_rerootTerm, ons_rotateEquiv, Equiv.coe_fn_mk,
        ons_avoids_rotate, ons_rotate_zero, ons_loopWeight_rotate, ons_visitCount_rotate]
    · simp
  simp only [ons_sum_marks_recovers_weight, ons_rerootTerm] at hdouble
  simp only [Finset.sum_filter, and_comm (b := ∀ j, _ ≠ r)]
  exact (div_eq_iff hn).2 (hdouble.trans (mul_comm _ _))

omit [Fintype E] in
lemma ons_firstReturnFactors_length (e : E) (v : Fin n → E) (hroot : v 0 = e) :
    (ons_firstReturnFactors e (List.ofFn v ++ [e])).length = ons_visitCount e v := by
  have hhead : (List.ofFn v ++ [e]).head? = some e := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    subst n
    rw [List.ofFn_succ]
    simp [hroot]
  have hlast : (List.ofFn v ++ [e]).getLast? = some e := by simp
  have hspec := ons_firstReturnFactors_spec e (List.ofFn v ++ [e]) hhead hlast
  have hcount := ons_count_glue_firstReturn e
    (ons_firstReturnFactors e (List.ofFn v ++ [e])) hspec.2.1
  rw [hspec.2.2, List.count_append, ons_count_ofFn_eq_visitCount] at hcount
  simp only [List.count_singleton_self] at hcount
  unfold ons_visitCount
  omega

end StatMech.Onsager
