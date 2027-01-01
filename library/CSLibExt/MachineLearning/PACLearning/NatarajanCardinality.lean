/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.NatarajanSum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! # Natarajan's cardinality bound

Evaluating on an enumeration of the whole domain counts the concepts themselves. To bound
Natarajan's sum, we adapt the binomial comparison in `NatarajanSum` to retain the weight
`k.choose 2` instead of bounding it separately.
-/

namespace Cslib.MachineLearning.PACLearning

/-- A class `C` of functions on a finite domain of size `n` with `k ≥ 1` labels and Natarajan
dimension `d` has at most `n ^ d * k ^ (2 * d)` members. Here `d` is the least natural number
such that `C` N-shatters no set of `d + 1` points. This gives dimension zero for the empty
class and for an empty domain, where `0 ^ 0 = 1`.

Source: [S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms* (authors' 2014 manuscript, Definitions 29.1–29.2 and Lemma 29.4,
pp. 403–404)][shalevShwartzBenDavid2014uml].
See also [B. K. Natarajan, *On Learning Sets and Functions*, Machine Learning 4
(1989, pp. 67–97)][natarajan1989learning] (not read; unverified). -/
public theorem natarajan_cardinality_bound {α β : Type*} [fα : Fintype α] [fβ : Fintype β]
    (C : ConceptClass α β) (d : ℕ) (hk : 1 ≤ Fintype.card β)
    (hd : IsLeast {m : ℕ | NDimLE C m} d) :
    C.ncard ≤ Fintype.card α ^ d * Fintype.card β ^ (2 * d) := by
  let n := Fintype.card α
  let k := Fintype.card β
  let x := (Fintype.equivFin α).symm
  have hdn : d ≤ n := by
    apply hd.2
    intro s hs
    exact absurd s.card_le_univ (by rw [hs]; exact Nat.not_succ_le_self n)
  calc
    C.ncard = ((fun c : α → β => c ∘ x) '' C).ncard :=
      (Set.ncard_image_of_injective C x.surjective.injective_comp_right).symm
    _ ≤ ∑ i ∈ Finset.range (d + 1), n.choose i * k.choose 2 ^ i :=
      (natarajan_lemma_sum C d hd.1 n x).1
    _ ≤ (n * k.choose 2 + 1) ^ d := by
      rw [add_pow]
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [one_pow, mul_one, Nat.cast_id, mul_pow]
      exact (Nat.mul_le_mul_right _ (Nat.choose_le_pow n i)).trans
        (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Finset.mem_range_succ_iff.mp hi)))
    _ ≤ (n * k ^ 2) ^ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · simp
      exact Nat.pow_le_pow_left (Nat.mul_lt_mul_of_pos_left
        (Nat.choose_lt_pow (Nat.ne_of_gt hk) le_rfl) (hdpos.trans_le hdn)) d
    _ = n ^ d * k ^ (2 * d) := by rw [mul_pow, pow_mul]

end Cslib.MachineLearning.PACLearning
