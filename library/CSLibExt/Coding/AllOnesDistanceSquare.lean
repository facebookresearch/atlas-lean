/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod

/-!
# Squaring the Hamming distance to an all-ones target

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §23.3, Theorem 23.3.4, algebraic construction in the proof, pp.
439–440.
-/

@[expose] public section

namespace Cslib.CodingTheory.LinearCode

open Finset

variable {ι : Type*}

/-- **Binary matrix code for the all-ones target.** Given a binary linear code $C$ on coordinates
$\iota$, take matrices indexed by $\iota\times\iota$. A matrix belongs to this code if its
$(i,j)$ entry is $u_j+v_j(i)$ for one word $u\in C$ and a family of words $v_j\in C$, one for
each column $j$. All additions are in the two-element field. This is a linear image of
$C\times C^{\iota}$, so the decomposition of a codeword need not be unique.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §23.3, proof of Theorem 23.3.4, pp. 439–440 (matrix construction).
-/
def allOnesSquare (C : LinearCode (ZMod 2) ι) : LinearCode (ZMod 2) (ι × ι) :=
  LinearMap.range ({
    toFun := fun p z ↦ p.1.val z.2 + (p.2 z.2).val z.1
    map_add' := by intro x y; funext z; exact add_add_add_comm _ _ _ _
    map_smul' := by intro c x; funext z; exact smul_add c _ _ |>.symm
    } : (C × (ι → C)) →ₗ[ZMod 2] (ι × ι → ZMod 2))

private lemma distance_by_columns [Fintype ι] (W : ι × ι → ZMod 2) :
    hammingDist W 1 = ∑ j, hammingDist (fun i ↦ W (i, j)) 1 := by
  simp only [hammingDist, card_filter, Fintype.sum_prod_type_right, Pi.one_apply]

private lemma zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) a

/-- **Exact squaring of distance to the ones vector.** Let $C$ be any binary linear code on a
finite coordinate set $\iota$. Let $d$ be the least number of positions where a word of $C$
differs from the word with every bit equal to one. Form the matrix code with entries
$u_j+v_j(i)$, where $u$ and all column words $v_j$ lie in $C$. Counting disagreements entry by
entry, the least distance of a matrix in this code to the all-ones matrix is $d^2$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §23.3, proof of Theorem 23.3.4, pp. 439–440. The assertion here is
the distance identity. -/
theorem distance_to_ones_allOnesSquare [Fintype ι] (C : LinearCode (ZMod 2) ι) :
    (⨅ W : allOnesSquare C, hammingDist W.val 1) = (⨅ u : C, hammingDist u.val 1) ^ 2 := by
  classical
  let d := ⨅ u : C, hammingDist u.val 1
  have count (u : ι → ZMod 2) : (∑ j, if u j = 1 then 0 else d) = hammingDist u 1 * d := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, Nat.cast_id]
    rfl
  obtain ⟨w, hw⟩ := ciInf_mem (fun u : C ↦ hammingDist u.val 1)
  change hammingDist w.val 1 = d at hw
  apply le_antisymm
  · let cols (j : ι) : C := if w.val j = 1 then 0 else w
    let W (z : ι × ι) := w.val z.2 + (cols z.2).val z.1
    have hW : W ∈ allOnesSquare C := ⟨(w, cols), rfl⟩
    apply (ciInf_le' _ (⟨W, hW⟩ : allOnesSquare C)).trans
    change hammingDist W 1 ≤ d ^ 2
    rw [distance_by_columns]
    have hcol (j : ι) : hammingDist (fun i ↦ W (i, j)) 1 = if w.val j = 1 then 0 else d := by
      rcases zero_or_one (w.val j) with hj | hj
      · simpa [W, cols, hj] using hw
      · simp [W, cols, hj]; rfl
    simp_rw [hcol]
    rw [count, hw, pow_two]
  · apply le_ciInf
    rintro ⟨W, ⟨⟨u, v⟩, rfl⟩⟩
    change d ^ 2 ≤ hammingDist (fun z : ι × ι ↦ u.val z.2 + (v z.2).val z.1) 1
    rw [distance_by_columns, pow_two]
    refine (Nat.mul_le_mul_right d (ciInf_le' _ u)).trans ?_
    rw [← count]
    refine sum_le_sum fun j _ ↦ ?_
    rcases zero_or_one (u.val j) with hj | hj
    · simpa [hj] using (ciInf_le' (fun c : C ↦ hammingDist c.val 1) (v j))
    · simp [hj]

end Cslib.CodingTheory.LinearCode
