/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Pumping
public import CSLibExt.Computability.Languages.ContextFree.Regular

/-!
# Binary words with a product-length final block
-/

@[expose] public section

open List

namespace Cslib.Language

/-- **Binary product language.** A word belongs when it can be written $0^m1^n0^{mn}$ for
$m,n\in\mathbb N$, where `false` represents $0$ and `true` represents $1$.

Source: Jeff Erickson, [*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
28 December 2018, Lecture 3 (Spring 2018), Exercise 3(t), p. 22 (PDF p. 57): the language. -/
def threeBlockProduct : Language Bool :=
  {w | ∃ m n : ℕ,
    w = List.replicate m false ++ List.replicate n true ++ List.replicate (m * n) false}

private abbrev blocks (a b c : ℕ) :=
  List.replicate a false ++ List.replicate b true ++ List.replicate c false

/-- **Membership for three specified runs.** For $a,b,c\in\mathbb N$, the word $0^a1^b0^c$
qualifies if and only if $b=0$ or $c=ab$. In the first case the two zero runs are indistinguishable.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
28 December 2018, Lecture 3, Exercise 3(t), p. 22 (PDF p. 57). The exercise gives the language and
asks for nonregularity. The membership criterion for three specified runs is proved here. -/
theorem mem_threeBlockProduct_iff {a b c : ℕ} :
    List.replicate a false ++ List.replicate b true ++ List.replicate c false ∈ threeBlockProduct ↔
      b = 0 ∨ c = a * b := by
  constructor
  · rintro ⟨m, n, h⟩
    by_cases hb : b = 0
    · exact Or.inl hb
    right
    have hones : b = n := by
      simpa [List.count_append, List.count_replicate] using congrArg (List.count true) h
    subst n
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
    have hfirst : a = m := by
      simpa [List.append_assoc, List.replicate_succ, List.idxOf_append, List.mem_replicate]
        using congrArg (List.idxOf true) h
    subst m
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_replicate] at hlen
    omega
  · rintro (rfl | rfl)
    · exact ⟨a + c, 0, by simp⟩
    · exact ⟨a, b, rfl⟩

-- After deletion, the surviving letters of each run still form a run of the same bit.
private theorem sublist_blocks {w : List Bool} {a b c : ℕ} (hw : w <+ blocks a b c) :
    ∃ i j k, i ≤ a ∧ j ≤ b ∧ k ≤ c ∧ w = blocks i j k := by
  obtain ⟨uv, z, rfl, huv, hz⟩ := List.sublist_append_iff.mp hw
  obtain ⟨u, v, rfl, hu, hv⟩ := List.sublist_append_iff.mp huv
  obtain ⟨i, hi, rfl⟩ := List.sublist_replicate_iff.mp hu
  obtain ⟨j, hj, rfl⟩ := List.sublist_replicate_iff.mp hv
  obtain ⟨k, hk, rfl⟩ := List.sublist_replicate_iff.mp hz
  exact ⟨i, j, k, hi, hj, hk, rfl⟩

-- Below the corner (N,N), losing even one unit in a factor costs at least N in the product.
private theorem product_gap {i j N : ℕ} (hi : i < N) (hj : j ≤ N) :
    i * j + N ≤ N * N := calc
  i * j + N ≤ i * N + N := Nat.add_le_add_right (Nat.mul_le_mul_left i hj) N
  _ = (i + 1) * N := (Nat.succ_mul i N).symm
  _ ≤ N * N := Nat.mul_le_mul_right N hi

/-- **No context-free grammar generates the binary product language.** The language of all
$0^m1^n0^{mn}$ with $m,n\in\mathbb N$ is not context-free.

Source: J. Erickson, *Models of Computation* (28 December 2018), Lecture 3, Exercise 3(t), p.
22, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
asks for nonregularity. The stronger exclusion of all context-free grammars is proved here. -/
theorem threeBlockProduct_not_isContextFree : ¬ threeBlockProduct.IsContextFree := by
  intro hCF
  obtain ⟨p, -, pump⟩ := IsContextFree.pumping hCF
  let N := p + 1
  have hN : p < N := Nat.lt_succ_self p
  obtain ⟨u, v, x, y, z, hsplit, hne, hshort, hpump⟩ :=
    pump (blocks N N (N * N)) ⟨N, N, rfl⟩ (by simp [blocks]; omega)
  have hdown : u ++ x ++ z ∈ threeBlockProduct := by simpa using hpump 0
  have hsub : u ++ x ++ z <+ blocks N N (N * N) := by
    rw [hsplit]
    exact (((List.sublist_append_left u v).append_right x).trans
      (List.sublist_append_left _ y)).append_right z
  obtain ⟨i, j, k, hi, hj, hk, hblocks⟩ := sublist_blocks hsub
  have hfull := congrArg List.length hsplit
  have hsmall := congrArg List.length hblocks
  have hpos : 0 < (v ++ y).length := List.length_pos_iff.mpr hne
  simp only [blocks, List.length_append, List.length_replicate] at hfull hsmall hshort hpos
  -- Less than a full middle run was deleted. The total loss also bounds the final run's loss.
  have hjpos : j ≠ 0 := by omega
  have htail : N * N < k + N := by omega
  rw [hblocks] at hdown
  obtain rfl : k = i * j := (mem_threeBlockProduct_iff.mp hdown).resolve_left hjpos
  have hi' : i = N := by
    by_contra! h
    have := product_gap (show i < N by omega) hj
    omega
  have hj' : j = N := by
    by_contra! h
    have := product_gap (show j < N by omega) hi
    rw [Nat.mul_comm j i] at this
    omega
  subst i j
  omega

/-- **The three-block product condition is not regular.** No finite automaton recognizes exactly
$\{0^m1^n0^{mn}\mid m,n\in\mathbb N\}$.

Source: J. Erickson, *Models of Computation* (28 December 2018), Lecture 3, Exercise 3(t), p.
22, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
asks for nonregularity of this language; the nonregularity conclusion is proved here. -/
theorem threeBlockProduct_not_isRegular : ¬ threeBlockProduct.IsRegular :=
  fun h => threeBlockProduct_not_isContextFree (IsRegular.isContextFree h)

end Cslib.Language
