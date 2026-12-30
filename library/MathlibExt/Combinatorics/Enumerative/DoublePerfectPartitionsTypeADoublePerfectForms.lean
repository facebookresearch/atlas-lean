/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitions
import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectLeeForms

/-!
# Shapes of Type-A double-perfect partitions

For `r ≥ 1` and `N ≥ 2 * (r + 1)`, every Type-A double-perfect partition of `N`
of order `r` has one of two shapes: either it is `r + 1` ones together with
MacMahon's partition of an ordered factorization of `N - r` into factors at
least `2` that starts with `r + 1`, or it is MacMahon's partition of such a
factorization not starting with `r + 1`, together with one part `r + 1`. The
proof goes through MacMahon's bijection between perfect partitions and ordered
factorizations, using `exists_factorization_of_perfect` for surjectivity.

## References

* Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
  Article A109, Corollary 2 with displays (14)-(17) (`integers-2025-A109-cor-2`).
-/

namespace MetaMathlibExt

@[expose] public section

-- If the first factor of a factorization is at least `2`, it is one more than the number of parts
-- `1` of its MacMahon partition.
theorem count_one_perfectPartitionOfFactorization (b : ℕ) (hb : 2 ≤ b)
    (bs : List ℕ) :
    (perfectPartitionOfFactorization (b :: bs)).count 1 = b - 1 := by
  simp only [perfectPartitionOfFactorization, Multiset.count_add,
    Multiset.count_replicate_self]
  have hnone : ((perfectPartitionOfFactorization bs).map (b * ·)).count 1 = 0 := by
    apply Multiset.count_eq_zero_of_notMem
    intro hmem
    obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp hmem
    rcases x with _ | x
    · simp at hx
    · have hle : 2 ≤ b * (x + 1) := by
        rw [mul_add, mul_one]
        exact le_add_left hb
      omega
  rw [hnone, add_zero]

/-- **Shapes of Type-A double-perfect partitions.** Let $r \ge 1$ and $N \ge 2(r+1)$. For a
finite sequence $(a_1, \dots, a_k)$ write
$P(a_1, \dots, a_k) = (1^{a_1-1}, a_1^{a_2-1}, \dots, (a_1\cdots a_{k-1})^{a_k-1})$ for the
partition that MacMahon's bijection attaches to the ordered factorization $a_1 \cdots a_k$,
where $x^e$ denotes $e$ parts equal to $x$, and let $\cup$ join parts with multiplicity. Every
Type-A double-perfect partition $\lambda$ of $N$ of order $r$ has one of two shapes. Either
there are $k \ge 1$ and integers $a_2, \dots, a_k \ge 2$ with $(r+1) a_2 \cdots a_k = N - r$ and
$\lambda = (1^{r+1}) \cup P(r+1, a_2, \dots, a_k) =
(1^{2r+1}, (r+1)^{a_2-1}, ((r+1)a_2)^{a_3-1}, \dots)$; or there are $k \ge 0$ and integers
$a_1, \dots, a_k \ge 2$ with $a_1 \cdots a_k = N - r$, with $a_1 \ne r + 1$ if $k \ge 1$, and
$\lambda = P(a_1, \dots, a_k) \cup (r+1)$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Corollary 2 with displays (14)-(17) (`integers-2025-A109-cor-2`). -/
public theorem typeADoublePerfect_forms (r N : ℕ) (hr : 1 ≤ r) (hN : 2 * (r + 1) ≤ N)
    (l : Multiset ℕ) (hl : IsTypeADoublePerfect r N l) :
    (∃ as : List ℕ, (∀ a ∈ as, 2 ≤ a) ∧ (r + 1) * as.prod = N - r ∧
      l = Multiset.replicate (r + 1) 1 + perfectPartitionOfFactorization ((r + 1) :: as)) ∨
    (∃ as : List ℕ, (∀ a ∈ as, 2 ≤ a) ∧ as.prod = N - r ∧ as.head? ≠ some (r + 1) ∧
      l = perfectPartitionOfFactorization as + {r + 1})
    := by
  obtain ⟨β, hβ, hcase⟩ := (isTypeADoublePerfect_iff r N hr hN l).mp hl
  have hNr : N - r - 1 + 1 = N - r := by omega
  obtain ⟨bs, hbs2, hbsprod, hbsP⟩ :=
    exists_factorization_of_perfect (N - r - 1) β hβ
  rw [hNr] at hbsprod
  rcases bs with _ | ⟨b, bs'⟩
  · simp [List.prod_nil] at hbsprod
    omega
  have hb2 : 2 ≤ b := hbs2 b (by simp)
  have hcount := count_one_perfectPartitionOfFactorization b hb2 bs'
  rw [hbsP] at hcount
  rcases hcase with ⟨hc, rfl⟩ | ⟨hcne, -, rfl⟩
  · have hb : b = r + 1 := by omega
    subst hb
    refine Or.inl ⟨bs', fun a ha => hbs2 a (by simp [ha]), ?_, ?_⟩
    · rw [List.prod_cons] at hbsprod
      exact hbsprod
    · rw [← hbsP, add_comm]
  · refine Or.inr ⟨b :: bs', hbs2, hbsprod, ?_, ?_⟩
    · simp only [List.head?_cons, ne_eq, Option.some.injEq]
      omega
    · rw [← hbsP]

end

end MetaMathlibExt
