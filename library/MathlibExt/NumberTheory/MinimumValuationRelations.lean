/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A prime-adic restriction on additive relations

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), §9.2, proof of Lemma 9.5.
-/

namespace Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma other_min (p : ℕ) (hp : p.Prime) (a : ι → ℕ) (ha : ∀ j, a j ≠ 0)
    (S : Finset ι) (h : ∑ j ∈ S, a j = ∑ j ∈ Sᶜ, a j) {i : ι} (hi : i ∈ S)
    (hm : ∀ j, (a i).factorization p ≤ (a j).factorization p) :
    ∃ j ≠ i, (a j).factorization p = (a i).factorization p := by
  by_contra! hn
  let d := p ^ ((a i).factorization p + 1)
  have hd (j : ι) (hj : j ≠ i) : d ∣ a j := (hp.pow_dvd_iff_le_factorization (ha j)).mpr
    (by have := hm j; have := hn j hj; omega)
  have hl : d ∣ ∑ j ∈ S.erase i, a j := dvd_sum fun j hj => hd j (mem_erase.mp hj).1
  have hr : d ∣ ∑ j ∈ Sᶜ, a j := dvd_sum fun j hj => hd j (fun e => (mem_compl.mp hj) (e ▸ hi))
  rw [← h, ← add_sum_erase S _ hi] at hr
  have H : d ∣ a i := (Nat.dvd_add_iff_left hl).mpr hr
  have := (hp.pow_dvd_iff_le_factorization (ha i)).mp H; omega

/-- **The least valuation in a positive additive relation occurs twice.**
Let $p$ be a prime, $I$ a nonempty finite index set, $S\subseteq I$, and $a_i$ positive
integers indexed by $I$. If $\sum_{i\in S}a_i=\sum_{i\notin S}a_i$, then there are distinct
indices attaining the least exponent of $p$ in the prime factorizations of the $a_i$.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §9.2, proof of Lemma 9.5, p. 45. The arbitrary partition form is derived here by the same divisibility argument. -/
public theorem minimum_valuation_twice [Nonempty ι] {p : ℕ} (hp : p.Prime) (a : ι → ℕ)
    (ha : ∀ i, a i ≠ 0) (S : Finset ι) (h : ∑ i ∈ S, a i = ∑ i ∈ Sᶜ, a i) :
    ∃ i j : ι, i ≠ j ∧ (a i).factorization p = (a j).factorization p ∧
      ∀ l, (a i).factorization p ≤ (a l).factorization p := by
  obtain ⟨i,-,hm⟩ := exists_min_image univ (fun j => (a j).factorization p) univ_nonempty
  have H := fun j => hm j (mem_univ j)
  by_cases hi : i ∈ S
  · obtain ⟨j,hj,e⟩ := other_min p hp a ha S h hi H
    exact ⟨i,j,hj.symm,e.symm,H⟩
  · obtain ⟨j,hj,e⟩ := other_min p hp a ha Sᶜ (by simpa using h.symm) (mem_compl.mpr hi) H
    exact ⟨i,j,hj.symm,e.symm,H⟩

/-- **An upper bound for relations from tied valuation pairs.**
Fix a prime $p$, a finite set $A$ of positive integers, a nonempty finite linearly ordered index
set $I$, and $S\subseteq I$. Let $R$ consist of all tuples $a\in A^I$ with identical sums on
$S$ and its complement. Then $|R|$ is at most the sum, over $i<j$ in $I$, of the number of
members of $R$ on which $i$ and $j$ both attain the least $p$-adic valuation. A tuple with
more than two minimizing indices can be counted more than once on the right.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §9.2, proof of Lemma 9.5, p. 45, for the pair covering; the partition form is derived here. -/
public theorem card_relations_le_sum_minimum_pairs {I : Type*} [Fintype I] [LinearOrder I]
    [Nonempty I] {p : ℕ} (hp : p.Prime) (A : Finset ℕ) (hA : 0 ∉ A) (S : Finset I) :
    let R := univ.filter fun a : I → A => (∑ i ∈ S, (a i : ℕ)) = ∑ i ∈ Sᶜ, (a i : ℕ)
    let v := fun (a : I → A) i => (a i : ℕ).factorization p
    R.card ≤ ∑ u ∈ (univ : Finset (I × I)).filter (fun u => u.1 < u.2),
      (R.filter fun a => v a u.1 = v a u.2 ∧ ∀ i, v a u.1 ≤ v a i).card := by
  intro R v
  let P := (univ : Finset (I × I)).filter (fun u => u.1 < u.2)
  let T := fun u : I × I => R.filter fun a => v a u.1 = v a u.2 ∧ ∀ i, v a u.1 ≤ v a i
  refine (card_le_card (t := P.biUnion T) ?_).trans card_biUnion_le
  intro a ha
  obtain ⟨i,j,hij,he,hm⟩ := minimum_valuation_twice hp (fun i => (a i : ℕ))
    (fun i h0 => hA (h0 ▸ (a i).2)) S (mem_filter.mp ha).2
  change v a i = v a j at he
  change ∀ l, v a i ≤ v a l at hm
  rcases lt_or_gt_of_ne hij with h | h
  · exact mem_biUnion.mpr ⟨(i,j),by simpa [P] using h,mem_filter.mpr ⟨ha,he,hm⟩⟩
  · exact mem_biUnion.mpr ⟨(j,i),by simpa [P] using h,mem_filter.mpr ⟨ha,he.symm,he ▸ hm⟩⟩

end Finset
