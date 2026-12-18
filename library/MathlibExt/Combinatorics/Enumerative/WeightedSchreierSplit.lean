/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeightedSchreier

/-!
# Splitting weighted Schreier sets at the zero-weight element

## References

* Hùng Việt Chu and Zachary Louis Vasseur, *Weighted Schreier-type Sets and the
  Fibonacci Sequence*, The Fibonacci Quarterly 62 (2024), no. 4, pp. 305–315.
  See the alternative proof of Theorem 1.1 (p. 308) for the split at the zero-weight element
  on the diagonal. https://www.mathstat.dal.ca/FQ/Papers/62-4/chu08302024rev.pdf

For the general formula in Theorem 1.2, the diagonal contributions and the final
binomial sum each satisfy the Pascal recursion of the weighted counts.
-/

namespace MetaMathlibExt

open Finset

/-- **Splitting at the zero-weight element.** For `1 ≤ k ≤ n`, count the nonmaximal Schreier
subsets of `[1,n]` that omit `k`. They contribute once as they are, and once more with `k` inserted
if their cardinality is strictly less than `k`. -/
public theorem weightedSchreierCount_eq_card_omit_add_card_insert {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    let gap := ((Icc 1 n).erase k).powerset.filter fun E ↦ ∀ m ∈ E, E.card < m
    weightedSchreierCount k n = gap.card + (gap.filter fun E ↦ E.card < k).card := by
  dsimp only
  let F := (Icc 1 n).powerset.filter fun E ↦ ∀ m ∈ E, (E.erase k).card < m
  let G := ((Icc 1 n).erase k).powerset.filter fun E ↦ ∀ m ∈ E, E.card < m
  have hkI : k ∈ Icc 1 n := mem_Icc.mpr ⟨hk, hkn⟩
  have hnot {E : Finset ℕ} (hE : E ∈ G) : k ∉ E := by
    exact fun hkE ↦ (notMem_erase _ _) (mem_powerset.mp (mem_filter.mp hE).1 hkE)
  have hOmit : F.filter (fun E ↦ k ∉ E) = G := by
    ext E
    simp only [F, G, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hsub, hlt⟩, hne⟩
      exact ⟨fun m hm ↦ mem_erase.mpr ⟨fun he ↦ hne (he ▸ hm), hsub hm⟩,
        by simpa only [erase_eq_of_notMem hne] using hlt⟩
    · rintro ⟨hsub, hlt⟩
      have hne : k ∉ E := fun he ↦ (notMem_erase _ _) (hsub he)
      exact ⟨⟨fun m hm ↦ mem_of_mem_erase (hsub hm),
        by simpa only [erase_eq_of_notMem hne] using hlt⟩, hne⟩
  have hInsert : (G.filter fun E ↦ E.card < k).card = (F.filter fun E ↦ k ∈ E).card := by
    apply card_bij (fun E _ ↦ insert k E)
    · intro E hE
      obtain ⟨hG, hcard⟩ := mem_filter.mp hE
      obtain ⟨hsub, hlt⟩ := mem_filter.mp hG
      refine mem_filter.mpr ⟨?_, mem_insert_self k E⟩
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
      · intro m hm
        rcases mem_insert.mp hm with rfl | hm
        · exact hkI
        · exact mem_of_mem_erase (mem_powerset.mp hsub hm)
      · intro m hm
        rw [erase_insert (hnot hG)]
        rcases mem_insert.mp hm with rfl | hm
        · exact hcard
        · exact hlt m hm
    · intro E hE D hD heq
      exact (erase_insert (hnot (mem_filter.mp hE).1)).symm.trans
        ((congrArg (fun S : Finset ℕ ↦ S.erase k) heq).trans
          (erase_insert (hnot (mem_filter.mp hD).1)))
    · intro E hE
      obtain ⟨hF, hkE⟩ := mem_filter.mp hE
      obtain ⟨hsub, hlt⟩ := mem_filter.mp hF
      refine ⟨E.erase k, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩, hlt k hkE⟩,
        insert_erase hkE⟩
      · intro m hm
        exact mem_erase.mpr ⟨ne_of_mem_erase hm, mem_powerset.mp hsub (mem_of_mem_erase hm)⟩
      · intro m hm
        exact hlt m (mem_of_mem_erase hm)
  simp only [weightedSchreierCount, filter_ne']
  change F.card = G.card + (G.filter fun E ↦ E.card < k).card
  rw [hInsert, ← hOmit, Nat.add_comm, card_filter_add_card_filter_not]

open Finset in
/-- **Diagonal weighted Schreier counts.** For every natural number $n \ge 1$, the weighted
Schreier count satisfies $a_{n,n} = 2F_n$, where $F_n$ is the $n$-th Fibonacci number
($F_0 = 0$, $F_1 = 1$).

Source: Hùng Việt Chu and Zachary Louis Vasseur, *Weighted Schreier-type Sets and the
Fibonacci Sequence*, The Fibonacci Quarterly 62 (2024), no. 4, Theorem 1.1
(`fq-2024-chu08302024rev-thm-1.1`). -/
public theorem weightedSchreierCount_diag {n : ℕ} (hn : 1 ≤ n) :
    weightedSchreierCount n n = 2 * Nat.fib n := by
  rw [weightedSchreierCount_eq_card_omit_add_card_insert hn le_rfl]
  have hI : (Icc 1 n).erase n = Icc 1 (n - 1) := by
    ext x
    simp only [mem_erase, mem_Icc]
    omega
  rw [hI]
  let G := (Icc 1 (n - 1)).powerset.filter fun E ↦ ∀ m ∈ E, E.card < m
  change G.card + (G.filter fun E ↦ E.card < n).card = _
  have hlt : n - 1 < n := by omega
  have hAll : (G.filter fun E ↦ E.card < n) = G := by
    apply filter_eq_self.mpr
    intro E hE
    have hsub := mem_powerset.mp (mem_filter.mp hE).1
    exact (card_le_card hsub).trans_lt (by simpa [Nat.card_Icc] using hlt)
  -- The smaller board omits the zero-weight element, so its weight is the ordinary cardinality.
  have hG : G.card = weightedSchreierCount n (n - 1) := by
    unfold weightedSchreierCount
    apply congrArg Finset.card
    dsimp only [G]
    apply filter_congr
    intro E hE
    have hnot : n ∉ E := fun h ↦ hlt.not_ge (mem_Icc.mp (mem_powerset.mp hE h)).2
    simp only [filter_ne', erase_eq_of_notMem hnot]
  rw [hAll, hG, weightedSchreierCount_of_lt hlt, Nat.sub_add_cancel hn, two_mul]


-- The last term of this sum has Fibonacci multiplier `fib 1 = 1`.
private def diagonalTerms (k l : ℕ) : ℕ :=
  ∑ i ∈ range k, l.choose i * Nat.fib (k - i)

private def upperTerms (k l : ℕ) : ℕ :=
  ∑ j ∈ range (l + 1), j.choose (l + k - j)

private theorem diagonalTerms_succ (k l : ℕ) :
    diagonalTerms (k + 1) (l + 1) = diagonalTerms (k + 1) l + diagonalTerms k l := by
  unfold diagonalTerms
  rw [sum_range_succ', sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul]
  rw [add_right_comm _ (Nat.fib (k + 1)), ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.choose_succ_succ', Nat.add_mul, Nat.add_sub_add_right]
  ac_rfl

private theorem upperTerms_succ {k : ℕ} (hk : 2 ≤ k) (l : ℕ) :
    upperTerms k (l + 1) = upperTerms k l + upperTerms (k - 1) l := by
  unfold upperTerms
  rw [sum_range_succ', ← sum_add_distrib]
  simp only [Nat.sub_zero, Nat.choose_eq_zero_of_lt (show 0 < l + 1 + k by omega), add_zero]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have h : l + 1 + k - (j + 1) = (l + (k - 1) - j) + 1 := by omega
  rw [h, Nat.choose_succ_succ', show l + (k - 1) - j + 1 = l + k - j by omega]
  exact Nat.add_comm _ _

private theorem upperTerms_one (l : ℕ) : upperTerms 1 l + 1 = Nat.fib (l + 2) := by
  rw [Nat.fib_succ_eq_sum_choose, Finset.Nat.antidiagonal_eq_map, sum_map, sum_range_succ]
  change upperTerms 1 l + 1 = upperTerms 1 l + (l + 1).choose (l + 1 - (l + 1))
  rw [Nat.sub_self, Nat.choose_zero_right]

private theorem upperTerms_eq_Icc {k : ℕ} (hk : 1 ≤ k) (l : ℕ) :
    upperTerms k l = ∑ j ∈ Icc 1 l, j.choose (l - j + k) := by
  have h : (range (l + 1)).erase 0 = Icc 1 l := by
    ext j
    simp only [mem_erase, mem_range, mem_Icc]
    omega
  unfold upperTerms
  rw [← sum_erase_add (range (l + 1)) (fun j => j.choose (l + k - j))
    (show 0 ∈ range (l + 1) from mem_range.mpr (Nat.succ_pos l)),
    Nat.sub_zero, Nat.choose_eq_zero_of_lt (show 0 < l + k by omega), add_zero, h]
  apply sum_congr rfl
  intro j hj
  have hj' := (mem_Icc.mp hj).2
  rw [show l + k - j = l - j + k by omega]

private theorem weightedSchreierCount_eq_terms {k : ℕ} (hk : 1 ≤ k) (l : ℕ) :
    weightedSchreierCount k (k + l) = 2 * diagonalTerms k l + upperTerms k l := by
  induction l generalizing k with
  | zero =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [Nat.add_zero, weightedSchreierCount_diag (Nat.succ_pos _)]
    simp [diagonalTerms, upperTerms, sum_range_succ', Nat.choose_zero_succ]
  | succ l ih =>
    obtain rfl | hk' := eq_or_lt_of_le hk
    · rw [weightedSchreierCount_one]
      have h := upperTerms_one (l + 1)
      simp [diagonalTerms]
      omega
    · have h2 : 2 ≤ k := hk'
      rw [weightedSchreierCount_recurrence hk (by omega) (by omega),
        show k + (l + 1) - 1 = k + l by omega,
        show k + (l + 1) - 2 = (k - 1) + l by omega,
        ih hk, ih (show 1 ≤ k - 1 by omega), upperTerms_succ h2]
      have hd : diagonalTerms k (l + 1) = diagonalTerms k l + diagonalTerms (k - 1) l := by
        simpa only [Nat.sub_add_cancel hk] using diagonalTerms_succ (k - 1) l
      rw [hd, Nat.mul_add]
      ac_rfl

/-- **Weighted Schreier counts on and above the diagonal.** Let $a_{k,n}$ be the weighted
Schreier count and let $F_n$ denote the Fibonacci numbers, with $F_0 = 0$ and $F_1 = 1$. For all
$k \ge 2$ and $\ell \ge 0$,
$a_{k,k+\ell} = 2\sum_{i=0}^{k-2} \binom{\ell}{i} F_{k-i} + 2\binom{\ell}{k-1} +
\sum_{j=1}^{\ell} \binom{j}{\ell-j+k}$.

Source: Hùng Việt Chu and Zachary Louis Vasseur, *Weighted Schreier-type Sets and the
Fibonacci Sequence*, The Fibonacci Quarterly 62 (2024), no. 4, Theorem 1.2, case `k ≥ 2`,
`ℓ ≥ 0` (`fq-2024-chu08302024rev-thm-1.2`). -/
public theorem weightedSchreierCount_add {k : ℕ} (hk : 2 ≤ k) (l : ℕ) :
    weightedSchreierCount k (k + l) =
      2 * ∑ i ∈ Finset.range (k - 1), l.choose i * Nat.fib (k - i) + 2 * l.choose (k - 1) +
        ∑ j ∈ Finset.Icc 1 l, j.choose (l - j + k) := by
  rw [weightedSchreierCount_eq_terms (by omega : 1 ≤ k), upperTerms_eq_Icc (by omega : 1 ≤ k)]
  have hs : diagonalTerms k l =
      (∑ i ∈ range (k - 1), l.choose i * Nat.fib (k - i)) + l.choose (k - 1) := by
    have hr : range k = range (k - 1 + 1) :=
      congrArg range (Nat.sub_add_cancel (show 1 ≤ k by omega)).symm
    rw [diagonalTerms, hr, sum_range_succ]
    simp [show k - (k - 1) = 1 by omega]
  rw [hs, Nat.mul_add]

end MetaMathlibExt
