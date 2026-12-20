/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Basic
public import MathlibExt.NumberTheory.Digits.ZeckendorfProperBlockCount
public import MathlibExt.NumberTheory.Digits.ZeckendorfMaxBlockScaling
public import MathlibExt.NumberTheory.Digits.ZeckendorfProperBlockLex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Pairwise

/-!
# Decomposing proper blocks of nested periodic Zeckendorf collections

Let `L` and `L'` be digit lists of length at least two, each with nonzero first digit, such
that the periodic Zeckendorf collection for integers of `L` is a proper subset of that of `L'`.
A nonzero proper `L*`-block on `[i, b]` is a sum of disjoint proper `L'*`-blocks ending at or before
`b`, including an interval ending at `b`. The proof reflects a finite maximal `L`-block, rather
than decomposing the infinite maximal `L*`-block: the strict decrease at `b` becomes a strict
decrease at the reflected index `0`.

## References

* Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
  pp. 1–45, Definitions 10, 11, and 17 and Lemma 9, §3.3.1.
  <https://math.colgate.edu/~integers/z25/z25.pdf>
* S. Chang, *The weak converse of Zeckendorf’s theorem*, Research in Number Theory 7 (2021),
  Article 48, Theorem 7 (the integer collection construction cited in Chang's Theorem 4).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The maximal $L$-block $\theta^{m+1}$.** Let $L = (e_1, \dots, e_N)$ be a list of natural
numbers and $m \in \mathbb N$, with indices of coefficient functions starting at $0$. The maximal
$L$-block $\theta^{m+1}$ is the finitely supported coefficient function whose entry at each index
$i < m$ is $e_j$, where $j - 1 = (m - 1 - i) \bmod N$, and whose entries at the indices $i \ge m$
are $0$ (every entry is $0$ when $L$ is empty).

In the paper's one-based indexing, $\theta^n = \mathrm{rev}_{n-1}(\beta^*)$, where $\beta^*$ is
the coefficient function with $\beta^*_k = e_j$ for $k \equiv j \pmod N$ and
$\mathrm{rev}_{n-1}(\beta^*)$ lists the first $n - 1$ entries of $\beta^*$ in reverse order,
followed by zeros.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Definition 10 (arXiv:2308.12872v1, Section 2.2). -/
public noncomputable def periodicTheta (L : List ℕ) (m : ℕ) : ℕ →₀ ℕ :=
  ∑ i ∈ Finset.range m, Finsupp.single i (L.getD ((m - 1 - i) % L.length) 0)

/-- **The maximal block $\theta^4$ in the Fibonacci case.** For $L = (1, 0)$, the maximal $L$-block
$\theta^4$ is $(1, 0, 1)$: its entries at indices $0$, $1$, $2$ are $1$, $0$, $1$, and all its
entries from index $3$ on are $0$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Definition 10 (arXiv:2308.12872v1, Section 2.2). -/
public theorem periodicTheta_one_zero_three :
    periodicTheta [1, 0] 3 = Finsupp.single 0 1 + Finsupp.single 2 1 := by
  simp [periodicTheta, Finset.sum_range_succ]

/-- **L-blocks.** Let $L$ be a list of natural numbers, and for each $m$ let $\theta^{m+1}$ be the
maximal $L$-block, which vanishes from index $m$ on (indices are zero-based). A finitely supported
coefficient function $\zeta$ is an $L$-block with support interval $[s, m - 1]$ if $1 \le m$,
$s < m$, and either $s = 0$ and $\zeta = \theta^{m+1}$, or $\zeta_i = \theta^{m+1}_i$ for every
$i > s$, $\zeta_s < \theta^{m+1}_s$ and $\zeta_i = 0$ for every $i < s$.

In the paper's indexing this is a block at index $n - 1$ with $n = m + 1 \ge 2$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Definition 10 (arXiv:2308.12872v1, Section 2.2). -/
public def IsLBlock (L : List ℕ) (ζ : ℕ →₀ ℕ) (lo m : ℕ) : Prop :=
  1 ≤ m ∧ lo < m ∧
    ((lo = 0 ∧ ζ = periodicTheta L m) ∨
      (ζ.filter (lo < ·) = (periodicTheta L m).filter (lo < ·) ∧ ζ lo < periodicTheta L m lo ∧
        ζ.filter (· < lo) = 0))

/-- **Periodic Zeckendorf collection.** For a list $L$ of natural numbers, the periodic Zeckendorf
collection determined by $L$ is the set of finitely supported coefficient functions $\mu$ that
can be written as a sum $\mu = \zeta_1 + \dots + \zeta_r$ of finitely many $L$-blocks
$\zeta_1, \dots, \zeta_r$ (possibly none, which gives $\mu = 0$) whose support intervals are
pairwise disjoint.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Theorem 4 and the definition following it (arXiv:2308.12872v1, Section 2.2). -/
public def periodicZeckendorfCollection (L : List ℕ) : Set (ℕ →₀ ℕ) :=
  {μ | ∃ blocks : List ((ℕ →₀ ℕ) × ℕ × ℕ), (∀ b ∈ blocks, IsLBlock L b.1 b.2.1 b.2.2) ∧
    blocks.Pairwise (fun a b => a.2.2 ≤ b.2.1 ∨ b.2.2 ≤ a.2.1) ∧ μ = (blocks.map Prod.fst).sum}

end

private abbrev IntegerBlock := (ℕ →₀ ℕ) × ℕ × ℕ

/-- The digit of the maximal block at `j` is the reflected periodic digit if `j < m`,
and zero otherwise. -/
public theorem periodicTheta_apply (L : List ℕ) (m j : ℕ) :
    periodicTheta L m j = if j < m then L.getD ((m - 1 - j) % L.length) 0 else 0 := by
  classical
  simp [periodicTheta, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range]

private theorem periodicTheta_reflect (L : List ℕ) {b u j : ℕ} (hu : u ≤ b + 1) (hj : j < u) :
    periodicTheta L u j = maxLStarBlock L (b + 1 - u) (b - j) := by
  rw [periodicTheta_apply, ite_eq_left hj, maxLStarBlock_of_le (by omega),
    show b - j - (b + 1 - u) = u - 1 - j by omega]

private theorem IsLBlock.digit_eq {L : List ℕ} {δ : ℕ →₀ ℕ} {lo u j : ℕ}
    (h : IsLBlock L δ lo u) (hj : lo < j) : δ j = periodicTheta L u j := by
  rcases h.2.2 with ⟨_, rfl⟩ | ⟨hfilter, _, _⟩
  · rfl
  · simpa only [Finsupp.filter_apply, ite_eq_left hj] using DFunLike.congr_fun hfilter j

/-- Outside its interval `[lo, u)` an integer block has zero digits. -/
public theorem IsLBlock.digit_zero {L : List ℕ} {δ : ℕ →₀ ℕ} {lo u j : ℕ}
    (h : IsLBlock L δ lo u) (hj : j ∉ Set.Ico lo u) : δ j = 0 := by
  by_cases hjlo : j < lo
  · rcases h.2.2 with ⟨rfl, _⟩ | ⟨_, _, hfilter⟩
    · omega
    · simpa only [Finsupp.filter_apply, ite_eq_left hjlo, Finsupp.zero_apply] using
        DFunLike.congr_fun hfilter j
  · have hju : u ≤ j := le_of_not_gt fun hlt => hj ⟨le_of_not_gt hjlo, hlt⟩
    rw [h.digit_eq (h.2.1.trans_le hju), periodicTheta_apply, ite_eq_right (not_lt.mpr hju)]

private theorem IsLBlock.first_digit_le {L : List ℕ} {δ : ℕ →₀ ℕ} {lo u : ℕ}
    (h : IsLBlock L δ lo u) : δ lo ≤ periodicTheta L u lo := by
  rcases h.2.2 with ⟨_, rfl⟩ | ⟨_, hlt, _⟩
  · exact le_rfl
  · exact hlt.le

private theorem IsLBlock.first_digit_lt {L : List ℕ} {δ : ℕ →₀ ℕ} {lo u : ℕ}
    (h : IsLBlock L δ lo u) (hlo : 0 < lo) : δ lo < periodicTheta L u lo := by
  rcases h.2.2 with ⟨rfl, _⟩ | ⟨_, hlt, _⟩
  · omega
  · exact hlt

private theorem exists_finset_integerBlocks {L : List ℕ} {μ : ℕ →₀ ℕ}
    (hμ : μ ∈ periodicZeckendorfCollection L) :
    ∃ S : Finset IntegerBlock,
      (∀ t ∈ S, IsLBlock L t.1 t.2.1 t.2.2) ∧
      (S : Set IntegerBlock).PairwiseDisjoint (fun t => Set.Ico t.2.1 t.2.2) ∧
      ∀ j, μ j = ∑ t ∈ S, t.1 j := by
  classical
  obtain ⟨blocks, hblock, hpair, hsum⟩ := hμ
  have hnodup : blocks.Nodup := hpair.imp_of_mem (fun {a b} ha _ hsep heq => by
    subst b
    exact (not_le_of_gt (hblock a ha).2.1) (hsep.elim id id))
  let : Std.Symm (fun a b : IntegerBlock => a.2.2 ≤ b.2.1 ∨ b.2.2 ≤ a.2.1) :=
    ⟨fun _ _ h => h.symm⟩
  refine ⟨blocks.toFinset, fun t ht => hblock t (List.mem_toFinset.mp ht), ?_, ?_⟩
  · intro a ha b hb hab
    have hs := hpair.forall (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    exact Set.disjoint_left.mpr fun j hj hj' => hs.elim
      (fun h => hj.2.not_ge (h.trans hj'.1)) (fun h => hj'.2.not_ge (h.trans hj.1))
  · intro j
    rw [hsum, ← List.sum_toFinset Prod.fst hnodup, Finsupp.finsetSum_apply]

/-- A positive-width maximal block belongs to the periodic collection as a single block. -/
public theorem periodicTheta_mem {L : List ℕ} {m : ℕ} (hm : 0 < m) :
    periodicTheta L m ∈ periodicZeckendorfCollection L := by
  refine ⟨[(periodicTheta L m, 0, m)], ?_, by simp, by simp⟩
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact ⟨hm, hm, Or.inl ⟨rfl, rfl⟩⟩

/-- Every digit in a periodic Zeckendorf collection is bounded by the sum of the entries
of its defining list. -/
public theorem periodicZeckendorfCollection_digit_le_sum {L : List ℕ} {μ : ℕ →₀ ℕ}
    (hμ : μ ∈ periodicZeckendorfCollection L) (i : ℕ) : μ i ≤ L.sum := by
  have hbound (k : ℕ) : L.getD k 0 ≤ L.sum := by
    rw [List.getD_eq_getElem?_getD]
    by_cases hk : k < L.length
    · rw [List.getElem?_eq_getElem hk, Option.getD_some]
      exact List.le_sum_of_mem (List.getElem_mem hk)
    · simp [List.getElem?_eq_none (not_lt.mp hk)]
  obtain ⟨S, hS, hd, hsum⟩ := exists_finset_integerBlocks hμ
  rw [hsum]
  by_cases h : ∃ b ∈ S, i ∈ Set.Ico b.2.1 b.2.2
  · obtain ⟨b, hb, hi⟩ := h
    rw [Finset.sum_eq_single_of_mem b hb fun c hc hcb =>
      (hS c hc).digit_zero fun hj => Set.disjoint_left.mp (hd hc hb hcb) hj hi]
    refine le_trans (b := periodicTheta L b.2.2 i) ?_ ?_
    · rcases hi.1.eq_or_lt with heq | hlt
      · rw [← heq]
        exact (hS b hb).first_digit_le
      · exact ((hS b hb).digit_eq hlt).le
    · rw [periodicTheta_apply, ite_eq_left hi.2]
      exact hbound _
  · push Not at h
    rw [Finset.sum_eq_zero fun b hb => (hS b hb).digit_zero (h b hb)]
    exact Nat.zero_le _

/-- Let $L$ have at least two entries and a nonzero first digit. If a member $\mu$ of its
periodic integer collection is zero above index $b \ge 0$, the sequence with entries
$\mu_{b-i}$ for $0 \le i < b$ and zero elsewhere is a sum of disjoint proper $L^*$-blocks,
possibly the zero function.

Source: derived here. -/
public theorem exists_lStarBlockSum_reverse_prefix {L : List ℕ} (hL : 2 ≤ L.length)
    (he : L.getD 0 0 ≠ 0) {μ : ℕ →₀ ℕ} (hμ : μ ∈ periodicZeckendorfCollection L)
    {b : ℕ} (hsupp : ∀ j, b < j → μ j = 0) :
    ∃ I, IsLStarBlockSum L I (fun i => if i < b then μ (b - i) else 0) := by
  classical
  obtain ⟨S, hS, hdisj, hsum⟩ := exists_finset_integerBlocks hμ
  have digit (t : IntegerBlock) (ht : t ∈ S) {j : ℕ} (hj : j ∈ Set.Ico t.2.1 t.2.2) :
      μ j = t.1 j := by
    rw [hsum]
    exact Finset.sum_eq_single_of_mem t ht fun u hu hut =>
      (hS u hu).digit_zero fun hju => Set.disjoint_left.mp (hdisj hu ht hut) hju hj
  have bound (t : IntegerBlock) (ht : t ∈ S) (hlo : t.2.1 ≤ b) : t.2.2 ≤ b + 1 := by
    by_contra! hu
    have hlt : t.2.1 < t.2.2 - 1 := by omega
    have hz := hsupp (t.2.2 - 1) (by omega)
    rw [digit t ht ⟨hlt.le, by omega⟩, (hS t ht).digit_eq hlt, periodicTheta_apply,
      ite_eq_left (by omega), Nat.sub_self, Nat.zero_mod] at hz
    exact he hz
  -- A block meeting integer index zero need not end in a strict drop. Extend the
  -- reflected interval through the zero padding to the next positive maximal digit.
  have later (s : ℕ) : ∃ k, b ≤ k ∧ maxLStarBlock L s k ≠ 0 := by
    refine ⟨s + L.length * b, (Nat.le_mul_of_pos_left b (by omega : 0 < L.length)).trans
      (Nat.le_add_left _ _), ?_⟩
    simpa [maxLStarBlock_of_le (Nat.le_add_right s (L.length * b)), Nat.mul_mod_right] using he
  let rev (t : IntegerBlock) : ℕ × ℕ :=
    (b + 1 - t.2.2, if t.2.1 = 0 then Nat.find (later (b + 1 - t.2.2)) else b - t.2.1)
  let I := rev '' {t ∈ (S : Set IntegerBlock) | t.2.1 ≤ b}
  have last (t : IntegerBlock) : b - t.2.1 ≤ (rev t).2 := by
    simp only [rev]; split_ifs with h
    · simpa [h] using (Nat.find_spec (later (b + 1 - t.2.2))).1
    · exact le_rfl
  have separate (t u : IntegerBlock) (htu : t.2.2 ≤ u.2.1) (ht : t ∈ S) (hu : u.2.1 ≤ b) :
      (rev u).2 < (rev t).1 := by
    have := (hS t ht).2.1
    simp only [rev, ite_eq_right (by omega : u.2.1 ≠ 0)]
    omega
  refine ⟨I, isLStarBlockSum_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rintro _ ⟨t, ⟨ht, htb⟩, rfl⟩ _ ⟨u, ⟨hu, hub⟩, rfl⟩ hne
    have hd := hdisj ht hu (ne_of_apply_ne rev hne)
    have hor : t.2.2 ≤ u.2.1 ∨ u.2.2 ≤ t.2.1 := by
      by_contra! h
      have := (hS t ht).2.1
      have := (hS u hu).2.1
      exact Set.disjoint_left.mp hd (show max t.2.1 u.2.1 ∈ Set.Ico t.2.1 t.2.2 from
        ⟨by omega, by omega⟩) ⟨by omega, by omega⟩
    exact Set.disjoint_left.mpr fun x hx hy => hor.elim
      (fun h => (separate t u h ht hub).not_ge (hx.1.trans hy.2))
      (fun h => (separate u t h hu htb).not_ge (hy.1.trans hx.2))
  · rintro _ ⟨t, ⟨ht, hlo⟩, rfl⟩
    have hu := bound t ht hlo
    have hlt := (hS t ht).2.1
    refine ⟨le_trans (by change b + 1 - t.2.2 ≤ b - t.2.1; omega) (last t), ?_, ?_⟩
    · intro i hi
      change (if i < b then μ (b - i) else 0) = maxLStarBlock L (b + 1 - t.2.2) i
      have hl : b + 1 - t.2.2 ≤ i := hi.1
      have hr := hi.2
      simp only [rev] at hr
      by_cases hib : i < b
      · have hj : t.2.1 < b - i := by split_ifs at hr <;> omega
        rw [ite_eq_left hib, digit t ht ⟨hj.le, by omega⟩, (hS t ht).digit_eq hj,
          periodicTheta_reflect L hu (by omega), Nat.sub_sub_self hib.le]
      · rw [ite_eq_right hib]
        split_ifs at hr
        · exact (not_not.mp fun h => Nat.find_min (later _) hr ⟨by omega, h⟩).symm
        · omega
    · by_cases hzero : t.2.1 = 0
      · have hs := Nat.find_spec (later (b + 1 - t.2.2))
        simp only [rev, ite_eq_left hzero, ite_eq_right (not_lt.mpr hs.1)]
        exact Nat.pos_of_ne_zero hs.2
      · simp only [rev, ite_eq_right hzero]
        rw [ite_eq_left (by omega : b - t.2.1 < b), Nat.sub_sub_self hlo,
          digit t ht ⟨le_rfl, hlt⟩, ← periodicTheta_reflect L hu hlt]
        exact (hS t ht).first_digit_lt (by omega)
  · intro i hi
    have hib : i < b := by by_contra hn; exact hi (ite_eq_right hn)
    have hne : μ (b - i) ≠ 0 := by simpa [Function.mem_support, hib] using hi
    obtain ⟨t, ht, hj⟩ : ∃ t ∈ S, b - i ∈ Set.Ico t.2.1 t.2.2 := by
      by_contra! h
      exact hne ((hsum _).trans (Finset.sum_eq_zero fun t ht => (hS t ht).digit_zero (h t ht)))
    have ⟨hl, hu⟩ := hj
    exact Set.mem_iUnion.mpr ⟨rev t, Set.mem_iUnion.mpr ⟨⟨t, ⟨ht, by omega⟩, rfl⟩,
      ⟨by change b + 1 - t.2.2 ≤ i; omega, le_trans (by omega) (last t)⟩⟩⟩

-- The list-length, leading digit of L, nonzero-block, and strictness conditions are kept
-- as in Lemma 9. The finite argument only needs inclusion and the nonzero leading digit of L'.
set_option linter.unusedVariables false in
/-- **Decomposing $L^*$-blocks into $\tilde L^*$-blocks.** Let $L$ and $\tilde L$ be lists of
natural numbers of length at least $2$ with nonzero first entries whose periodic Zeckendorf
collections satisfy $E \subsetneq \tilde E$. If $\zeta$ is a nonzero proper $L^*$-block with
support interval $[i, b]$, then $\zeta$ is a sum of disjoint proper $\tilde L^*$-blocks whose
support intervals all lie in $[0, b]$, one of which has support interval $[a, b]$ for some $a$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Lemma 9 (`integers-2025-A25-lem-9`; arXiv:2308.12872v1, Section 3.3). -/
public theorem exists_lStarBlockSum_of_properLStarBlock (L L' : List ℕ)
    (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) (hL' : 2 ≤ L'.length) (he' : L'.getD 0 0 ≠ 0)
    (hsub : periodicZeckendorfCollection L ⊂ periodicZeckendorfCollection L') {ζ : ℕ → ℕ}
    {i b : ℕ} (hζ : IsProperLStarBlock L ζ i b) (hζ0 : ζ ≠ 0) :
    ∃ I, IsLStarBlockSum L' I ζ ∧ (∀ p ∈ I, p.2 ≤ b) ∧ ∃ a, (a, b) ∈ I := by
  classical
  obtain ⟨hib, hprefix, hend, hsupport⟩ := isProperLStarBlock_iff.mp hζ
  let m := b - i + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hmb : m ≤ b + 1 := by dsimp [m]; omega
  have hstart : b + 1 - m = i := by dsimp [m]; omega
  have htheta (j : ℕ) (hj : j < m) : periodicTheta L m j = maxLStarBlock L i (b - j) := by
    simpa only [hstart] using periodicTheta_reflect L hmb hj
  have hlast : ζ b < periodicTheta L m 0 := by
    simpa only [htheta 0 hm, Nat.sub_zero] using hend
  have hmem : periodicTheta L m ∈ periodicZeckendorfCollection L := periodicTheta_mem hm
  obtain ⟨S, hS, hdisj, hsum⟩ := exists_finset_integerBlocks (hsub.subset hmem)
  have hdigit (t : IntegerBlock) (ht : t ∈ S) {j : ℕ} (hj : j ∈ Set.Ico t.2.1 t.2.2) :
      periodicTheta L m j = t.1 j := by
    rw [hsum]
    exact Finset.sum_eq_single_of_mem t ht fun u hu hut =>
      (hS u hu).digit_zero fun hju => Set.disjoint_left.mp (hdisj hu ht hut) hju hj
  have hcover {j : ℕ} (hj : 0 < periodicTheta L m j) :
      ∃ t ∈ S, j ∈ Set.Ico t.2.1 t.2.2 := by
    by_contra! h
    rw [hsum, Finset.sum_eq_zero fun t ht => (hS t ht).digit_zero (h t ht)] at hj
    exact (lt_irrefl 0) hj
  -- Blocks starting at or above m need not be retained (they can be zero singleton blocks).
  -- Any block starting below m also ends below m, since a longer block has a nonzero top digit.
  have hbound (t : IntegerBlock) (ht : t ∈ S) (hlo : t.2.1 < m) : t.2.2 ≤ m := by
    by_contra! hu
    have hlt : t.2.1 < t.2.2 - 1 := by omega
    have htop : periodicTheta L m (t.2.2 - 1) = L'.getD 0 0 := by
      rw [hdigit t ht ⟨hlt.le, by omega⟩, (hS t ht).digit_eq hlt, periodicTheta_apply,
        ite_eq_left (by omega), Nat.sub_self, Nat.zero_mod]
    rw [periodicTheta_apply, ite_eq_right (by omega)] at htop
    exact he' htop.symm
  let reflect (t : IntegerBlock) := (b + 1 - t.2.2, b - t.2.1)
  let I := reflect '' {t ∈ (S : Set IntegerBlock) | t.2.1 < m}
  have hreflect (t : IntegerBlock) (ht : t ∈ S) (hlo : t.2.1 < m) {x : ℕ} :
      x ∈ Set.Icc (reflect t).1 (reflect t).2 ↔ x ≤ b ∧ b - x ∈ Set.Ico t.2.1 t.2.2 := by
    have ht' := hbound t ht hlo
    simp only [reflect, Set.mem_Icc, Set.mem_Ico]
    omega
  obtain ⟨last, hlastS, hlastlo, hlastu⟩ := hcover ((Nat.zero_le (ζ b)).trans_lt hlast)
  have hlastlo' : last.2.1 = 0 := Nat.eq_zero_of_le_zero hlastlo
  have hlastI : reflect last ∈ I := ⟨last, ⟨hlastS, by omega⟩, rfl⟩
  refine ⟨I, isLStarBlockSum_iff.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨t, ⟨ht, hlo⟩, rfl⟩ _ ⟨u, ⟨hu, hu₀⟩, rfl⟩ hne
    exact Set.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp (hdisj ht hu (ne_of_apply_ne reflect hne))
        ((hreflect t ht hlo).mp hx).2 ((hreflect u hu hu₀).mp hy).2
  · rintro _ ⟨t, ⟨ht, hlo⟩, rfl⟩
    have htu := hbound t ht hlo
    have hlt := (hS t ht).2.1
    change b + 1 - t.2.2 ≤ b - t.2.1 ∧ _ ∧ _
    refine ⟨by omega, ?_, ?_⟩
    · intro x hx
      change b + 1 - t.2.2 ≤ x ∧ x < b - t.2.1 at hx
      have hj : b - x ∈ Set.Ico t.2.1 t.2.2 :=
        ((hreflect t ht hlo).mp ⟨hx.1, hx.2.le⟩).2
      have hxi : x ∈ Set.Ico i b := ⟨by omega, by omega⟩
      have heq : b - (b - x) = x := by omega
      have hθ := periodicTheta_reflect L' (b := b) (by omega) hj.2
      rw [heq] at hθ
      calc
        ζ x = maxLStarBlock L i x := hprefix hxi
        _ = periodicTheta L m (b - x) := by
          rw [htheta (b - x) (by omega), heq]
        _ = t.1 (b - x) := hdigit t ht hj
        _ = periodicTheta L' t.2.2 (b - x) := (hS t ht).digit_eq (by omega)
        _ = maxLStarBlock L' (reflect t).1 x := hθ
    · have hθ := periodicTheta_reflect L' (b := b) (by omega) hlt
      change ζ (b - t.2.1) < maxLStarBlock L' (b + 1 - t.2.2) (b - t.2.1)
      rw [← hθ]
      have hd := hdigit t ht (j := t.2.1) ⟨le_rfl, hlt⟩
      by_cases hzero : t.2.1 = 0
      · have hle := (hS t ht).first_digit_le
        rw [hzero] at hd hle
        simpa only [hzero, Nat.sub_zero] using (hlast.trans_eq hd).trans_le hle
      · have hpos : 0 < t.2.1 := Nat.pos_of_ne_zero hzero
        have hx : b - t.2.1 ∈ Set.Ico i b := ⟨by omega, by omega⟩
        rw [hprefix hx, ← htheta t.2.1 hlo, hd]
        exact (hS t ht).first_digit_lt hpos
  · intro x hx
    obtain ⟨hix, hxb⟩ := hsupport hx
    rcases eq_or_lt_of_le hxb with rfl | hxb
    · exact Set.mem_iUnion.mpr ⟨reflect last, Set.mem_iUnion.mpr ⟨hlastI,
        (hreflect last hlastS (by omega)).mpr ⟨le_rfl, by simpa using And.intro hlastlo hlastu⟩⟩⟩
    · have hj : 0 < periodicTheta L m (b - x) := by
        rw [htheta (b - x) (by omega), show b - (b - x) = x by omega, ← hprefix ⟨hix, hxb⟩]
        exact Nat.pos_of_ne_zero hx
      obtain ⟨t, ht, hj⟩ := hcover hj
      have hlo : t.2.1 < m := by have := hj.1; omega
      exact Set.mem_iUnion.mpr ⟨reflect t, Set.mem_iUnion.mpr ⟨⟨t, ⟨ht, hlo⟩, rfl⟩,
        (hreflect t ht hlo).mpr ⟨hxb.le, hj⟩⟩⟩
  · rintro _ ⟨t, _, rfl⟩
    exact Nat.sub_le ..
  · exact ⟨(reflect last).1, by simpa [reflect, hlastlo'] using hlastI⟩

/-- Starting index of the open block after reading the first `i` digits. Initially `0`,
the start resets to `j + 1` just when digit `j` differs from the open maximal block. -/
@[expose] public def blockStartAfter (L : List ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if x i = maxLStarBlock L (blockStartAfter L x i) i then blockStartAfter L x i
    else i + 1

/-- For a block sum with nonzero first list entry, the start computed from the first `i`
digits is the start of the block containing `i`, or `i` if there is no such block. -/
public theorem blockStartAfter_eq_of_isLStarBlockSum {L : List ℕ} (he : L.getD 0 0 ≠ 0)
    {I : Set (ℕ × ℕ)} {x : ℕ → ℕ} (h : IsLStarBlockSum L I x) (i : ℕ) :
    (∀ p ∈ I, i ∈ Set.Icc p.1 p.2 → blockStartAfter L x i = p.1) ∧
      ((∀ p ∈ I, i ∉ Set.Icc p.1 p.2) → blockStartAfter L x i = i) := by
  induction i with
  | zero => exact ⟨fun p _ hi => Nat.eq_zero_of_le_zero hi.1 |>.symm, fun _ => rfl⟩
  | succ i ih =>
    have reset (hstop : ∀ q ∈ I, i ∈ Set.Icc q.1 q.2 → q.2 = i) :
        blockStartAfter L x (i+1) = i+1 := by
      rw [blockStartAfter, ite_eq_right]
      by_cases occ : ∃ q ∈ I, i ∈ Set.Icc q.1 q.2
      · obtain ⟨q,hq,hi⟩ := occ
        have eq := hstop q hq hi
        rw [ih.1 q hq hi, ← eq]
        exact (h.2.2.1 q hq).2.ne
      · push Not at occ
        rw [ih.2 occ, h.2.2.2 i occ, maxLStarBlock_of_le le_rfl]
        simpa using he.symm
    constructor
    · intro p hp hi
      by_cases hs : p.1 ≤ i
      · have hi' : i ∈ Set.Icc p.1 p.2 := ⟨hs,by have := hi.2; omega⟩
        rw [blockStartAfter, ih.1 p hp hi', ite_eq_left ((h.2.2.1 p hp).1 i hs hi.2)]
      · have eq : p.1 = i+1 := by have := hi.1; omega
        rw [eq]
        apply reset
        intro q hq hqi
        by_contra! hn
        have hqp : q ≠ p := by rintro rfl; exact hs hqi.1
        have hnext : i+1 ∈ Set.Icc q.1 q.2 := ⟨hqi.1.trans (Nat.le_succ _), by
          have := hqi.2; omega⟩
        exact Set.disjoint_left.mp (h.2.1 hq hp hqp) hnext hi
    · intro hnone
      apply reset
      intro q hq hqi
      by_contra! hn
      exact hnone q hq ⟨hqi.1.trans (Nat.le_succ _), by have := hqi.2; omega⟩

/-- Equal prefixes give the same open block start. -/
public theorem blockStartAfter_congr {L : List ℕ} {x y : ℕ → ℕ} (b : ℕ)
    (h : ∀ i < b, x i = y i) : blockStartAfter L x b = blockStartAfter L y b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [blockStartAfter, h b (Nat.lt_succ_self _),
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

-- Refine one proper block and discard any auxiliary zero intervals outside its support.
private theorem refine_tail_block {L L' : List ℕ} (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hL' : 2 ≤ L'.length) (he' : L'.getD 0 0 ≠ 0)
    (hsub : periodicZeckendorfCollection L ⊂ periodicZeckendorfCollection L')
    {I : Set (ℕ × ℕ)} {x : ℕ → ℕ} (h : IsLStarBlockSum L I x) (p : ℕ × ℕ) (hp : p ∈ I) :
    ∃ J : Set (ℕ × ℕ), (∀ q ∈ J, Set.Icc q.1 q.2 ⊆ Set.Icc p.1 p.2) ∧
      IsLStarBlockSum L' J (fun i => if i ∈ Set.Icc p.1 p.2 then x i else 0) := by
  classical
  let z (i : ℕ) := if i ∈ Set.Icc p.1 p.2 then x i else 0
  have hh := h.2.2.1 p hp
  have hpord := h.1 p hp
  have proper : IsProperLStarBlock L z p.1 p.2 := by
    apply isProperLStarBlock_iff.mpr
    refine ⟨hpord, fun i hi => ?_, ?_, fun i hi => ?_⟩
    · exact (ite_eq_left (show i ∈ Set.Icc p.1 p.2 from ⟨hi.1,hi.2.le⟩)).trans (hh.1 i hi.1 hi.2)
    · simpa [z,hpord] using hh.2
    · by_contra hn
      exact hi (ite_eq_right hn)
  by_cases hzero : z = 0
  · refine ⟨∅, by simp, ?_⟩
    change IsLStarBlockSum L' ∅ z
    rw [hzero]
    simp [IsLStarBlockSum]
  obtain ⟨J,hJ,hbd,-⟩ :=
    exists_lStarBlockSum_of_properLStarBlock L L' hL he hL' he' hsub proper hzero
  let K := {q ∈ J | ∃ i ∈ Set.Icc q.1 q.2, z i ≠ 0}
  have subset (q) (hq : q ∈ K) : Set.Icc q.1 q.2 ⊆ Set.Icc p.1 p.2 := by
    obtain ⟨hqJ,i,hi,hzi⟩ := hq
    have hlo : p.1 ≤ q.1 := by
      have hne : z q.1 ≠ 0 := by
        by_cases eq : q.1 = q.2
        · have heq : i = q.1 := by have := hi.1; have := hi.2; omega
          simpa [heq] using hzi
        · have hlt : q.1 < q.2 := lt_of_le_of_ne (hJ.1 q hqJ) eq
          rw [(hJ.2.2.1 q hqJ).1 _ le_rfl hlt, maxLStarBlock_of_le le_rfl]
          simpa using he'
      by_contra! hn
      exact hne (by simp [z,Set.mem_Icc,hn.not_ge])
    exact fun v hv => ⟨hlo.trans hv.1,hv.2.trans (hbd q hqJ)⟩
  refine ⟨K,subset,?_,?_,?_,?_⟩
  · intro q hq; exact hJ.1 q hq.1
  · intro q hq r hr hqr; exact hJ.2.1 hq.1 hr.1 hqr
  · intro q hq; exact hJ.2.2.1 q hq.1
  · intro i hnone
    by_contra hn
    apply hn (hJ.2.2.2 i ?_)
    exact fun q hq hi => hnone q ⟨hq,i,hi,hn⟩ hi

-- Refine the disjoint intervals separately. The refinement never crosses an original endpoint.
private theorem refine_tail_prefix {L L' : List ℕ} (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hL' : 2 ≤ L'.length) (he' : L'.getD 0 0 ≠ 0)
    (hsub : periodicZeckendorfCollection L ⊂ periodicZeckendorfCollection L')
    {I : Set (ℕ × ℕ)} {x : ℕ → ℕ} (h : IsLStarBlockSum L I x) {b : ℕ}
    (hb : ∀ p ∈ I, p.2 < b) : ∃ K, IsLStarBlockSum L' K x ∧ ∀ q ∈ K, q.2 < b := by
  classical
  choose J hj using fun p : I => refine_tail_block hL he hL' he' hsub h p p.2
  let K := {q : ℕ × ℕ | ∃ p : I, q ∈ J p}
  have local_eq (p : I) {q} (hq : q ∈ J p) {i : ℕ} (hi : i ∈ Set.Icc q.1 q.2) :
      (if i ∈ Set.Icc p.1.1 p.1.2 then x i else 0) = x i := ite_eq_left ((hj p).1 q hq hi)
  have ord (q) (hq : q ∈ K) : q.1 ≤ q.2 := by
    obtain ⟨p,hp⟩ := hq; exact (hj p).2.1 _ hp
  refine ⟨K, ⟨ord, ?_, ?_, ?_⟩, ?_⟩
  · rintro q ⟨p,hq⟩ r ⟨p',hr⟩ hqr
    by_cases eq : p = p'
    · subst p'; exact (hj p).2.2.1 hq hr hqr
    · exact (h.2.1 p.2 p'.2 (fun hh => eq (Subtype.ext hh))).mono
        ((hj p).1 q hq) ((hj p').1 r hr)
  · rintro q ⟨p,hq⟩
    obtain ⟨before,last⟩ := (hj p).2.2.2.1 q hq
    constructor
    · intro i hi hi'
      exact (local_eq p hq ⟨hi,hi'.le⟩).symm.trans (before i hi hi')
    · simpa only [local_eq p hq (Set.mem_Icc.mpr ⟨ord q ⟨p,hq⟩,le_rfl⟩)] using last
  · intro i hn
    by_contra hnzero
    obtain ⟨p,hp,hi⟩ : ∃ p ∈ I, i ∈ Set.Icc p.1 p.2 := by
      by_contra! hncover
      exact hnzero (h.2.2.2 i hncover)
    have z := (hj (⟨p,hp⟩ : I)).2.2.2.2 i (fun q hq => hn q ⟨⟨p,hp⟩,hq⟩)
    exact hnzero (by simpa only [ite_eq_left hi] using z)
  · rintro q ⟨p,hq⟩
    exact (((hj p).1 q hq (Set.mem_Icc.mpr ⟨ord q ⟨p,hq⟩,le_rfl⟩)).2).trans_lt (hb p p.2)

/-- **The tail of an $L^\ast$-block decomposition lies in $\tilde E^\ast$.** Let $L$ and
$\tilde L$ be lists of natural numbers of length at least $2$ with nonzero first entries, such
that the periodic Zeckendorf collection $E$ of $L$ is a proper subset of the periodic Zeckendorf
collection $\tilde E$ of $\tilde L$, and let $\tilde E^*$ be the set of nonzero coefficient
functions $\mathbb N \to \mathbb N$ that are sums of finitely or infinitely many disjoint proper
$\tilde L^*$-blocks. Indices start at $0$. Let $\varepsilon \in \tilde E^*$ and $b \in \mathbb N$,
let $\eta$ agree with $\varepsilon$ at the indices $i < b$ and vanish at the indices $i \ge b$,
and let $\mu$ vanish at the indices $i < b$ and agree with $\varepsilon$ at the indices $i \ge b$.
Suppose that for some set $I$ of pairs $(s, k)$ with $k < b$, $\eta$ is the sum of the disjoint
proper $L^*$-blocks with support intervals $[s, k]$, $(s, k) \in I$, and that $\mu = \bar\beta$
or $\bar\beta <_d \mu$, where $\bar\beta$ is the maximal $L^*$-block starting at index $b$ (the
paper's $\bar\beta^{b+1}$) and $<_d$ is the descending lexicographic order. Then
$\mu \in \tilde E^*$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Corollary 2 (`integers-2025-A25-cor-2`; arXiv:2308.12872v1, Section 3.3). -/
public theorem mem_lStarCollection_of_lStarBar_decomposition (L L' : List ℕ)
    (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) (hL' : 2 ≤ L'.length) (he' : L'.getD 0 0 ≠ 0)
    (hsub : periodicZeckendorfCollection L ⊂ periodicZeckendorfCollection L') {ε : ℕ → ℕ}
    (hε : ε ∈ lStarCollection L') {b : ℕ} {I : Set (ℕ × ℕ)}
    (hI : IsLStarBlockSum L I (fun i => if i < b then ε i else 0)) (hIb : ∀ p ∈ I, p.2 < b)
    (hμ : maxLStarBlock L b = (fun i => if i < b then 0 else ε i) ∨
      DescLexLT (maxLStarBlock L b) (fun i => if i < b then 0 else ε i)) :
    (fun i => if i < b then 0 else ε i) ∈ lStarCollection L' := by
  classical
  let preDigits : ℕ → ℕ := fun i => if i < b then ε i else 0
  let tail := fun i => if i < b then 0 else ε i
  obtain ⟨J,hJ,hend⟩ := refine_tail_prefix hL he hL' he' hsub hI hIb
  obtain ⟨-,K,hK⟩ := hε
  have hbfree : ∀ p ∈ J, b ∉ Set.Icc p.1 p.2 := fun p hp hi => (hend p hp).not_ge hi.2
  have hbstart : blockStartAfter L' ε b = b :=
    (blockStartAfter_congr b (fun i hi => (ite_eq_left hi).symm : ∀ i < b, ε i = preDigits i)).trans
      ((blockStartAfter_eq_of_isLStarBlockSum he' hJ b).2 hbfree)
  have hcut (p : ℕ × ℕ) (hp : p ∈ K) (hi : b ∈ Set.Icc p.1 p.2) : p.1 = b :=
    ((blockStartAfter_eq_of_isLStarBlockSum he' hK b).1 p hp hi).symm.trans hbstart
  have hmax : maxLStarBlock L b b ≠ 0 := by
    rw [maxLStarBlock_of_le le_rfl]; simpa using he
  refine ⟨?_, {p ∈ K | b ≤ p.1}, ?_, ?_, ?_, ?_⟩
  · change tail ≠ 0
    intro hzero
    rcases hμ with heq | ⟨i,hi,_⟩
    · exact hmax (by simpa [tail] using congrFun (heq.trans hzero) b)
    · change maxLStarBlock L b i < tail i at hi
      rw [hzero] at hi
      exact (Nat.not_lt_zero _ hi)
  · intro p hp; exact hK.1 _ hp.1
  · intro p hp q hq hne; exact hK.2.1 hp.1 hq.1 hne
  · intro p hp
    obtain ⟨before,last⟩ := hK.2.2.1 p hp.1
    constructor
    · intro i hlo hhi
      simpa only [ite_eq_right (not_lt.mpr (hp.2.trans hlo))] using before i hlo hhi
    · simpa only [ite_eq_right (not_lt.mpr (hp.2.trans (hK.1 _ hp.1)))] using last
  · intro i hnone
    change (if i < b then 0 else ε i) = 0
    split_ifs with hi
    · rfl
    · apply hK.2.2.2 i
      intro p hp hmem
      have hge : b ≤ p.1 := by
        by_contra! hn
        have hbp : b ∈ Set.Icc p.1 p.2 := ⟨hn.le,(not_lt.mp hi).trans hmem.2⟩
        exact hn.ne (hcut p hp hbp)
      exact hnone p ⟨hp,hge⟩ hmem

end MetaMathlibExt
