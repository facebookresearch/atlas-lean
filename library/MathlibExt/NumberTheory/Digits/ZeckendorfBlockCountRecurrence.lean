/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting sums of proper Zeckendorf blocks

A sum supported in the first `n` indices is determined by its first proper block and the
translated remainder. A gap at the start can be filled by the zero singleton block.

This proves the recurrence printed in Chang's Proposition 4 (arXiv:2308.12872v1,
Proposition 4.8) for the zero-inclusive count of bounded block sums. For `n > 0`, the
paper's prose restricts $S_n$ to the nonzero collection $E^*$. A bounded decomposition
that ends before the paper's one-based index `n` can be extended to that endpoint by
appending a zero singleton block at `n`, since $e_1 > 0$. Thus the bounded collection
counted here is exactly $S_n \cup \{0\}$ for `n > 0`.

## References

* Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
  pp. 1–45, Definition 17 and Propositions 4–5. The generating function in Proposition 5
  (pp. 31–32) holds on an open interval about zero for lists of length at least two with a
  nonzero head. https://math.colgate.edu/~integers/z25/z25.pdf
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The maximal $L^*$-block.** Let $L = (e_1, \dots, e_N)$ be a list of natural numbers and $s$
an index, with indices starting at $0$. The maximal $L^*$-block starting at $s$ is the
coefficient function whose entry at index $i$ is $0$ for $i < s$, and $e_j$ for $i \ge s$, where
$j - 1 = (i - s) \bmod N$ (every entry is $0$ when $L$ is empty). It is the paper's
$\bar\beta^{s+1}$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Section 2 (arXiv:2308.12872v1, Section 2.3). -/
public def maxLStarBlock (L : List ℕ) (s i : ℕ) : ℕ :=
  if i < s then 0 else L.getD ((i - s) % L.length) 0

/-- **Digits before the start of a maximal block.** A maximal $L^*$-block has digit zero at
any index strictly before its starting index. -/
public theorem maxLStarBlock_of_lt {L : List ℕ} {s i : ℕ} (h : i < s) :
    maxLStarBlock L s i = 0 := by
  simp [maxLStarBlock, h]

/-- **Digits at and after the start of a maximal block.** From its starting index onward, a
maximal $L^*$-block repeats the entries of `L`, taking the default digit zero if `L` is empty. -/
public theorem maxLStarBlock_of_le {L : List ℕ} {s i : ℕ} (h : s ≤ i) :
    maxLStarBlock L s i = L.getD ((i - s) % L.length) 0 := by
  simp [maxLStarBlock, not_lt.mpr h]

/-- **Sums of disjoint proper $L^\ast$-blocks.** Let $L$ be a list of natural numbers, and for
each $s$ let $\bar\beta^{s+1}$ be the maximal $L^*$-block starting at (zero-based) index $s$. Let
$I$ be a finite or infinite set of pairs $(s, k)$ of natural numbers. A coefficient function
$\varepsilon : \mathbb N \to \mathbb N$ is the sum of the disjoint proper $L^*$-blocks with
support intervals $[s, k]$, $(s, k) \in I$, if $s \le k$ for every $(s, k) \in I$, the intervals
$[s, k]$ of distinct pairs in $I$ are pairwise disjoint, for every $(s, k) \in I$ we have
$\varepsilon_i = \bar\beta^{s+1}_i$ whenever $s \le i < k$ and
$\varepsilon_k < \bar\beta^{s+1}_k$, and $\varepsilon_i = 0$ for every index $i$ that lies in
none of the intervals.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Section 2 (arXiv:2308.12872v1, Section 2.3). -/
public def IsLStarBlockSum (L : List ℕ) (I : Set (ℕ × ℕ)) (ε : ℕ → ℕ) : Prop :=
  (∀ p ∈ I, p.1 ≤ p.2) ∧ I.PairwiseDisjoint (fun p => Set.Icc p.1 p.2) ∧
    (∀ p ∈ I, (∀ i, p.1 ≤ i → i < p.2 → ε i = maxLStarBlock L p.1 i) ∧
      ε p.2 < maxLStarBlock L p.1 p.2) ∧
    ∀ i, (∀ p ∈ I, i ∉ Set.Icc p.1 p.2) → ε i = 0

/-- **Block sums by disjoint intervals and support.** A coefficient function is a sum of
proper $L^*$-blocks on `I` precisely when the intervals are disjoint, each interval has
ordered endpoints and the prescribed digits, and their union contains every nonzero digit. -/
public theorem isLStarBlockSum_iff {L : List ℕ} {I : Set (ℕ × ℕ)} {ε : ℕ → ℕ} :
    IsLStarBlockSum L I ε ↔
      I.PairwiseDisjoint (fun p => Set.Icc p.1 p.2) ∧
      (∀ p ∈ I, p.1 ≤ p.2 ∧ Set.EqOn ε (maxLStarBlock L p.1) (Set.Ico p.1 p.2) ∧
        ε p.2 < maxLStarBlock L p.1 p.2) ∧
      Function.support ε ⊆ ⋃ p ∈ I, Set.Icc p.1 p.2 := by
  classical
  constructor
  · rintro ⟨horder, hdisj, hdigit, hzero⟩
    refine ⟨hdisj, fun p hp => ⟨horder p hp, fun _ h => (hdigit p hp).1 _ h.1 h.2,
      (hdigit p hp).2⟩, fun i hi => ?_⟩
    simp only [Set.mem_iUnion, exists_prop]
    by_contra! h
    exact hi (hzero i h)
  · rintro ⟨hdisj, hdigit, hsupport⟩
    refine ⟨fun p hp => (hdigit p hp).1, hdisj,
      fun p hp => ⟨fun i hlo hhi => (hdigit p hp).2.1 ⟨hlo, hhi⟩, (hdigit p hp).2.2⟩,
      fun i hi => ?_⟩
    by_contra h
    have hmem := hsupport (show i ∈ Function.support ε from h)
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨p, hp, hpi⟩ := hmem
    exact hi p hp hpi

/-- **Number of $L^*$-block sums of length $n$.** For a list $L$ of natural numbers and $n \ge 0$,
with coefficient functions indexed from $1$, $C_n$ is the number of functions
$\varepsilon : \mathbb N \to \mathbb N$ that are sums of disjoint proper $L^*$-blocks with
support intervals inside $[1, n]$. The zero function (the empty sum) is counted, so $C_0 = 1$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Proposition 4 (arXiv:2308.12872v1, Section 4.1). -/
public noncomputable def lStarBlockSumCount (L : List ℕ) (n : ℕ) : ℕ :=
  {ε : ℕ → ℕ | ∃ I, IsLStarBlockSum L I ε ∧ ∀ p ∈ I, p.2 < n}.ncard

end

private abbrev blockWords (L : List ℕ) (n : ℕ) : Set (ℕ → ℕ) :=
  {ε | ∃ I, IsLStarBlockSum L I ε ∧ ∀ p ∈ I, p.2 < n}

private def shift (d : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + d, p.2 + d)

private lemma shift_injective (d : ℕ) : Function.Injective (shift d) := by
  intro p q h
  exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst h))
    (Nat.add_right_cancel (congrArg Prod.snd h))

private lemma mem_shift_Icc (d i : ℕ) (p : ℕ × ℕ) :
    i + d ∈ Set.Icc (shift d p).1 (shift d p).2 ↔ i ∈ Set.Icc p.1 p.2 := by
  simp [shift]

private lemma maxLStarBlock_shift (L : List ℕ) (d s i : ℕ) :
    maxLStarBlock L (s + d) (i + d) = maxLStarBlock L s i := by
  simp [maxLStarBlock, show i + d - (s + d) = i - s by omega]

-- An interval covering zero supplies the first block. Otherwise the zero digit supplies a
-- singleton block. In either case every interval other than this first block starts later.
private lemma exists_head (L : List ℕ) (he : L.getD 0 0 ≠ 0) {n : ℕ} (hn : 0 < n)
    {I : Set (ℕ × ℕ)} {ε : ℕ → ℕ} (h : IsLStarBlockSum L I ε)
    (hbound : ∀ p ∈ I, p.2 < n) :
    ∃ j < n, (∀ i < j, ε i = maxLStarBlock L 0 i) ∧ ε j < maxLStarBlock L 0 j ∧
      ∀ p ∈ I, p ≠ (0, j) → j < p.1 := by
  by_cases hzero : ∃ j, (0, j) ∈ I
  · obtain ⟨j, hj⟩ := hzero
    obtain ⟨hprefix, hdigit⟩ := h.2.2.1 (0, j) hj
    refine ⟨j, hbound (0, j) hj, fun i hi => hprefix i (Nat.zero_le _) hi, hdigit, ?_⟩
    intro p hp hne
    by_contra! hle
    exact Set.disjoint_left.mp (h.2.1 hp hj hne) ⟨le_rfl, h.1 _ hp⟩ ⟨Nat.zero_le _, hle⟩
  · have hpos : ∀ p ∈ I, 0 < p.1 := by
      rintro ⟨s, k⟩ hp
      by_contra! hs
      exact hzero ⟨k, by simpa [show s = 0 by omega] using hp⟩
    have hε : ε 0 = 0 := h.2.2.2 0 (fun p hp hi => (Nat.not_lt_of_ge hi.1) (hpos p hp))
    refine ⟨0, hn, by simp, ?_, fun p hp _ => hpos p hp⟩
    simpa [hε, maxLStarBlock] using Nat.pos_of_ne_zero he

/-- **Translating proper blocks.** Suppose `ε' (i + d) = ε i` for every `i`. Then the intervals
of `shift d '' I` (both endpoints increased by `d`) have ordered endpoints, are pairwise disjoint
and carry the digits of proper $L^*$-blocks in `ε'` if and only if the intervals of `I` do so
in `ε`. -/
private lemma shift_blocks_iff (L : List ℕ) (d : ℕ) (I : Set (ℕ × ℕ)) {ε ε' : ℕ → ℕ}
    (hε : ∀ i, ε' (i + d) = ε i) :
    ((∀ p ∈ shift d '' I, p.1 ≤ p.2) ∧
      (shift d '' I).PairwiseDisjoint (fun p => Set.Icc p.1 p.2) ∧
      ∀ p ∈ shift d '' I, (∀ i, p.1 ≤ i → i < p.2 → ε' i = maxLStarBlock L p.1 i) ∧
        ε' p.2 < maxLStarBlock L p.1 p.2) ↔
    ((∀ p ∈ I, p.1 ≤ p.2) ∧ I.PairwiseDisjoint (fun p => Set.Icc p.1 p.2) ∧
      ∀ p ∈ I, (∀ i, p.1 ≤ i → i < p.2 → ε i = maxLStarBlock L p.1 i) ∧
        ε p.2 < maxLStarBlock L p.1 p.2) := by
  have hdisj : (shift d '' I).PairwiseDisjoint (fun p => Set.Icc p.1 p.2) ↔
      I.PairwiseDisjoint (fun p => Set.Icc p.1 p.2) := by
    rw [(shift_injective d).injOn.pairwiseDisjoint_image]
    simp only [Set.PairwiseDisjoint, Set.Pairwise, Function.onFun, Function.comp_apply, shift,
      ← Set.image_add_const_Icc, Set.disjoint_image_iff (add_left_injective d)]
  have hprefix (s k : ℕ) : (∀ i, s + d ≤ i → i < k + d → ε' i = maxLStarBlock L (s + d) i) ↔
      ∀ i, s ≤ i → i < k → ε i = maxLStarBlock L s i := by
    simpa only [Set.mem_Ico, and_imp, hε, maxLStarBlock_shift] using
      (Set.Ico_add_bij s k d).forall (p := fun i => ε' i = maxLStarBlock L (s + d) i)
  simp only [Set.forall_mem_image, shift, hdisj, hprefix, hε, maxLStarBlock_shift,
    Nat.add_le_add_iff_right]

private lemma tail_mem (L : List ℕ) {n j : ℕ} {I : Set (ℕ × ℕ)} {ε : ℕ → ℕ}
    (h : IsLStarBlockSum L I ε) (hbound : ∀ p ∈ I, p.2 < n)
    (hrest : ∀ p ∈ I, p ≠ (0, j) → j < p.1) :
    (fun i => ε (i + (j + 1))) ∈ blockWords L (n - (j + 1)) := by
  let d := j + 1
  let J := shift d ⁻¹' I
  have hJ : shift d '' J ⊆ I := Set.image_preimage_subset _ _
  obtain ⟨horder, hdisj, hdigit⟩ :=
    (shift_blocks_iff L d J (ε := fun i => ε (i + d)) fun _ => rfl).mp
    ⟨fun p hp => h.1 p (hJ hp), h.2.1.subset hJ, fun p hp => h.2.2.1 p (hJ hp)⟩
  refine ⟨J, ⟨horder, hdisj, hdigit, ?_⟩, ?_⟩
  · intro i hi
    apply h.2.2.2
    intro p hp hpi
    have hj : j < p.1 := hrest p hp (by
      intro heq
      rw [heq] at hpi
      have hupper := hpi.2
      change i + d ≤ j at hupper
      dsimp [d] at hupper
      omega)
    have hs : shift d (p.1 - d, p.2 - d) = p := by
      have := h.1 p hp
      apply Prod.ext <;> dsimp [shift, d] <;> omega
    apply hi (p.1 - d, p.2 - d) (show shift d (p.1 - d, p.2 - d) ∈ I by rwa [hs])
    exact (mem_shift_Icc d i _).mp (by rwa [hs])
  · intro p hp
    have hb := hbound (shift d p) hp
    dsimp [shift, d] at hb
    omega

private def graft (L : List ℕ) (j a : ℕ) (ε : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < j then maxLStarBlock L 0 i else if i = j then a else ε (i - (j + 1))

private lemma graft_at_head (L : List ℕ) (j a : ℕ) (ε : ℕ → ℕ) : graft L j a ε j = a := by
  simp [graft]

private lemma graft_at_tail (L : List ℕ) (j a : ℕ) (ε : ℕ → ℕ) (i : ℕ) :
    graft L j a ε (i + (j + 1)) = ε i := by
  simp [graft, show ¬ i + (j + 1) < j by omega, show i + (j + 1) ≠ j by omega]

private lemma graft_mem (L : List ℕ) {n j a : ℕ} (hj : j < n)
    (ha : a < maxLStarBlock L 0 j) {ε : ℕ → ℕ} (hε : ε ∈ blockWords L (n - (j + 1))) :
    graft L j a ε ∈ blockWords L n := by
  obtain ⟨I, h, hbound⟩ := hε
  let d := j + 1
  let J := shift d '' I
  have later (p : ℕ × ℕ) (hp : p ∈ J) : j < p.1 := by
    obtain ⟨q, _, rfl⟩ := hp
    dsimp [shift, d]
    omega
  obtain ⟨horder, hdisj, hdigit⟩ :=
    (shift_blocks_iff L d I fun i => graft_at_tail L j a ε i).mpr ⟨h.1, h.2.1, h.2.2.1⟩
  refine ⟨insert (0, j) J, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Set.forall_mem_insert.mpr ⟨Nat.zero_le _, horder⟩
  · rw [Set.pairwiseDisjoint_insert]
    refine ⟨hdisj, fun p hp _ => ?_⟩
    exact Set.disjoint_left.mpr fun i hi hpi => (not_le_of_gt (later p hp)) (hpi.1.trans hi.2)
  · exact Set.forall_mem_insert.mpr
      ⟨⟨fun i _ hi => by simp [graft, hi], by rwa [graft_at_head]⟩, hdigit⟩
  · intro i hi
    have hji : j < i := by
      by_contra! hle
      exact hi (0, j) (Set.mem_insert _ _) ⟨Nat.zero_le _, hle⟩
    have hdi : d ≤ i := hji
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hdi
    rw [Nat.add_comm d t] at hi ⊢
    rw [graft_at_tail]
    apply h.2.2.2
    intro p hp hpi
    exact hi (shift d p) (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hp))
      ((mem_shift_Icc d t p).mpr hpi)
  · refine Set.forall_mem_insert.mpr ⟨hj, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have := hbound _ hq
    dsimp [shift, d]
    omega

private lemma maxLStarBlock_start (L : List ℕ) (j : ℕ) :
    maxLStarBlock L 0 j = L.getD (j % L.length) 0 := by
  simp [maxLStarBlock]

private abbrev headAndTail (L : List ℕ) (n : ℕ) :=
  Σ j : Fin n, Fin (L.getD (j.val % L.length) 0) × ↥(blockWords L (n - (j.val + 1)))

private def fromHeadAndTail (L : List ℕ) (n : ℕ) (x : headAndTail L n) : blockWords L n :=
  ⟨graft L x.1 x.2.1 x.2.2,
    graft_mem L x.1.isLt (by simpa [maxLStarBlock_start] using x.2.1.isLt) x.2.2.property⟩

private lemma head_le_of_graft_eq (L : List ℕ) {j k a b : ℕ} {ε δ : ℕ → ℕ}
    (ha : a < maxLStarBlock L 0 j) (h : graft L j a ε = graft L k b δ) : k ≤ j := by
  by_contra! hjk
  have hval := congrFun h j
  rw [graft_at_head] at hval
  exact (ne_of_lt ha) (hval.trans (by simp [graft, hjk]))

private lemma fromHeadAndTail_injective (L : List ℕ) (n : ℕ) :
    Function.Injective (fromHeadAndTail L n) := by
  rintro ⟨j, a, ε⟩ ⟨k, b, δ⟩ h
  have hh : graft L j a ε = graft L k b δ := congrArg Subtype.val h
  have ha : a.val < maxLStarBlock L 0 j := by simpa [maxLStarBlock_start] using a.isLt
  have hb : b.val < maxLStarBlock L 0 k := by simpa [maxLStarBlock_start] using b.isLt
  have hjk : j = k := Fin.ext (le_antisymm (head_le_of_graft_eq L hb hh.symm)
    (head_le_of_graft_eq L ha hh))
  subst k
  have hab : a = b := Fin.ext (by simpa only [graft_at_head] using congrFun hh j.val)
  have ht : ε = δ := Subtype.ext (funext fun i => by
    simpa only [graft_at_tail] using congrFun hh (i + (j.val + 1)))
  subst b
  subst δ
  rfl

private lemma fromHeadAndTail_surjective (L : List ℕ) (he : L.getD 0 0 ≠ 0) {n : ℕ}
    (hn : 0 < n) : Function.Surjective (fromHeadAndTail L n) := by
  rintro ⟨ε, I, h, hbound⟩
  obtain ⟨j, hj, hprefix, hdigit, hrest⟩ := exists_head L he hn h hbound
  refine ⟨⟨⟨j, hj⟩, ⟨ε j, by simpa [maxLStarBlock_start] using hdigit⟩,
    ⟨_, tail_mem L h hbound hrest⟩⟩, Subtype.ext (funext fun i => ?_)⟩
  change graft L j (ε j) (fun t => ε (t + (j + 1))) i = ε i
  by_cases hi : i < j
  · simp [graft, hi, hprefix i hi]
  by_cases heq : i = j
  · subst i
    exact graft_at_head _ _ _ _
  simp [graft, hi, heq, Nat.sub_add_cancel (show j + 1 ≤ i by omega)]

private noncomputable def wordEquiv (L : List ℕ) (he : L.getD 0 0 ≠ 0) {n : ℕ} (hn : 0 < n) :
    headAndTail L n ≃ blockWords L n :=
  Equiv.ofBijective _ ⟨fromHeadAndTail_injective L n, fromHeadAndTail_surjective L he hn⟩

private theorem blockWords_zero (L : List ℕ) : blockWords L 0 = {0} := by
  ext ε
  simp only [blockWords, Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.not_lt_zero]
  constructor
  · rintro ⟨I, h, hI⟩
    funext i
    exact h.2.2.2 i (fun p hp _ => hI p hp)
  · rintro rfl
    exact ⟨∅, ⟨by simp, by simp, by simp, fun _ _ => rfl⟩, by simp⟩

private lemma finite_blockWords (L : List ℕ) (he : L.getD 0 0 ≠ 0) (n : ℕ) :
    Finite ↥(blockWords L n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rw [blockWords_zero]
      infer_instance
    · have (j : Fin n) : Finite ↥(blockWords L (n - (j.val + 1))) :=
        ih _ (by have := j.isLt; omega)
      exact Finite.of_equiv _ (wordEquiv L he (Nat.pos_of_ne_zero hn))

-- First-block lengths are indexed by their zero-based endpoints. The digit at that endpoint
-- ranges over `Fin (L.getD (j % L.length) 0)` independently of the remaining word.
private lemma count_eq_sum_range (L : List ℕ) (he : L.getD 0 0 ≠ 0) {n : ℕ} (hn : 0 < n) :
    lStarBlockSumCount L n = ∑ j ∈ Finset.range n,
      L.getD (j % L.length) 0 * lStarBlockSumCount L (n - (j + 1)) := by
  have (j : Fin n) : Finite ↥(blockWords L (n - (j.val + 1))) := finite_blockWords L he _
  rw [← Fin.sum_univ_eq_sum_range]
  change (blockWords L n).ncard = _
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (wordEquiv L he hn), Nat.card_sigma]
  simp only [Nat.card_prod, Nat.card_fin, Nat.card_coe_set_eq, lStarBlockSumCount]

/-- **Recurrence for the number of $L^*$-block sums.** Let $L = (e_1, \dots, e_N)$ be a list of
natural numbers with $N \ge 2$ and $e_1 \ne 0$, index coefficient functions from $1$, and let
$C_n$ be the number of functions $\mathbb N \to \mathbb N$ that are sums of disjoint proper
$L^*$-blocks with support intervals inside $[1, n]$. Then $C_k = \sum_{j=1}^{k} e_j C_{k-j}$ for
$1 \le k \le N$, and $C_n = \sum_{k=1}^{N-1} e_k C_{n-k} + (1 + e_N) C_{n-N}$ for $n \ge N + 1$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Proposition 4 (`integers-2025-A25-prop-4`; arXiv:2308.12872v1, Section 4.1). -/
public theorem lStarBlockSumCount_recurrence (L : List ℕ) (hL : 2 ≤ L.length)
    (he : L.getD 0 0 ≠ 0) :
    (∀ k, 1 ≤ k → k ≤ L.length → lStarBlockSumCount L k =
      ∑ j ∈ Finset.Icc 1 k, L.getD (j - 1) 0 * lStarBlockSumCount L (k - j)) ∧
    ∀ n, L.length + 1 ≤ n → lStarBlockSumCount L n =
      ∑ k ∈ Finset.Ico 1 L.length, L.getD (k - 1) 0 * lStarBlockSumCount L (n - k) +
        (1 + L.getD (L.length - 1) 0) * lStarBlockSumCount L (n - L.length) := by
  constructor
  · intro k hk hkle
    rw [count_eq_sum_range L he (by omega : 0 < k), ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    rw [show k + 1 - 1 = k by omega]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk := Finset.mem_range.mp hj
    rw [Nat.mod_eq_of_lt (show j < L.length by omega), Nat.add_comm 1 j]
    simp
  · intro n hn
    have hlen : 0 < L.length := by omega
    have htail : 0 < n - L.length := by omega
    have hsplit : n = L.length + (n - L.length) := by omega
    calc
      lStarBlockSumCount L n =
          (∑ i ∈ Finset.range L.length,
            L.getD i 0 * lStarBlockSumCount L (n - (i + 1))) +
          lStarBlockSumCount L (n - L.length) := by
        rw [count_eq_sum_range L he (by omega : 0 < n)]
        nth_rw 1 [hsplit]
        rw [Finset.sum_range_add, count_eq_sum_range L he htail]
        congr 1
        · apply Finset.sum_congr rfl
          intro i hi
          rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
        · apply Finset.sum_congr rfl
          intro i _
          rw [Nat.add_mod_left, show n - (L.length + i + 1) = n - L.length - (i + 1) by omega]
      _ = _ := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hN : L.length - 1 + 1 = L.length := by omega
        nth_rw 1 [← hN]
        rw [Finset.sum_range_succ]
        simp only [Nat.add_comm 1, hN, add_mul, one_mul]
        ac_rfl

/-- **The empty block-sum count.** For every list $L$ of natural numbers, $C_0 = 1$, where $C_n$
is the number of sums of disjoint proper $L^*$-blocks with support intervals inside $[1, n]$:
for $n = 0$ the zero function is the only such sum.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Proposition 4 (arXiv:2308.12872v1, Section 4.1, `S_0 = {0}`). -/
public theorem lStarBlockSumCount_zero (L : List ℕ) : lStarBlockSumCount L 0 = 1 := by
  change (blockWords L 0).ncard = 1
  rw [blockWords_zero, Set.ncard_singleton]

private def blockCountWeight (L : List ℕ) (j : ℕ) : ℕ :=
  if j = L.length then 1 + L.getD (j - 1) 0 else L.getD (j - 1) 0

/-- **Splitting off the top weight.** Let $L = (e_1, \dots, e_N)$ with $N \ge 1$, let $w_j$ be
`blockCountWeight L j`, and let $f : \mathbb N \to R$ take values in a semiring. Then
$\sum_{j=1}^{N} w_j f(j) = \sum_{j=1}^{N-1} e_j f(j) + (1 + e_N) f(N)$. -/
private lemma sum_blockCountWeight_mul {R : Type*} [Semiring R] (L : List ℕ) (hN : 1 ≤ L.length)
    (f : ℕ → R) :
    ∑ j ∈ Finset.Icc 1 L.length, (blockCountWeight L j : R) * f j =
      ∑ j ∈ Finset.Ico 1 L.length, (L.getD (j - 1) 0 : R) * f j +
        (1 + (L.getD (L.length - 1) 0 : R)) * f L.length := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hN]
  simp only [blockCountWeight, ite_true, Nat.cast_add, Nat.cast_one]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_Ico.mp hj).2.ne]

-- One recurrence for all degrees, with the two exceptional coefficients made explicit.
private theorem blockCount_weighted_recurrence (L : List ℕ) (hL : 2 ≤ L.length)
    (he : L.getD 0 0 ≠ 0) (n : ℕ) :
    lStarBlockSumCount L n + (if n = L.length then 1 else 0) =
      (if n = 0 then 1 else 0) + ∑ j ∈ Finset.Icc 1 L.length,
        if j ≤ n then blockCountWeight L j * lStarBlockSumCount L (n - j) else 0 := by
  have hN : 1 ≤ L.length := by omega
  have hshort (hn : n < L.length) :
      (∑ j ∈ Finset.Icc 1 L.length,
        if j ≤ n then blockCountWeight L j * lStarBlockSumCount L (n - j) else 0) =
      ∑ j ∈ Finset.Icc 1 n, L.getD (j - 1) 0 * lStarBlockSumCount L (n - j) := by
    calc
      _ = ∑ j ∈ Finset.Icc 1 n,
          if j ≤ n then blockCountWeight L j * lStarBlockSumCount L (n - j) else 0 := by
        symm
        apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hn.le)
        intro j hj hnot
        have hj' := Finset.mem_Icc.mp hj
        exact ite_eq_right (fun hjn => hnot (Finset.mem_Icc.mpr ⟨hj'.1, hjn⟩))
      _ = _ := Finset.sum_congr rfl fun j hj => by
        have hjn := (Finset.mem_Icc.mp hj).2
        rw [ite_eq_left hjn, blockCountWeight, ite_eq_right (hjn.trans_lt hn).ne]
  have hlong (hn : L.length ≤ n) :
      (∑ j ∈ Finset.Icc 1 L.length,
        if j ≤ n then blockCountWeight L j * lStarBlockSumCount L (n - j) else 0) =
      (∑ j ∈ Finset.Ico 1 L.length, L.getD (j - 1) 0 * lStarBlockSumCount L (n - j)) +
        (1 + L.getD (L.length - 1) 0) * lStarBlockSumCount L (n - L.length) := by
    refine (Finset.sum_congr rfl fun j hj => ite_eq_left ((Finset.mem_Icc.mp hj).2.trans hn)).trans
      (sum_blockCountWeight_mul L hN fun j => lStarBlockSumCount L (n - j))
  by_cases h0 : n = 0
  · subst n
    rw [hshort (by omega), Finset.Icc_eq_empty_of_lt (by decide : 0 < 1)]
    simp [lStarBlockSumCount_zero, show (0 : ℕ) ≠ L.length by omega]
  have hn : 1 ≤ n := by omega
  have hrec := lStarBlockSumCount_recurrence L hL he
  rcases lt_trichotomy n L.length with hlt | rfl | hgt
  · simpa only [hlt.ne, h0, ite_false, add_zero, zero_add, hshort hlt] using hrec.1 n hn hlt.le
  · have h := hrec.1 L.length hN le_rfl
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hN] at h
    rw [hlong le_rfl, ite_eq_left rfl, ite_eq_right h0, zero_add]
    simp only [Nat.sub_self, lStarBlockSumCount_zero, mul_one] at h ⊢
    omega
  · simpa only [hgt.ne', h0, ite_false, add_zero, zero_add, hlong hgt.le] using hrec.2 n hgt

private theorem blockCount_le_pow (L : List ℕ) (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (B : ℕ) (hB : 1 ≤ B) (hw : ∑ j ∈ Finset.Icc 1 L.length, blockCountWeight L j ≤ B)
    (n : ℕ) : lStarBlockSumCount L n ≤ B ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [lStarBlockSumCount_zero]
    | succ n =>
      have hr := blockCount_weighted_recurrence L hL he (n + 1)
      rw [ite_eq_right (Nat.succ_ne_zero n), zero_add] at hr
      calc
        lStarBlockSumCount L (n + 1) ≤ _ := Nat.le_add_right _ _
        _ = ∑ j ∈ Finset.Icc 1 L.length,
            if j ≤ n + 1 then blockCountWeight L j * lStarBlockSumCount L (n + 1 - j) else 0 := hr
        _ ≤ ∑ j ∈ Finset.Icc 1 L.length, blockCountWeight L j * B ^ n := by
          apply Finset.sum_le_sum
          intro j hj
          split
          · have hj1 := (Finset.mem_Icc.mp hj).1
            apply Nat.mul_le_mul_left
            exact (ih _ (by omega)).trans (pow_le_pow_right₀ hB (by omega))
          · exact Nat.zero_le _
        _ ≤ B ^ (n + 1) := by
          rw [← Finset.sum_mul, pow_succ']
          exact Nat.mul_le_mul_right _ hw

/-- **Generating function of the $L^\ast$-block-sum counts.** Let $L = (e_1, \dots, e_N)$ be a
list of natural numbers with $N \ge 2$ and $e_1 \ne 0$. For each $k$ let $C_k$ be the number of
coefficient functions that are sums of disjoint proper $L^*$-blocks with support intervals inside
$[1, k]$ (the zero function included), and put
$f(x) = 1 - \sum_{k=1}^{N-1} e_k x^k - (1 + e_N) x^N$. Then there is a real $r > 0$ such that for
every real $x$ with $-r < x < r$ the series $\sum_{k \ge 0} C_k x^k$ converges absolutely, with
sum $(1 - x^N) / f(x)$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Proposition 5 (`integers-2025-A25-prop-5`; arXiv:2308.12872v1, Section 4.1). -/
public theorem hasSum_lStarBlockSumCount (L : List ℕ) (hL : 2 ≤ L.length)
    (he : L.getD 0 0 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Set.Ioo (-r) r,
      HasSum (fun k => (lStarBlockSumCount L k : ℝ) * x ^ k)
        ((1 - x ^ L.length) / (1 - ∑ k ∈ Finset.Ico 1 L.length, (L.getD (k - 1) 0 : ℝ) * x ^ k -
          (1 + (L.getD (L.length - 1) 0 : ℝ)) * x ^ L.length)) := by
  let s := Finset.Icc 1 L.length
  let w := blockCountWeight L
  let B := 1 + ∑ j ∈ s, w j
  have hB : 1 ≤ B := Nat.le_add_right _ _
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpos : 0 < (B : ℝ) := zero_lt_one.trans_le hBR
  have hN : 0 < L.length := by omega
  refine ⟨1 / (2 * (B : ℝ)), by positivity, fun x hx => ?_⟩
  have hxabs : |x| < 1 / (2 * (B : ℝ)) := abs_lt.mpr hx
  have hsmall : (B : ℝ) * |x| < 1 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * (B : ℝ))).mp hxabs
    linarith
  let a : ℕ → ℝ := fun n => (lStarBlockSumCount L n : ℝ) * x ^ n
  have ha : Summable a := by
    apply (summable_geometric_of_lt_one (mul_nonneg hpos.le (abs_nonneg x)) hsmall).of_norm_bounded
    intro n
    have hb := blockCount_le_pow L hL he B hB (Nat.le_add_left _ _) n
    have hb' : (lStarBlockSumCount L n : ℝ) ≤ (B : ℝ) ^ n := by exact_mod_cast hb
    rw [show ‖a n‖ = (lStarBlockSumCount L n : ℝ) * |x| ^ n by simp [a, Real.norm_eq_abs,
      abs_mul, abs_pow], mul_pow]
    exact mul_le_mul_of_nonneg_right hb' (pow_nonneg (abs_nonneg x) _)
  let p := ∑' n, a n
  let shift : ℕ → ℕ → ℝ := fun j n =>
    if j ≤ n then (w j : ℝ) * (lStarBlockSumCount L (n - j) : ℝ) * x ^ n else 0
  -- Multiplication by a monomial translates the sequence, filling the initial gap with zeros.
  have hshift (j : ℕ) : HasSum (shift j) (((w j : ℝ) * x ^ j) * p) := by
    have hinj : Function.Injective (fun k : ℕ => k + j) := fun _ _ => Nat.add_right_cancel
    have hz (n : ℕ) (hn : n ∉ Set.range (fun k : ℕ => k + j)) : shift j n = 0 := by
      apply ite_eq_right
      intro hj
      exact hn ⟨n - j, Nat.sub_add_cancel hj⟩
    apply (hinj.hasSum_iff hz).mp
    convert ha.hasSum.mul_left ((w j : ℝ) * x ^ j) using 1
    funext k
    simp only [Function.comp_apply, shift, a, Nat.le_add_left, ite_true, Nat.add_sub_cancel,
      pow_add]
    ring
  have hweighted : HasSum (fun n => ∑ j ∈ s, shift j n)
      (∑ j ∈ s, ((w j : ℝ) * x ^ j) * p) :=
    hasSum_sum (fun j _ => hshift j)
  have hcoeff (n : ℕ) :
      a n - (∑ j ∈ s, shift j n) =
        (if n = 0 then 1 else 0) - (if n = L.length then x ^ L.length else 0) := by
    have hr := congrArg (fun k : ℕ => (k : ℝ) * x ^ n) (blockCount_weighted_recurrence L hL he n)
    push_cast at hr
    simp only [add_mul, Finset.sum_mul, ite_mul, zero_mul, one_mul] at hr
    change a n + (if n = L.length then x ^ n else 0) = (if n = 0 then x ^ n else 0) +
      ∑ j ∈ s, shift j n at hr
    rcases eq_or_ne n 0 with rfl | h0
    · simp only [hN.ne, ite_false, pow_zero] at hr ⊢
      linarith only [hr]
    · rcases eq_or_ne n L.length with rfl | hn
      · simp only [h0, ite_false] at hr ⊢
        linarith only [hr]
      · simp only [h0, hn, ite_false] at hr ⊢
        linarith only [hr]
  have hprod : p - (∑ j ∈ s, ((w j : ℝ) * x ^ j) * p) = 1 - x ^ L.length :=
    (ha.hasSum.sub hweighted).unique
      (((hasSum_ite_eq 0 (1 : ℝ)).sub (hasSum_ite_eq L.length (x ^ L.length))).congr_fun hcoeff)
  have hw : ∑ j ∈ s, (w j : ℝ) * x ^ j =
      (∑ j ∈ Finset.Ico 1 L.length, (L.getD (j - 1) 0 : ℝ) * x ^ j) +
        (1 + (L.getD (L.length - 1) 0 : ℝ)) * x ^ L.length :=
    sum_blockCountWeight_mul L hN fun j => x ^ j
  rw [← Finset.sum_mul, hw] at hprod
  let d := 1 - (∑ j ∈ Finset.Ico 1 L.length, (L.getD (j - 1) 0 : ℝ) * x ^ j) -
    (1 + (L.getD (L.length - 1) 0 : ℝ)) * x ^ L.length
  have hp : p * d = 1 - x ^ L.length := by
    calc
      p * d = p - ((∑ j ∈ Finset.Ico 1 L.length, (L.getD (j - 1) 0 : ℝ) * x ^ j) +
          (1 + (L.getD (L.length - 1) 0 : ℝ)) * x ^ L.length) * p := by
        dsimp only [d]
        ring
      _ = _ := hprod
  -- The numerator is nonzero on this interval, so the product identity also rules out a pole.
  have hx1 : |x| < 1 := (le_mul_of_one_le_left (abs_nonneg x) hBR).trans_lt hsmall
  have hpow : |x ^ L.length| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) hx1 hN.ne'
  have hd : d ≠ 0 := by
    intro hz
    have hzero : 1 - x ^ L.length = 0 := by simpa only [hz, mul_zero] using hp.symm
    rw [(sub_eq_zero.mp hzero).symm, abs_one] at hpow
    exact lt_irrefl _ hpow
  exact (show p = (1 - x ^ L.length) / d from (eq_div_iff hd).mpr hp) ▸ ha.hasSum

end MetaMathlibExt
