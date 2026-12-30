/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.OnlineNormalizer
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Softmax attention computed block by block, merged in any order, is exact

The keys of a query form a nonempty finite set; they have scores $s_j$ and values $v_j$ in a real
vector space, and they are split into a nonempty finite family of pairwise disjoint nonempty blocks.
A nonempty block $A$ of keys is summarized by its largest score $m_A = \max_{j \in A} s_j$, its sum
of shifted exponentials $\ell_A = \sum_{j \in A} e^{s_j - m_A}$ and its shifted output
$u_A = \sum_{j \in A} e^{s_j - m_A} v_j$. Two summaries are merged by rescaling both to the larger
maximum $m$ and adding: $\ell = e^{m_A - m} \ell_A + e^{m_B - m} \ell_B$ and
$u = e^{m_A - m} u_A + e^{m_B - m} u_B$. The merge is commutative and associative, the merge of the
summaries of two disjoint nonempty blocks is the summary of their union, and so for every partition
of a nonempty finite set of keys into nonempty blocks and every order of the merges,
$m + \log \ell = \log \sum_j e^{s_j}$ and $\ell^{-1} u = \sum_j \mathrm{softmax}(s)_j v_j$, the
attention output. Every shifted exponential in a block and every rescaling factor in a merge lies in
$(0, 1]$.

* `mergeNorm`, `BlockSummary`, `merge`, `summary`: the merge of the two registers, the summaries
  with their outputs, their merge, and the summary of a block.
* `step_eq_mergeNorm`: one step of the online normalizer is the merge with a block of one key.
* `merge_comm_assoc`: the merge is commutative and associative.
* `summary_union`: the merge of the summaries of two disjoint nonempty blocks is the summary of
  their union.
* `fold_summary`: for a nonempty finite family of pairwise disjoint nonempty finite blocks, the
  merge of their summaries, in any order, is the summary of their union.
* `summary_univ`: the summary of all the keys of a nonempty finite set gives the log-normalizer and
  the attention output.
* `summary_range`: $1 \le \ell_A \le |A|$ for a nonempty block $A$, and every shifted exponential in
  a block and every rescaling factor in a merge lies in $(0, 1]$.

**Reading.** For the scores $(1, 2, 3, 4)$, the merge of the summaries of the blocks with scores
$(1, 2)$ and $(3, 4)$ has the largest score $4$ and the sum $e^{-3} + e^{-2} + e^{-1} + 1$ (test).

## References

* T. Dao, D. Y. Fu, S. Ermon, A. Rudra and C. Ré, *FlashAttention: Fast and memory-efficient exact
  attention with IO-awareness*, NeurIPS 2022.
* M. Milakov and N. Gimelshein, *Online normalizer calculation for softmax*, preprint, 2018.
-/

@[expose] public section

namespace Cslib.MachineLearning.BlockwiseAttention

open Real Finset

/-- **The merge of two pairs of a largest score and a sum of shifted exponentials.** For two pairs
$(m_A, \ell_A)$ and $(m_B, \ell_B)$, the pair $(m, e^{m_A - m} \ell_A + e^{m_B - m} \ell_B)$ with
$m = \max(m_A, m_B)$: both sums are rescaled to the larger maximum and added.

Source: in substance, the combination of two registers of M. Milakov and N. Gimelshein, *Online
normalizer calculation for softmax*, preprint, 2018; written here as notation, on the registers
of the online normalizer. -/
noncomputable def mergeNorm (a b : OnlineNormalizer) : OnlineNormalizer :=
  ⟨max a.maxScore b.maxScore,
    a.denom * exp (a.maxScore - max a.maxScore b.maxScore) +
      b.denom * exp (b.maxScore - max a.maxScore b.maxScore)⟩

/-- **Three registers intended to hold the largest score, the sum of shifted exponentials and the
shifted output of a block of keys; the structure imposes no condition on them.** For a real vector
space $V$ of values, a pair of a largest score and a sum, and an output in $V$.

Source: in substance, the statistics kept for each block by T. Dao, D. Y. Fu, S. Ermon, A. Rudra
and C. Ré, *FlashAttention: Fast and memory-efficient exact attention with IO-awareness*, NeurIPS
2022; written here as notation. -/
structure BlockSummary (V : Type*) where
  /-- The largest score and the sum of shifted exponentials. -/
  norm : OnlineNormalizer
  /-- The output, a sum of values weighted by shifted exponentials. -/
  out : V

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The merge of two summaries.** For summaries $(m_A, \ell_A, u_A)$ and $(m_B, \ell_B, u_B)$, the
summary $(m, e^{m_A - m} \ell_A + e^{m_B - m} \ell_B, e^{m_A - m} u_A + e^{m_B - m} u_B)$ with
$m = \max(m_A, m_B)$.

Source: in substance, the combination of two registers of M. Milakov and N. Gimelshein, *Online
normalizer calculation for softmax*, preprint, 2018, and the rescaling of partial outputs by
blocks of T. Dao, D. Y. Fu, S. Ermon, A. Rudra and C. Ré, *FlashAttention: Fast and
memory-efficient exact attention with IO-awareness*, NeurIPS 2022, with unnormalized outputs;
written here as notation. -/
noncomputable def merge (a b : BlockSummary V) : BlockSummary V :=
  ⟨mergeNorm a.norm b.norm,
    exp (a.norm.maxScore - max a.norm.maxScore b.norm.maxScore) • a.out +
      exp (b.norm.maxScore - max a.norm.maxScore b.norm.maxScore) • b.out⟩

/-- **The summary of a block of keys.** For scores $s_j$ and values $v_j$ of keys indexed by a set,
and a finite block $A$ of keys, the summary with the largest score $m_A = \max_{j \in A} s_j$, the
sum $\sum_{j \in A} e^{s_j - m_A}$ and the output $\sum_{j \in A} e^{s_j - m_A} v_j$; for the empty
block, $m_A$ is taken to be $0$, and the two sums are $0$.

Source: in substance, the statistics of a block of T. Dao, D. Y. Fu, S. Ermon, A. Rudra and C. Ré,
*FlashAttention: Fast and memory-efficient exact attention with IO-awareness*, NeurIPS 2022;
written here as notation. -/
noncomputable def summary {ι : Type*} (s : ι → ℝ) (v : ι → V) (A : Finset ι) : BlockSummary V :=
  ⟨⟨if h : A.Nonempty then A.sup' h s else 0,
      ∑ j ∈ A, exp (s j - if h : A.Nonempty then A.sup' h s else 0)⟩,
    ∑ j ∈ A, exp (s j - if h : A.Nonempty then A.sup' h s else 0) • v j⟩

-- two shifts in a row are one shift
private lemma exp_sub_mul (x y z : ℝ) : exp (x - y) * exp (y - z) = exp (x - z) := by
  rw [← exp_add]
  ring_nf

-- two shifts in a row are one shift, in the other order
private lemma exp_sub_mul' (x y z : ℝ) : exp (y - z) * exp (x - y) = exp (x - z) := by
  rw [mul_comm, exp_sub_mul]

/-- **One step of the online normalizer is the merge with a block of one key.** For a pair
$(m, \ell)$ of a largest score and a sum of shifted exponentials and a new score $t$, the step of
the online normalizer, $(\max(m, t), \ell e^{m - \max(m, t)} + e^{t - \max(m, t)})$, is the merge of
$(m, \ell)$ with the pair $(t, 1)$ of the block of the one key of score $t$.

Source: in substance, the online recurrence and its case of one key of M. Milakov and
N. Gimelshein, *Online normalizer calculation for softmax*, preprint, 2018. Derived here: this
statement. -/
theorem step_eq_mergeNorm (a : OnlineNormalizer) (t : ℝ) :
    a.step t = mergeNorm a ⟨t, 1⟩ := by
  simp only [OnlineNormalizer.step, mergeNorm, one_mul]

/-- **The merge of summaries is commutative and associative.** For summaries $a$, $b$ and $c$ with
values in a real vector space, whatever their register contents, $a \oplus b = b \oplus a$ and
$(a \oplus b) \oplus c = a \oplus (b \oplus c)$, where $\oplus$ rescales to the larger maximum and
adds.

Source: in substance, the combination of two registers of M. Milakov and N. Gimelshein, *Online
normalizer calculation for softmax*, preprint, 2018. Derived here: the laws for all register
contents, with outputs in any real vector space. -/
theorem merge_comm_assoc :
    (∀ a b : BlockSummary V, merge a b = merge b a) ∧
      ∀ a b c : BlockSummary V, merge (merge a b) c = merge a (merge b c) := by
  refine ⟨fun ⟨⟨ma, la⟩, ua⟩ ⟨⟨mb, lb⟩, ub⟩ => ?_, fun ⟨⟨ma, la⟩, ua⟩ ⟨⟨mb, lb⟩, ub⟩
    ⟨⟨mc, lc⟩, uc⟩ => ?_⟩
  · simp only [merge, mergeNorm, max_comm mb ma, add_comm]
  · simp only [merge, mergeNorm, max_assoc, BlockSummary.mk.injEq, OnlineNormalizer.mk.injEq,
      true_and]
    constructor
    · rw [add_mul, mul_assoc, mul_assoc, exp_sub_mul, exp_sub_mul, add_mul, mul_assoc, mul_assoc,
        exp_sub_mul, exp_sub_mul]
      ring
    · simp only [smul_add, smul_smul, exp_sub_mul']
      abel

/-- **The merge is commutative.** It does not depend on the order of the two summaries.

Source: introduced here, as notation, from the commutativity of the merge. -/
instance : Std.Commutative (merge (V := V)) := ⟨merge_comm_assoc.1⟩

/-- **The merge is associative.** It does not depend on the bracketing of three summaries.

Source: introduced here, as notation, from the associativity of the merge. -/
instance : Std.Associative (merge (V := V)) := ⟨merge_comm_assoc.2⟩

variable {ι : Type*} [DecidableEq ι]

/-- **The merge of the summaries of two disjoint nonempty blocks is the summary of their union.**
For scores $s_j$ and values $v_j$ of keys, and disjoint nonempty finite blocks $A$ and $B$, the
merge of the summaries of $A$ and $B$ is the summary of $A \cup B$.

Source: in substance, the rescaling by blocks of T. Dao, D. Y. Fu, S. Ermon, A. Rudra and C. Ré,
*FlashAttention: Fast and memory-efficient exact attention with IO-awareness*, NeurIPS 2022.
Derived here: this statement. -/
theorem summary_union (s : ι → ℝ) (v : ι → V) {A B : Finset ι} (hA : A.Nonempty)
    (hB : B.Nonempty) (hAB : Disjoint A B) :
    merge (summary s v A) (summary s v B) = summary s v (A ∪ B) := by
  have hAB' : (A ∪ B).Nonempty := hA.mono subset_union_left
  have hmax : (A ∪ B).sup' hAB' s = max (A.sup' hA s) (B.sup' hB s) := sup'_union hA hB s
  simp only [summary, merge, mergeNorm, hA, hB, hAB', ↓reduceDIte, hmax,
    BlockSummary.mk.injEq, OnlineNormalizer.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · rw [sum_union hAB, sum_mul, sum_mul]
    simp only [exp_sub_mul]
  · rw [sum_union hAB, smul_sum, smul_sum]
    simp only [smul_smul, exp_sub_mul']

/-- **For a nonempty finite family of pairwise disjoint nonempty finite blocks, the merge of their
summaries, in any order, is the summary of their union.** For scores $s_j$ and values $v_j$ of keys,
a block $B_{b_0}$ and a finite set $P$ of further labels, $b_0 \notin P$, with blocks $B_b$ that are
nonempty and pairwise disjoint for $b \in \{b_0\} \cup P$, merging the summaries of the blocks
$B_b$, $b \in P$, into the summary of $B_{b_0}$ gives the summary of
$B_{b_0} \cup \bigcup_{b \in P} B_b$. The merges are taken by Mathlib's fold over a finite set,
which is the same for every order and every bracketing of the merges since the merge is commutative
and associative.

Source: in substance, the rescaling by blocks and the exact softmax attention of T. Dao,
D. Y. Fu, S. Ermon, A. Rudra and C. Ré, *FlashAttention: Fast and memory-efficient exact
attention with IO-awareness*, NeurIPS 2022. Derived here: the statement for all finite families
of blocks. -/
theorem fold_summary {β : Type*} [DecidableEq β] (s : ι → ℝ) (v : ι → V) (B : β → Finset ι)
    (b₀ : β) {P : Finset β} (hb₀ : b₀ ∉ P) (hne : ∀ b ∈ insert b₀ P, (B b).Nonempty)
    (hdisj : (↑(insert b₀ P) : Set β).PairwiseDisjoint B) :
    P.fold merge (summary s v (B b₀)) (fun b => summary s v (B b)) =
      summary s v (B b₀ ∪ P.biUnion B) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih =>
    have hb₀a : b₀ ≠ a := fun h => hb₀ (h ▸ mem_insert_self a P)
    have hb₀P : b₀ ∉ P := fun h => hb₀ (mem_insert_of_mem h)
    have hsub : (↑(insert b₀ P) : Set β) ⊆ ↑(insert b₀ (insert a P)) := by
      intro b hb
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hb ⊢
      rcases hb with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have ih' := ih hb₀P (fun b hb => hne b (by
      simp only [mem_insert] at hb ⊢
      rcases hb with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h))) (hdisj.subset hsub)
    have haI : a ∈ insert b₀ (insert a P) := mem_insert_of_mem (mem_insert_self a P)
    have hdA : Disjoint (B a) (B b₀ ∪ P.biUnion B) := by
      refine disjoint_union_right.2 ⟨hdisj haI (mem_insert_self _ _) (Ne.symm hb₀a), ?_⟩
      refine (disjoint_biUnion_right _ _ _).2 fun b hb => hdisj haI ?_ fun h => ha (h ▸ hb)
      exact mem_insert_of_mem (mem_insert_of_mem hb)
    have hneU : (B b₀ ∪ P.biUnion B).Nonempty :=
      (hne b₀ (mem_insert_self _ _)).mono subset_union_left
    rw [fold_insert ha, ih', summary_union s v (hne a haI) hneU hdA, biUnion_insert,
      union_left_comm]

omit [DecidableEq ι] in
/-- **The summary of all the keys of a nonempty finite set gives the log-normalizer and the
attention output.** For a nonempty finite set of keys with scores $s_j$ and values $v_j$, the
summary $(m, \ell, u)$ of all the keys has $m = \max_j s_j$, $m + \log \ell = \log \sum_j e^{s_j}$
and $\ell^{-1} u = \sum_j \mathrm{softmax}(s)_j v_j$.

Source: in substance, M. Milakov and N. Gimelshein, *Online normalizer calculation for
softmax*, preprint, 2018, and the exact softmax attention of T. Dao, D. Y. Fu, S. Ermon,
A. Rudra and C. Ré, *FlashAttention: Fast and memory-efficient exact attention with
IO-awareness*, NeurIPS 2022. Derived here: this statement. -/
theorem summary_univ [Fintype ι] [Nonempty ι] (s : ι → ℝ) (v : ι → V) :
    (summary s v univ).norm.maxScore = univ.sup' univ_nonempty s ∧
      (summary s v univ).norm.maxScore + log (summary s v univ).norm.denom = Real.logSumExp s ∧
      ((summary s v univ).norm.denom)⁻¹ • (summary s v univ).out =
        ∑ j, Cslib.MachineLearning.softmax s j • v j := by
  set M := univ.sup' univ_nonempty s with hM
  have hm : (summary s v univ).norm.maxScore = M := by simp [summary, hM]
  have hl : (summary s v univ).norm.denom = ∑ j, exp (s j + -M) := by
    simp only [summary, univ_nonempty, ↓reduceDIte, ← hM, sub_eq_add_neg]
  refine ⟨hm, ?_, ?_⟩
  · have h : log (∑ j, exp (s j + -M)) = Real.logSumExp s + -M := Real.logSumExp_add_const s (-M)
    rw [hm, hl, h]
    ring
  · simp only [summary, univ_nonempty, ↓reduceDIte, ← hM, smul_sum, smul_smul, sub_eq_add_neg]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    have h : exp (s j + -M) / ∑ k, exp (s k + -M) = Real.softmax s j :=
      Real.softmax_add_const s (-M) j
    rw [inv_mul_eq_div]
    exact h

omit [DecidableEq ι] in
/-- **The sum of shifted exponentials of a nonempty block lies between $1$ and its size, and every
shifted exponential in a block and every rescaling factor in a merge lies in $(0, 1]$.** For scores
$s_j$ of keys and a nonempty finite block $A$ with largest score $m_A$:
$1 \le \sum_{j \in A} e^{s_j - m_A} \le |A|$, and $0 < e^{s_j - m_A} \le 1$ for every $j \in A$. For
two summaries with largest scores $m_A$ and $m_B$ and $m = \max(m_A, m_B)$, $0 < e^{m_A - m} \le 1$
and $0 < e^{m_B - m} \le 1$.

Source: in substance, the bounds of M. Milakov and N. Gimelshein, *Online normalizer calculation
for softmax*, preprint, 2018. Derived here: this statement. -/
theorem summary_range (s : ι → ℝ) (v : ι → V) {A : Finset ι} (hA : A.Nonempty) :
    (1 ≤ (summary s v A).norm.denom ∧ (summary s v A).norm.denom ≤ A.card) ∧
      (∀ j ∈ A, 0 < exp (s j - (summary s v A).norm.maxScore) ∧
        exp (s j - (summary s v A).norm.maxScore) ≤ 1) ∧
      ∀ ma mb : ℝ, (0 < exp (ma - max ma mb) ∧ exp (ma - max ma mb) ≤ 1) ∧
        (0 < exp (mb - max ma mb) ∧ exp (mb - max ma mb) ≤ 1) := by
  have hm : (summary s v A).norm.maxScore = A.sup' hA s := by simp [summary, hA]
  have hd : (summary s v A).norm.denom = ∑ j ∈ A, exp (s j - A.sup' hA s) := by
    simp [summary, hA]
  have hle : ∀ j ∈ A, exp (s j - A.sup' hA s) ≤ 1 := fun j hj =>
    exp_le_one_iff.2 (by linarith [le_sup' s hj])
  refine ⟨⟨?_, ?_⟩, fun j hj => ⟨exp_pos _, hm ▸ hle j hj⟩, fun ma mb =>
    ⟨⟨exp_pos _, exp_le_one_iff.2 (by linarith [le_max_left ma mb])⟩,
      ⟨exp_pos _, exp_le_one_iff.2 (by linarith [le_max_right ma mb])⟩⟩⟩
  · obtain ⟨j₀, hj₀, hj₀max⟩ := exists_mem_eq_sup' hA s
    rw [hd]
    calc (1 : ℝ) = exp (s j₀ - A.sup' hA s) := by rw [← hj₀max, sub_self, exp_zero]
      _ ≤ ∑ j ∈ A, exp (s j - A.sup' hA s) :=
        single_le_sum (f := fun j => exp (s j - A.sup' hA s)) (fun j _ => (exp_pos _).le) hj₀
  · rw [hd]
    calc ∑ j ∈ A, exp (s j - A.sup' hA s) ≤ ∑ _j ∈ A, (1 : ℝ) := sum_le_sum hle
      _ = A.card := by rw [sum_const, nsmul_one]

end Cslib.MachineLearning.BlockwiseAttention
