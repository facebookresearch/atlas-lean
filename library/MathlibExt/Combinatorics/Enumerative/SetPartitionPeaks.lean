/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

open scoped BigOperators

namespace MetaMathlibExt.symmetricPeaks_derivative_generatingFunction

/-- **Partition words with a fixed number of blocks.** For natural numbers $n$ and $k$, the
finite set $P_{n,k}$ consists of the length-$n$ words on $\{0,\ldots,k-1\}$ that use every
letter and in which every letter smaller than $w_i$ occurs before position $i$. These words
encode the partitions of an $n$-element set into $k$ blocks. -/
def partitionWords (n k : ℕ) : Finset (Fin n → Fin k) :=
  Finset.univ.filter fun f : Fin n → Fin k =>
    Function.Surjective f ∧
    ∀ i : Fin n, ∀ m : Fin k,
      m.val < (f i).val → ∃ j : Fin n, j.val < i.val ∧ f j = m

private lemma tp_N2 (n k : ℕ) (g : Fin n → Fin (k + 1)) (hg : g ∈ partitionWords n (k + 1))
    (a : Fin (k + 1)) : Fin.snoc g a ∈ partitionWords (n+1) (k+1) := by
  obtain ⟨hsurj, hgrow⟩ := (Finset.mem_filter.mp hg).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro m
    obtain ⟨i, hi⟩ := hsurj m
    exact ⟨i.castSucc, by rw [Fin.snoc_castSucc, hi]⟩
  · intro i m hm
    cases i using Fin.lastCases with
    | last =>
      obtain ⟨j, hj⟩ := hsurj m
      exact ⟨j.castSucc, j.isLt, by rw [Fin.snoc_castSucc, hj]⟩
    | cast i =>
      rw [Fin.snoc_castSucc] at hm
      obtain ⟨j, hj, hjm⟩ := hgrow i m hm
      exact ⟨j.castSucc, hj, by rw [Fin.snoc_castSucc, hjm]⟩

private lemma tp_N3 (n k : ℕ) (g : Fin n → Fin k) (hg : g ∈ partitionWords n k) :
    Fin.snoc (Fin.castSucc ∘ g) (Fin.last k) ∈ partitionWords (n+1) (k+1) := by
  obtain ⟨hsurj, hgrow⟩ := (Finset.mem_filter.mp hg).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro m
    cases m using Fin.lastCases with
    | last => exact ⟨Fin.last n, Fin.snoc_last ..⟩
    | cast m =>
      obtain ⟨i, hi⟩ := hsurj m
      exact ⟨i.castSucc, by simp [hi]⟩
  · intro i m hm
    obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hm)
    cases i using Fin.lastCases with
    | last =>
      obtain ⟨j, hj⟩ := hsurj m
      exact ⟨j.castSucc, j.isLt, by simp [hj]⟩
    | cast i =>
      rw [Fin.snoc_castSucc] at hm
      obtain ⟨j, hj, hjm⟩ := hgrow i m hm
      exact ⟨j.castSucc, hj, by simp [hjm]⟩

private lemma tp_N4 (n k : ℕ) (f : Fin (n + 1) → Fin (k + 1))
    (hf : f ∈ partitionWords (n + 1) (k + 1)) :
    Fin.init f ∈ partitionWords n (k+1) ∨
      (f (Fin.last n) = Fin.last k ∧
        ∃ g : Fin n → Fin k, g ∈ partitionWords n k ∧ Fin.init f = Fin.castSucc ∘ g) := by
  obtain ⟨hsurj, hgrow⟩ := (Finset.mem_filter.mp hf).2
  -- Any earlier occurrence is in the prefix, even when i is the last position.
  have earlier (i : Fin (n + 1)) (m : Fin (k + 1)) (hm : m.val < (f i).val) :
      ∃ j : Fin n, j.val < i.val ∧ Fin.init f j = m := by
    obtain ⟨j, hj, hjm⟩ := hgrow i m hm
    exact ⟨j.castPred (Fin.ne_last_of_lt hj), hj, hjm⟩
  -- In particular, all letters below the largest already occur in the prefix.
  obtain ⟨p, hp⟩ := hsurj (Fin.last k)
  have smaller (m : Fin k) : ∃ i, Fin.init f i = m.castSucc := by
    obtain ⟨j, _, hj⟩ := earlier p m.castSucc (by rw [hp]; exact m.isLt)
    exact ⟨j, hj⟩
  by_cases hlast : ∃ i, Fin.init f i = Fin.last k
  · left
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun i => earlier i.castSucc⟩
    intro m
    exact Fin.lastCases hlast smaller m
  · right
    rcases Fin.eq_castSucc_or_eq_last p with ⟨i, rfl⟩ | rfl
    · exact (hlast ⟨i, hp⟩).elim
    let g (i : Fin n) := (Fin.init f i).castPred (fun h => hlast ⟨i, h⟩)
    refine ⟨hp, g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
      funext fun i => (Fin.castSucc_castPred _ _).symm⟩
    · intro m
      obtain ⟨i, hi⟩ := smaller m
      exact ⟨i, (Fin.castPred_eq_iff_eq_castSucc ..).mpr hi⟩
    · intro i m hm
      obtain ⟨j, hj, hjm⟩ := earlier i.castSucc m.castSucc hm
      exact ⟨j, hj, (Fin.castPred_eq_iff_eq_castSucc ..).mpr hjm⟩

/-- **Last-letter decomposition of a sum over partition words.** For natural numbers $n,k$,
let $P_{n,k}$ be the surjective restricted-growth words of length $n$ on $k$ letters. For any
natural-valued weight $F$ on length-$(n+1)$ words on $\{0,\ldots,k\}$,
$$\sum_{w\in P_{n+1,k+1}} F(w) = \sum_{u\in P_{n,k}} F(uk)
  + \sum_{u\in P_{n,k+1}} \sum_{a=0}^k F(ua),$$
where $ua$ appends the letter $a$ to $u$. The first sum introduces the largest letter, and
the second extends a prefix that already uses every letter. -/
theorem sum_partitionWords_snoc (n k : ℕ) (F : (Fin (n + 1) → Fin (k + 1)) → ℕ) :
    ∑ f ∈ partitionWords (n+1) (k+1), F f
      = (∑ g ∈ partitionWords n k, F (Fin.snoc (Fin.castSucc ∘ g) (Fin.last k)))
        + ∑ g ∈ partitionWords n (k+1), ∑ a : Fin (k+1), F (Fin.snoc g a) := by
  let newBlock : (Fin n → Fin k) → (Fin (n+1) → Fin (k+1)) :=
    fun g => Fin.snoc (Fin.castSucc ∘ g) (Fin.last k)
  let extend : (Fin n → Fin (k+1)) × Fin (k+1) → (Fin (n+1) → Fin (k+1)) :=
    fun p => Fin.snoc p.1 p.2
  have hnew : Function.Injective newBlock := by
    intro g g' h
    exact (Fin.castSucc_injective k).comp_left (Fin.snoc_inj.mp h).1
  have hext : Function.Injective extend := by
    intro p q h
    exact Prod.ext (Fin.snoc_inj.mp h).1 (Fin.snoc_inj.mp h).2
  let S := (partitionWords n k).image newBlock
  let T := ((partitionWords n (k+1)) ×ˢ Finset.univ).image extend
  have hdisj : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun f hf hf' => ?_
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨⟨g', a⟩, hg', heq⟩ := Finset.mem_image.mp hf'
    have hprefix : g' = Fin.castSucc ∘ g := (Fin.snoc_inj.mp heq).1
    obtain ⟨hsurj, _⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hg').1).2
    obtain ⟨i, hi⟩ := hsurj (Fin.last k)
    rw [hprefix] at hi
    exact Fin.castSucc_ne_last (g i) hi
  have hsplit : partitionWords (n+1) (k+1) = S ∪ T := by
    ext f
    simp only [S, T, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      and_true]
    constructor
    · intro hf
      rcases tp_N4 n k f hf with h | ⟨hlast, g, hg, hinit⟩
      · exact Or.inr ⟨(Fin.init f, f (Fin.last n)), h, Fin.snoc_init_self f⟩
      · exact Or.inl ⟨g, hg, by simpa only [hinit, hlast] using Fin.snoc_init_self f⟩
    · rintro (⟨g, hg, rfl⟩ | ⟨⟨g, a⟩, hg, rfl⟩)
      · exact tp_N3 n k g hg
      · exact tp_N2 n k g hg a
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hnew.injOn,
    Finset.sum_image hext.injOn, Finset.sum_product]

end MetaMathlibExt.symmetricPeaks_derivative_generatingFunction

open MetaMathlibExt.symmetricPeaks_derivative_generatingFunction

private lemma tp_N1 (K v : ℕ) (h : v ≤ K) :
    ∑ a : Fin K, (if a.val < v then (1:ℕ) else 0) = v := by
  have h1 : (∑ a : Fin K, (if a.val < v then (1:ℕ) else 0))
      = ∑ i ∈ Finset.range K, (if i < v then (1:ℕ) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun b => if b < v then (1:ℕ) else 0) K]
  rw [h1, Finset.sum_boole]
  have h2 : Finset.filter (fun i => i < v) (Finset.range K) = Finset.range v := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h2, Finset.card_range]
  simp

private lemma tp_N9 (k : ℕ) :
    ∑ c : Fin (k+1), ∑ b : Fin (k+1), (if c.val < b.val then b.val else 0)
      = ∑ b ∈ Finset.range (k+1), b * b := by
  rw [Finset.sum_comm]
  have hstep : ∀ b : Fin (k+1),
      (∑ c : Fin (k+1), (if c.val < b.val then b.val else 0)) = b.val * b.val := by
    intro b
    have h1 : (∑ c : Fin (k+1), (if c.val < b.val then b.val else 0))
        = b.val * (∑ c : Fin (k+1), (if c.val < b.val then (1:ℕ) else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      by_cases h : c.val < b.val <;> simp [h]
    rw [h1, tp_N1 (k+1) b.val (le_of_lt b.isLt)]
  rw [Finset.sum_congr rfl (fun b _ => hstep b)]
  rw [← Fin.sum_univ_eq_sum_range (fun b => b * b) (k+1)]

private lemma tp_N11_add (j : ℕ) :
    (∑ b ∈ Finset.range j, b * b) + Nat.choose (j+1) 3 = j * Nat.choose j 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have h1 : Nat.choose (j + 1 + 1) 3 = Nat.choose (j+1) 2 + Nat.choose (j+1) 3 := by
      have := Nat.choose_succ_succ (j+1) 2
      simpa [show j + 1 + 1 = (j+1)+1 from rfl, show (2:ℕ)+1 = 3 from rfl] using this
    have h2 : Nat.choose (j+1) 2 = j + Nat.choose j 2 := by
      have h3 : Nat.choose (j+1) 2 = Nat.choose j 1 + Nat.choose j 2 := by
        have := Nat.choose_succ_succ j 1
        simpa [show (1:ℕ)+1 = 2 from rfl] using this
      rw [h3, Nat.choose_one_right]
    rw [h1]
    nlinarith [ih, h2, Nat.zero_le (Nat.choose j 2), Nat.zero_le j]

private lemma tp_N11 (j : ℕ) :
    j * Nat.choose j 2 - Nat.choose (j + 1) 3 = ∑ b ∈ Finset.range j, b * b := by
  have h := tp_N11_add j
  omega

private def tpH (n k j : ℕ) : ℕ := ∑ t ∈ Finset.range n, j ^ t * Nat.stirlingSecond (n - 1 - t) k

private def tpSq (K : ℕ) : ℕ := ∑ b ∈ Finset.range K, b * b

private lemma tp_N12a : ∀ (n k : ℕ), tpH n k (k+1) = Nat.stirlingSecond n (k+1) := by
  intro n
  induction n with
  | zero => intro k; simp [tpH, Nat.stirlingSecond_zero_succ]
  | succ n ih =>
    intro k
    change (∑ t ∈ Finset.range (n+1), (k+1)^t * Nat.stirlingSecond (n+1-1-t) k)
      = Nat.stirlingSecond (n+1) (k+1)
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul]
    rw [show n + 1 - 1 - 0 = n from by omega]
    have hshape : ∀ t ∈ Finset.range n, (k+1)^(t+1) * Nat.stirlingSecond (n+1-1-(t+1)) k
        = (k+1) * ((k+1)^t * Nat.stirlingSecond (n-1-t) k) := by
      intro t ht
      have hmem : t < n := Finset.mem_range.mp ht
      have heq : n + 1 - 1 - (t + 1) = n - 1 - t := by omega
      rw [heq, pow_succ]
      ring
    rw [Finset.sum_congr rfl hshape, ← Finset.mul_sum]
    change (k+1) * tpH n k (k+1) + Nat.stirlingSecond n k
      = Nat.stirlingSecond (n+1) (k+1)
    rw [ih, Nat.stirlingSecond_succ_succ, add_comm]

private lemma tp_N12b (n k j : ℕ) :
    tpH (n+1) (k+1) j = (k+1) * tpH n (k+1) j + tpH n k j := by
  change (∑ t ∈ Finset.range (n+1), j^t * Nat.stirlingSecond (n+1-1-t) (k+1))
    = (k+1) * (∑ t ∈ Finset.range n, j^t * Nat.stirlingSecond (n-1-t) (k+1))
      + (∑ t ∈ Finset.range n, j^t * Nat.stirlingSecond (n-1-t) k)
  rw [Finset.sum_range_succ]
  have hlast : j^n * Nat.stirlingSecond (n+1-1-n) (k+1) = 0 := by
    have : n + 1 - 1 - n = 0 := by omega
    rw [this, Nat.stirlingSecond_zero_succ, mul_zero]
  rw [hlast, add_zero]
  have hterm : ∀ t ∈ Finset.range n,
      j^t * Nat.stirlingSecond (n+1-1-t) (k+1)
        = (k+1) * (j^t * Nat.stirlingSecond (n-1-t) (k+1))
          + j^t * Nat.stirlingSecond (n-1-t) k := by
    intro t ht
    have hmem : t < n := Finset.mem_range.mp ht
    have heq : n + 1 - 1 - t = (n - 1 - t) + 1 := by omega
    rw [heq, Nat.stirlingSecond_succ_succ]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma tp_N13 (n k j : ℕ) :
    ∑ i ∈ Finset.Icc 3 (n - k), j^(i-3) * Nat.stirlingSecond (n - i) k
      = tpH (n - 2) k j := by
  have hstep1 : ∑ i ∈ Finset.Icc 3 (n - k), j^(i-3) * Nat.stirlingSecond (n - i) k
      = ∑ i ∈ Finset.Icc 3 n, j^(i-3) * Nat.stirlingSecond (n - i) k := by
    apply Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le n k))
    intro x hx hx2
    simp only [Finset.mem_Icc] at hx hx2
    push Not at hx2
    have hlt : n - x < k := by omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, mul_zero]
  rw [hstep1]
  have hIcc : Finset.Icc 3 n = Finset.Ico 3 (n+1) := by
    rw [Finset.Ico_add_one_right_eq_Icc]
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  change (∑ t ∈ Finset.range (n + 1 - 3), j^(3+t-3) * Nat.stirlingSecond (n-(3+t)) k)
    = tpH (n-2) k j
  have hlen : n + 1 - 3 = n - 2 := by omega
  rw [hlen]
  change (∑ t ∈ Finset.range (n-2), j^(3+t-3) * Nat.stirlingSecond (n-(3+t)) k)
    = ∑ t ∈ Finset.range (n-2), j^t * Nat.stirlingSecond (n-2-1-t) k
  apply Finset.sum_congr rfl
  intro t _
  have e1 : 3 + t - 3 = t := by omega
  have e2 : n - (3 + t) = n - 2 - 1 - t := by omega
  rw [e1, e2]

namespace MetaMathlibExt.symmetricPeaks_derivative_generatingFunction

/-- **Cardinality of the partition words.** For natural numbers $n,k$, the number of surjective
restricted-growth words of length $n$ on $k$ letters is the Stirling number of the second kind
$S(n,k)$. -/
theorem card_partitionWords (n k : ℕ) : (partitionWords n k).card = Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [partitionWords, Function.Surjective]
  | succ n ih =>
    cases k with
    | zero => simp [partitionWords]
    | succ k =>
      rw [Finset.card_eq_sum_ones, sum_partitionWords_snoc n k (fun _ => 1)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
        ih, Nat.stirlingSecond_succ_succ]
      rw [mul_comm, add_comm]

end MetaMathlibExt.symmetricPeaks_derivative_generatingFunction

private def tpPeaks (n K : ℕ) (f : Fin n → Fin K) : ℕ :=
  (Finset.univ.filter (fun i : Fin n =>
    i.val ≠ 0 ∧
    if h : i.val + 1 < n then
      (f ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩).val <
          (f i).val ∧
        (f ⟨i.val + 1, h⟩).val < (f i).val
    else False)).card

private def tpT (n k : ℕ) : ℕ := ∑ f ∈ partitionWords n k, tpPeaks n k f

private def tpR (n k : ℕ) : ℕ :=
  Nat.choose k 2 * Nat.stirlingSecond (n - 1) k +
    ∑ j ∈ Finset.Icc 2 k,
      (j * Nat.choose j 2 - Nat.choose (j + 1) 3) *
        ∑ i ∈ Finset.Icc 3 (n - k),
          j ^ (i - 3) * Nat.stirlingSecond (n - i) k

private def tpA (n k : ℕ) : ℕ :=
  ∑ g ∈ partitionWords (n+2) (k+1),
    (if (g (Fin.castSucc (Fin.last n))).val < (g (Fin.last (n+1))).val
      then (g (Fin.last (n+1))).val else 0)

-- Index the interior positions by their left neighbours.
private lemma tp_bridge (n K : ℕ) (f : Fin (n + 2) → Fin K) :
    tpPeaks (n + 2) K f = ∑ i : Fin n,
      if (f i.castSucc.castSucc).val < (f i.succ.castSucc).val ∧
          (f i.succ.succ).val < (f i.succ.castSucc).val then 1 else 0 := by
  rw [tpPeaks, Finset.card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp
  rfl

private lemma tp_N7 (n K : ℕ) (g : Fin (n + 2) → Fin K) (a : Fin K) :
    tpPeaks (n+3) K (Fin.snoc (α := fun _ => Fin K) g a)
      = tpPeaks (n+2) K g
        + (if (g (Fin.castSucc (Fin.last n))).val < (g (Fin.last (n+1))).val ∧
            a.val < (g (Fin.last (n+1))).val then 1 else 0) := by
  rw [tp_bridge, tp_bridge, Fin.sum_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

private lemma tp_N8 (n k : ℕ) :
    tpT (n+3) (k+1) = tpT (n+2) k + (k+1) * tpT (n+2) (k+1) + tpA n k := by
  rw [add_assoc (tpT (n + 2) k)]
  unfold tpT tpA
  rw [sum_partitionWords_snoc (n + 2) k]
  congr 1
  · -- A new largest letter cannot complete a peak.
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [tp_N7, ite_eq_right, add_zero]
    · rfl
    · exact fun h => (g (Fin.last (n + 1))).isLt.asymm h.2
  · -- After a rise, each letter below the final letter of the prefix completes a peak.
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [tp_N7 n, Finset.sum_add_distrib, ite_and, Finset.sum_ite_irrel,
      tp_N1 _ _ (g (Fin.last (n + 1))).isLt.le, Finset.sum_const_zero]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma tp_N10 (n k : ℕ) :
    tpA n k = k * Nat.stirlingSecond (n+1) k
      + tpSq (k+1) * Nat.stirlingSecond n (k+1) := by
  unfold tpA
  rw [sum_partitionWords_snoc (n + 1) k]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply, Fin.val_castSucc,
    Fin.val_last, Fin.is_lt, ↓reduceIte]
  congr 1
  · rw [Finset.sum_const, card_partitionWords, smul_eq_mul, mul_comm]
  · -- Split the prefix again: a new largest penultimate letter precludes a final rise.
    rw [sum_partitionWords_snoc n k]
    have hmax (b : Fin (k + 1)) : ¬ k < b.val := Nat.not_lt.mpr (Nat.le_of_lt_succ b.isLt)
    simp only [Fin.snoc_last, Fin.val_last, hmax, ↓reduceIte, Finset.sum_const_zero,
      zero_add, tp_N9]
    rw [Finset.sum_const, card_partitionWords, smul_eq_mul, mul_comm, tpSq]

private lemma tp_Rnorm (n k : ℕ) : tpR n k
    = Nat.choose k 2 * Nat.stirlingSecond (n-1) k
      + ∑ j ∈ Finset.Icc 2 k, tpSq j * tpH (n-2) k j := by
  unfold tpR
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [tp_N11, tp_N13]
  rfl

private lemma tp_N14 (m k : ℕ) :
    tpR (m+3) (k+1) = tpR (m+2) k + (k+1) * tpR (m+2) (k+1)
      + k * Nat.stirlingSecond (m+1) k
      + tpSq (k+1) * Nat.stirlingSecond m (k+1) := by
  simp only [tp_Rnorm, Nat.reduceSubDiff, Nat.add_sub_cancel]
  have hC : Nat.choose (k+1) 2 = k + Nat.choose k 2 := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_succ k 1
  by_cases hk : k = 0
  · subst k
    simp [tpSq]
  · have hterm (j : ℕ) : tpSq j * tpH (m+1) (k+1) j =
        (k+1) * (tpSq j * tpH m (k+1) j) + tpSq j * tpH m k j := by
      rw [tp_N12b, mul_add, mul_left_comm]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_Icc_succ_top (by omega : 2 ≤ k+1) (fun j => tpSq j * tpH m k j),
      tp_N12a, Nat.stirlingSecond_succ_succ (m+1) k, hC]
    ring

private lemma tp_N15a (m k : ℕ) (hm : m ≤ 2) : tpT m k = 0 := by
  change (∑ f ∈ partitionWords m k, tpPeaks m k f) = 0
  apply Finset.sum_eq_zero
  intro f _
  unfold tpPeaks
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [Finset.mem_filter] at hi
  obtain ⟨_, hP⟩ := hi
  obtain ⟨hne, hd⟩ := hP
  by_cases h : i.val + 1 < m
  · have hlt := i.isLt
    omega
  · simp [h] at hd

private lemma tp_N15b (m : ℕ) : tpT (m+1) 0 = 0 := by
  have hempty : partitionWords (m+1) 0 = ∅ := by
    rw [← Finset.card_eq_zero, card_partitionWords, Nat.stirlingSecond_succ_zero]
  simp [tpT, hempty]

private lemma tp_N15c (m k : ℕ) (hm : m ≤ 2) : tpR m k = 0 := by
  have hempty : Finset.Icc 3 (m - k) = (∅ : Finset ℕ) := by
    apply Finset.Icc_eq_empty
    omega
  have h1 : Nat.choose k 2 * Nat.stirlingSecond (m-1) k = 0 := by
    by_cases hk : k ≤ 1
    · have hch : Nat.choose k 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch, zero_mul]
    · have hlt : m - 1 < k := by omega
      rw [Nat.stirlingSecond_eq_zero_of_lt hlt, mul_zero]
  unfold tpR
  rw [hempty, h1]
  simp

private lemma tp_N15d (n : ℕ) : tpR n 0 = 0 := by
  unfold tpR
  have e1 : Finset.Icc 2 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by omega)
  have c0 : Nat.choose 0 2 = 0 := by decide
  rw [e1, Finset.sum_empty, c0]
  ring

section
namespace MetaMathlibExt

/--
**Total number of peaks over set partitions.** For natural numbers $n$ and $k$, call a word
$\pi = \pi_1 \cdots \pi_n$ on the alphabet $\{0, \dots, k-1\}$ a restricted growth word if it uses
every letter and, for every position $i$, every letter smaller than $\pi_i$ occurs among
$\pi_1, \dots, \pi_{i-1}$; these words encode the partitions of $[n]$ into $k$ blocks. A peak of
$\pi$ is a position $i$ with $1 < i < n$ and $\pi_{i-1} < \pi_i > \pi_{i+1}$. Then the total
number of peaks, summed over all restricted growth words of length $n$ on $k$ letters, equals
$$\binom{k}{2} S(n-1, k) + \sum_{j=2}^{k} \left(j \binom{j}{2} - \binom{j+1}{3}\right)
\sum_{i=3}^{n-k} j^{i-3}\, S(n-i, k),$$
where $S(m, k)$ is the Stirling number of the second kind, $n - 1$ is read as $0$ when $n = 0$,
and the inner sum is empty when $n - k < 3$.

Proves `Wanted` entry `total_peaks_canonical`.

Source: Toufik Mansour and Mark Shattuck, "Counting Peaks and Valleys in a Partition
of a Set", Journal of Integer Sequences 13 (2010), Article 10.6.8, Corollary 2,
lines 388-394, <https://cs.uwaterloo.ca/journals/JIS/VOL13/Shattuck/shattuck3.tex>.
-/
theorem total_peaks_canonical (n k : ℕ)
    : (∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin k =>
          Function.Surjective f ∧
          ∀ i : Fin n, ∀ m : Fin k,
            m.val < (f i).val → ∃ j : Fin n, j.val < i.val ∧ f j = m),
        (Finset.univ.filter (fun i : Fin n =>
          i.val ≠ 0 ∧
          if h : i.val + 1 < n then
            (f ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩).val <
                (f i).val ∧
              (f ⟨i.val + 1, h⟩).val < (f i).val
          else False)).card) =
      Nat.choose k 2 * Nat.stirlingSecond (n - 1) k +
        ∑ j ∈ Finset.Icc 2 k,
          (j * Nat.choose j 2 - Nat.choose (j + 1) 3) *
            ∑ i ∈ Finset.Icc 3 (n - k),
              j ^ (i - 3) * Nat.stirlingSecond (n - i) k := by
  have hT : (∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin k =>
          Function.Surjective f ∧
          ∀ i : Fin n, ∀ m : Fin k,
            m.val < (f i).val → ∃ j : Fin n, j.val < i.val ∧ f j = m),
        (Finset.univ.filter (fun i : Fin n =>
          i.val ≠ 0 ∧
          if h : i.val + 1 < n then
            (f ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩).val <
                (f i).val ∧
              (f ⟨i.val + 1, h⟩).val < (f i).val
          else False)).card) = tpT n k := rfl
  have hR : (Nat.choose k 2 * Nat.stirlingSecond (n - 1) k +
        ∑ j ∈ Finset.Icc 2 k,
          (j * Nat.choose j 2 - Nat.choose (j + 1) 3) *
            ∑ i ∈ Finset.Icc 3 (n - k),
              j ^ (i - 3) * Nat.stirlingSecond (n - i) k) = tpR n k := rfl
  rw [hT, hR]
  clear hT hR
  induction n generalizing k with
  | zero =>
    rw [tp_N15a 0 k (by omega), tp_N15c 0 k (by omega)]
  | succ m ih =>
    cases m with
    | zero =>
      change tpT 1 k = tpR 1 k
      rw [tp_N15a 1 k (by omega), tp_N15c 1 k (by omega)]
    | succ m0 =>
      cases m0 with
      | zero =>
        change tpT 2 k = tpR 2 k
        rw [tp_N15a 2 k (by omega), tp_N15c 2 k (by omega)]
      | succ m' =>
        cases k with
        | zero =>
          exact (tp_N15b _).trans (tp_N15d _).symm
        | succ k'' =>
          change tpT (m'+3) (k''+1) = tpR (m'+3) (k''+1)
          rw [tp_N8 m' k'', tp_N10 m' k'']
          have ih1 : tpT (m'+2) k'' = tpR (m'+2) k'' := ih k''
          have ih2 : tpT (m'+2) (k''+1) = tpR (m'+2) (k''+1) := ih (k''+1)
          rw [ih1, ih2]
          have h14 := tp_N14 m' k''
          omega

end MetaMathlibExt
end
