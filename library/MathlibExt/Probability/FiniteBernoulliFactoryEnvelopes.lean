/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Compatible decisions at multiple inspection times of a biased coin

A word is its finite set of heads positions, numbered from zero. Counts are raw integers,
not probabilities conditional on the number of heads. We store rejected rather than possible
acceptance counts: the upper envelope subtracts the rejected probability from one.
-/

namespace ProbabilityTheory.CoinEnvelopes

open Finset MeasureTheory
open scoped unitInterval

private abbrev layer (n k : ℕ) := (range n).powersetCard k

/-- **Number of accepted words in a heads layer.** Among a family of words, count those
whose heads set is contained in the first $n$ positions and has size $k$. A set containing
a later position is not a length-$n$ word and is not counted.

Source: Ş. Nacu and Y. Peres, *Fast simulation of new coins from old*,
[§2, Proposition 3, proof, p. 5](https://arxiv.org/pdf/math/0309222v5#page=5), for layer counts. -/
@[expose] public def count (n : ℕ) (A : Finset (Finset ℕ)) (k : ℕ) : ℕ :=
  ((range n).powersetCard k ∩ A).card

/-- **Elevation of raw word counts across a batch of tosses.** The inherited count at
$k$ heads after $d$ additional flips sums the old count at $i$ heads times $\binom d{k-i}$
over $0\le i\le k$. For a length-$m$ table, extend its counts by zero beyond $m$; these are
the degree-$m+d$ coefficients after multiplying its homogeneous polynomial by $(x+y)^d$.

Source: Nacu and Peres,
[§2, Proposition 3(iv), (2), pp. 4–5](https://arxiv.org/pdf/math/0309222v5#page=5). -/
@[expose] public def elevate (d : ℕ) (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range (k + 1), a i * d.choose (k - i)

private def inherited (m n : ℕ) (A : Finset (Finset ℕ)) :=
  (range n).powerset.filter fun w ↦ w ∩ range m ∈ A

private lemma prefix_count {m n k : ℕ} (mn : m ≤ n) {u : Finset ℕ} (hu : u ⊆ range m)
    (uk : u.card ≤ k) : ((layer n k).filter (fun w ↦ w ∩ range m = u)).card =
      (n - m).choose (k - u.card) := by
  let D := range n \ range m
  have sub : range m ⊆ range n := range_mono mn
  have dis : Disjoint u D := disjoint_left.mpr fun i hi h ↦ (mem_sdiff.mp h).2 (hu hi)
  have same : (layer n k).filter (fun w ↦ w ∩ range m = u) =
      ((u ∪ D).powersetCard k).filter (u ⊆ ·) := by
    ext w; simp only [mem_filter, mem_powersetCard]; constructor
    · rintro ⟨⟨hw, size⟩, hpref⟩
      refine ⟨⟨?_, size⟩, hpref ▸ inter_subset_left⟩
      intro i hi; by_cases hm : i ∈ range m
      · exact mem_union_left _ (hpref ▸ mem_inter.mpr ⟨hi, hm⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hw hi, hm⟩)
    · rintro ⟨⟨hw, size⟩, uw⟩
      refine ⟨⟨hw.trans (union_subset (hu.trans sub) sdiff_subset), size⟩, ?_⟩
      refine Subset.antisymm ?_ (subset_inter uw hu); intro i hi
      rcases mem_union.mp (hw (mem_inter.mp hi).1) with h | h
      · exact h
      · exact ((mem_sdiff.mp h).2 (mem_inter.mp hi).2).elim
  rw [same, card_filter_powersetCard_subset u (u ∪ D) k subset_union_left uk,
    card_union_of_disjoint dis, Nat.add_sub_cancel_left, card_sdiff_of_subset sub, card_range,
    card_range]

private lemma counted_inherit {m n : ℕ} (mn : m ≤ n) (A : Finset (Finset ℕ)) (k : ℕ) :
    count n (inherited m n A) k = elevate (n - m) (count m A) k := by
  classical
  let C := layer n k ∩ inherited m n A
  let U := (range (k + 1)).biUnion fun i ↦ layer m i ∩ A
  let pre (w : Finset ℕ) := w ∩ range m
  have maps : ∀ w ∈ C, pre w ∈ U := by
    intro w hw; obtain ⟨h, g⟩ := mem_inter.mp hw
    have p : pre w ∈ A := (mem_filter.mp g).2
    refine mem_biUnion.mpr ⟨(pre w).card, mem_range.mpr (Nat.lt_succ_iff.mpr ?_),
      mem_inter.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, rfl⟩, p⟩⟩
    exact (card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp h).2
  have fib u (hu : u ∈ U) : (C.filter fun w ↦ pre w = u).card = (n - m).choose (k - u.card) := by
    obtain ⟨i, hi, ui⟩ := mem_biUnion.mp hu; obtain ⟨l, hA⟩ := mem_inter.mp ui
    have L := mem_powersetCard.mp l
    rw [show C.filter (fun w ↦ pre w = u) = (layer n k).filter (fun w ↦ pre w = u) by
      ext w; simp only [C, mem_filter, mem_inter, inherited, mem_powerset]; constructor
      · rintro ⟨⟨l, _⟩, e⟩; exact ⟨l, e⟩
      · rintro ⟨a, e⟩; exact ⟨⟨a, (mem_powersetCard.mp a).1, show pre w ∈ A by rwa [e]⟩, e⟩]
    apply prefix_count mn L.1; rw [L.2]; exact Nat.le_of_lt_succ (mem_range.mp hi)
  have dis : Set.PairwiseDisjoint (range (k + 1) : Set ℕ) (fun i ↦ layer m i ∩ A) := by
    intro i _ j _ ne; apply disjoint_left.mpr; intro u ui uj
    have ci := (mem_powersetCard.mp (mem_inter.mp ui).1).2
    exact ne (ci.symm.trans (mem_powersetCard.mp (mem_inter.mp uj).1).2)
  change C.card = _
  rw [card_eq_sum_card_fiberwise maps, sum_congr rfl fib, sum_biUnion dis]
  apply sum_congr rfl; intro i hi
  have e : ∀ u ∈ layer m i ∩ A, (n - m).choose (k - u.card) = (n - m).choose (k - i) :=
    fun u h ↦ congrArg _ (congrArg (k - ·) (mem_powersetCard.mp (mem_inter.mp h).1).2)
  rw [sum_congr rfl e]; simp [count]

/-- **Two-sided decisions at one inspection.** The accepted and rejected words of length
$n$ are disjoint. Words in neither set are still awaiting a decision.

Source: Nacu and Peres,
[§2, Proposition 3, pp. 4–6](https://arxiv.org/pdf/math/0309222v5#page=4),
with the rejected set equal to the complement of the paper's upper set. -/
public structure Decision (n : ℕ) where
  /-- Words accepted by this inspection. -/
  yes : Finset (Finset ℕ)
  /-- Words rejected by this inspection. -/
  no : Finset (Finset ℕ)
  /-- Every accepted word uses only positions before the inspection. -/
  yes_sub : yes ⊆ (range n).powerset
  /-- Every rejected word uses only positions before the inspection. -/
  no_sub : no ⊆ (range n).powerset
  /-- No word is both accepted and rejected. -/
  separate : Disjoint yes no

/-- **Persistence between inspections.** For each length-$n$ word $w$, intersect its heads
set with the first $m$ positions. If that set is accepted (or rejected) by the old table,
$w$ must be accepted (or rejected) by the new one. For $m\le n$ this preserves the old
decision on every extension; a previously undecided word may now receive a decision.

Source: Nacu and Peres,
[§2, Proposition 3(iv), (4), pp. 5–6](https://arxiv.org/pdf/math/0309222v5#page=6). -/
@[expose] public def Extends {m n : ℕ} (old : Decision m) (new : Decision n) : Prop :=
  ∀ w ⊆ range n, (w ∩ range m ∈ old.yes → w ∈ new.yes) ∧ (w ∩ range m ∈ old.no → w ∈ new.no)

private lemma capacity {n} (t : Decision n) (k : ℕ) :
    count n t.yes k + count n t.no k ≤ n.choose k := by
  let L := layer n k
  have h : Disjoint (L ∩ t.yes) (L ∩ t.no) := t.separate.mono inter_subset_right inter_subset_right
  change (L ∩ t.yes).card + (L ∩ t.no).card ≤ _
  rw [← card_union_of_disjoint h]
  exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans_eq (by simp [L])

private lemma inherit_le {m n} (mn : m ≤ n) {t : Decision m} {u : Decision n}
    (e : Extends t u) (k : ℕ) :
    elevate (n - m) (count m t.yes) k ≤ count n u.yes k ∧
      elevate (n - m) (count m t.no) k ≤ count n u.no k := by
  rw [← counted_inherit mn, ← counted_inherit mn]
  constructor
  · apply card_le_card; intro w h; obtain ⟨l, g⟩ := mem_inter.mp h
    obtain ⟨hw, v⟩ := mem_filter.mp g
    exact mem_inter.mpr ⟨l, (e w (mem_powerset.mp hw)).1 v⟩
  · apply card_le_card; intro w h; obtain ⟨l, g⟩ := mem_inter.mp h
    obtain ⟨hw, v⟩ := mem_filter.mp g
    exact mem_inter.mpr ⟨l, (e w (mem_powerset.mp hw)).2 v⟩

private lemma fill {α : Type*} {L Y N : Finset α} (yL : Y ⊆ L) (nL : N ⊆ L)
    (sep : Disjoint Y N) {a b : ℕ} (ya : Y.card ≤ a) (nb : N.card ≤ b) (room : a + b ≤ L.card) :
    ∃ A B : Finset α, Y ⊆ A ∧ N ⊆ B ∧ A ⊆ L ∧ B ⊆ L ∧ Disjoint A B ∧ A.card = a ∧ B.card = b := by
  classical
  have h : Y ⊆ L \ N := fun _ hy ↦ mem_sdiff.mpr ⟨yL hy, disjoint_left.mp sep hy⟩
  obtain ⟨A, ay, al, ac⟩ := exists_subsuperset_card_eq h ya (by rw [card_sdiff_of_subset nL]; omega)
  have A' : A ⊆ L := al.trans sdiff_subset
  have hn : N ⊆ L \ A := fun i hi ↦ mem_sdiff.mpr ⟨nL hi, fun ha ↦ (mem_sdiff.mp (al ha)).2 hi⟩
  obtain ⟨B, bn, bl, bc⟩ := exists_subsuperset_card_eq hn nb
    (by rw [card_sdiff_of_subset A', ac]; omega)
  exact ⟨A, B, ay, bn, A', bl.trans sdiff_subset,
    disjoint_left.mpr (fun _ ha hb ↦ (mem_sdiff.mp (bl hb)).2 ha), ac, bc⟩

private abbrev collect (n : ℕ) (Y : ℕ → Finset (Finset ℕ)) := (range (n + 1)).biUnion Y

private lemma collect_eq {n} {Y : ℕ → Finset (Finset ℕ)} (sub : ∀ k, Y k ⊆ layer n k) (k : ℕ) :
    layer n k ∩ collect n Y = Y k := by
  ext w; constructor
  · intro h; obtain ⟨l, u⟩ := mem_inter.mp h; obtain ⟨j, _, wj⟩ := mem_biUnion.mp u
    have e := (mem_powersetCard.mp (sub j wj)).2.symm.trans (mem_powersetCard.mp l).2
    exact e ▸ wj
  · intro wY; have l := sub k wY
    obtain ⟨s, e⟩ := mem_powersetCard.mp l
    have kn : k ≤ n := e ▸ (card_range n ▸ card_le_card s)
    exact mem_inter.mpr ⟨l, mem_biUnion.mpr ⟨k, mem_range.mpr (Nat.lt_succ_of_le kn), wY⟩⟩

/-- **Extend an existing decision without revising any word.** Given a concrete decision at
$m$ flips, counts at a later depth $n$ can be realized by retaining every forced extension
and assigning previously undecided words, provided both inherited lower bounds and the
joint layer capacity hold. The case $m=n$ allows another decision stage with no new toss.

Source: Nacu and Peres,
[§2, proof of Proposition 3, (3)–(4), p. 6](https://arxiv.org/pdf/math/0309222v5#page=6).
-/
public theorem extend_one {m n : ℕ} (mn : m ≤ n) (old : Decision m) (a b : ℕ → ℕ)
    (room : ∀ k, a k + b k ≤ n.choose k)
    (forced : ∀ k, elevate (n - m) (count m old.yes) k ≤ a k ∧
      elevate (n - m) (count m old.no) k ≤ b k) :
    ∃ new : Decision n, Extends old new ∧
      ∀ k, count n new.yes k = a k ∧ count n new.no k = b k := by
  classical
  let F := inherited m n old.yes
  let G := inherited m n old.no
  have sep : Disjoint F G := disjoint_left.mpr (fun w hy hn ↦
    disjoint_left.mp old.separate (mem_filter.mp hy).2 (mem_filter.mp hn).2)
  have f k := fill (L := layer n k) (Y := layer n k ∩ F) (N := layer n k ∩ G)
    inter_subset_left inter_subset_left (sep.mono inter_subset_right inter_subset_right)
    (a := a k) (b := b k) (by
      change count n (inherited m n old.yes) k ≤ _; rw [counted_inherit mn]; exact (forced k).1)
    (by change count n (inherited m n old.no) k ≤ _; rw [counted_inherit mn]; exact (forced k).2)
    (by simpa [layer] using room k)
  choose Y N fy gn yl nl dis yc nc using f
  have sub {Z : ℕ → Finset (Finset ℕ)} (lz : ∀ k, Z k ⊆ layer n k) :
      collect n Z ⊆ (range n).powerset := by
    intro w hw; obtain ⟨k, _, h⟩ := mem_biUnion.mp hw
    exact mem_powerset.mpr (mem_powersetCard.mp (lz k h)).1
  have cut : Disjoint (collect n Y) (collect n N) := by
    apply disjoint_left.mpr; intro w wy wn
    obtain ⟨i, _, hy⟩ := mem_biUnion.mp wy; obtain ⟨j, _, hn⟩ := mem_biUnion.mp wn
    have e := (mem_powersetCard.mp (yl i hy)).2.symm.trans (mem_powersetCard.mp (nl j hn)).2
    subst j; exact disjoint_left.mp (dis i) hy hn
  refine ⟨⟨collect n Y, collect n N, sub yl, sub nl, cut⟩, ?_, ?_⟩
  · intro w hw
    have l : w ∈ layer n w.card := mem_powersetCard.mpr ⟨hw, rfl⟩
    have h : w.card ∈ range (n + 1) :=
      mem_range.mpr (Nat.lt_succ_of_le ((card_le_card hw).trans_eq (card_range _)))
    have hY (v : w ∩ range m ∈ old.yes) : w ∈ F := mem_filter.mpr ⟨mem_powerset.mpr hw, v⟩
    have hN (v : w ∩ range m ∈ old.no) : w ∈ G := mem_filter.mpr ⟨mem_powerset.mpr hw, v⟩
    exact ⟨fun e ↦ mem_biUnion.mpr ⟨_, h, fy _ (mem_inter.mpr ⟨l, hY e⟩)⟩,
      fun e ↦ mem_biUnion.mpr ⟨_, h, gn _ (mem_inter.mpr ⟨l, hN e⟩)⟩⟩
  · intro k; exact ⟨(congrArg Finset.card (collect_eq yl k)).trans (yc k),
      (congrArg Finset.card (collect_eq nl k)).trans (nc k)⟩

private def blank (n : ℕ) : Decision n :=
  ⟨∅, ∅, empty_subset _, empty_subset _, disjoint_empty_left _⟩

/-- **Compatible inspection profiles.** For nondecreasing inspection depths, accepted and rejected
counts together fit in each heads layer. At the next inspection each count must cover all its
inherited extensions, with the appropriate binomial multiplicities for the intervening flips.
The counts at stage $i$ are natural numbers; the capacity bound forces zero for $k>d_i$. The final
inspection may still leave undecided words.

Source: Nacu and Peres,
[§2, Proposition 3 and Remark B, pp. 4–6](https://arxiv.org/pdf/math/0309222v5#page=4),
specialized to finite schedules and integer counts. -/
@[expose] public def Compatible (d : ℕ → ℕ) (a b : ℕ → ℕ → ℕ) (H : ℕ) : Prop :=
  (∀ i ≤ H, ∀ k, a i k + b i k ≤ (d i).choose k) ∧
    ∀ i < H, ∀ k, elevate (d (i + 1) - d i) (a i) k ≤ a (i + 1) k ∧
      elevate (d (i + 1) - d i) (b i) k ≤ b (i + 1) k

/-- **Simultaneous realization of two-sided integer envelopes.** At inspection times
$d_0\le\cdots\le d_H$, one deterministic decision rule realizes all the prescribed accepted
and rejected counts, without changing an earlier decision, exactly when the capacity and
binomial extension inequalities hold. The rule does not depend on the coin bias. Inspections
are indexed by stage: if depths repeat, a later stage may decide without another toss. For
strictly increasing depths, the counts also describe decisions made by each flip horizon.

Source: Nacu and Peres,
[§2, Proposition 3 and Remark B, pp. 4–6](https://arxiv.org/pdf/math/0309222v5#page=5).
This is the finite-horizon construction; no asymptotic approximation assumption is needed. -/
public theorem exists_decisions_iff (d : ℕ → ℕ) (a b : ℕ → ℕ → ℕ) (H : ℕ) (hd : Monotone d) :
    (∃ T : (i : ℕ) → Decision (d i),
      (∀ i ≤ H, ∀ k, count (d i) (T i).yes k = a i k ∧ count (d i) (T i).no k = b i k) ∧
        ∀ i < H, Extends (T i) (T (i + 1))) ↔ Compatible d a b H := by
  constructor
  · rintro ⟨T, cs, ex⟩; constructor
    · intro i hi k; rw [← (cs i hi k).1, ← (cs i hi k).2]; exact capacity _ _
    · intro i hi k; have h := inherit_le (hd (Nat.le_succ i)) (ex i hi) k
      have e1 : count (d i) (T i).yes = a i := funext fun j ↦ (cs i hi.le j).1
      have e2 : count (d i) (T i).no = b i := funext fun j ↦ (cs i hi.le j).2
      rwa [e1, e2, (cs _ hi k).1, (cs _ hi k).2] at h
  · induction H with
    | zero =>
      intro h
      obtain ⟨t, _, cs⟩ := extend_one (m := 0) (Nat.zero_le _) (blank 0) (a 0) (b 0) (h.1 0 le_rfl)
        (by intro k; simp [blank, count, elevate])
      refine ⟨fun i ↦ if e : i = 0 then e ▸ t else blank (d i), ?_, by omega⟩
      intro i hi
      have e : i = 0 := by omega
      subst i; simpa using cs
    | succ N ih =>
      intro h
      obtain ⟨T, cs, ex⟩ := ih ⟨fun i hi ↦ h.1 i (hi.trans (Nat.le_succ _)),
        fun i hi ↦ h.2 i (hi.trans (Nat.lt_succ_self _))⟩
      have forced k := h.2 N (Nat.lt_succ_self _) k
      obtain ⟨t, persist, counts⟩ := extend_one (hd (Nat.le_succ _)) (T N) (a (N + 1)) (b (N + 1))
        (h.1 _ le_rfl) (by
        have e1 := funext (fun j ↦ (cs N le_rfl j).1); have e2 := funext (fun j ↦ (cs N le_rfl j).2)
        simpa only [e1, e2] using forced)
      let U := Function.update T (N + 1) t
      have prev (i) (hi : i ≤ N) : U i = T i := Function.update_of_ne (by omega) ..
      refine ⟨U, ?_, ?_⟩
      · intro i hi; rcases Nat.eq_or_lt_of_le hi with eq | low
        · subst i; simpa [U] using counts
        · rw [prev i (Nat.le_of_lt_succ low)]; exact cs _ (Nat.le_of_lt_succ low)
      · intro i hi; by_cases eq : i = N
        · subst i; rw [prev N le_rfl, show U (N + 1) = t from Function.update_self ..]
          exact persist
        · have low : i < N := by omega
          rw [prev i low.le, prev (i + 1) low]; exact ex i low

/-- **Bernstein mass from raw counts.** For independent Bernoulli tosses of common bias $p$,
the words in a length-$n$ family with layer counts $c_k$ have total probability
$\sum_k c_k p^k(1-p)^{n-k}$.
The binomial multiplicities are already included in the integer counts.

Source: Nacu and Peres,
[§2, Proposition 3, pp. 4–5](https://arxiv.org/pdf/math/0309222v5#page=4). -/
@[expose] public def mass (n : ℕ) (c : ℕ → ℕ) (p : unitInterval) : ℝ :=
  ∑ k ∈ range (n + 1), (c k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)

/-- **Observed heads positions.** Record the positions of the true outcomes in the
first $n$ tosses. Intersecting with an earlier prefix forgets exactly the later tosses.

Source: heads-set representation of the input words in Nacu and Peres,
[§2, pp. 4–5](https://arxiv.org/pdf/math/0309222v5#page=4). -/
@[expose] public def heads {Ω : Type*} (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) : Finset ℕ :=
  (range n).filter (fun i ↦ X i ω = true)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma word_law (p : unitInterval) (X : ℕ → Ω → Bool) (ind : iIndepFun X μ)
    (law : ∀ i, MeasurePreserving (X i) μ (bernoulliMeasure true false p))
    {n} {w : Finset ℕ} (sub : w ⊆ range n) :
    μ.real {ω | heads X n ω = w} = (p : ℝ) ^ w.card * (1 - (p : ℝ)) ^ (n - w.card) := by
  let val i : Bool := decide (i ∈ w)
  have eq : {ω | heads X n ω = w} = ⋂ i ∈ range n, X i ⁻¹' {val i} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro e i hi; have h : X i ω = true ↔ i ∈ w := by rw [← e]; simp [heads, hi]
      cases b : X i ω <;> by_cases v : i ∈ w <;> simp_all [val]
    · intro h; ext i; by_cases hi : i ∈ range n
      · simp [heads, hi, h i hi, val]
      · simp [heads, hi, show i ∉ w from fun hw ↦ hi (sub hw)]
  have cell i : (bernoulliMeasure true false p).real {val i} =
      if i ∈ w then (p : ℝ) else (1 - (p : ℝ)) := by
    rw [bernoulliMeasure_real_apply p (measurableSet_singleton _)]
    by_cases h : i ∈ w <;> simp [val, h]
  rw [eq, measureReal_def, ind.measure_inter_preimage_eq_mul _
    (fun i _ ↦ measurableSet_singleton (val i)), ENNReal.toReal_prod]
  simp_rw [(law _).measure_preimage (measurableSet_singleton _).nullMeasurableSet,
    ← measureReal_def, cell]
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr sub, ← sdiff_eq_filter]
  simp [card_sdiff_of_subset sub]

private lemma heads_meas (X : ℕ → Ω → Bool) (hm : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (heads X n) := by
  let g (f : Fin n → Bool) := (range n).filter fun i ↦ if h : i < n then f ⟨i, h⟩ = true else False
  have e : heads X n = fun ω ↦ g (fun i ↦ X i ω) := by
    funext ω; ext i; by_cases h : i < n <;> simp [heads, g, h]
  rw [e]; exact (measurable_of_countable g).comp (.of_eval fun i : Fin n ↦ hm i)

private lemma event_mass (p : unitInterval) (X : ℕ → Ω → Bool) (ind : iIndepFun X μ)
    (law : ∀ i, MeasurePreserving (X i) μ (bernoulliMeasure true false p))
    {n : ℕ} {A : Finset (Finset ℕ)} (sub : A ⊆ (range n).powerset) :
    μ.real {ω | heads X n ω ∈ A} = mass n (count n A) p := by
  have := ind.isProbabilityMeasure
  have maps : (↑A : Set (Finset ℕ)).MapsTo Finset.card (range (n + 1)) := fun w hw ↦
    mem_range.mpr (Nat.lt_succ_of_le
      ((card_le_card (mem_powerset.mp (sub hw))).trans_eq (card_range n)))
  have hm := heads_meas X (fun i ↦ (law i).measurable) n
  rw [show {ω | heads X n ω ∈ A} = heads X n ⁻¹' (A : Set _) from rfl,
    ← sum_measureReal_preimage_singleton A (fun w _ ↦ hm (measurableSet_singleton w))]
  change (∑ w ∈ A, μ.real {ω | heads X n ω = w}) = _
  rw [sum_congr rfl (fun w hw ↦ word_law p X ind law (mem_powerset.mp (sub hw))),
    ← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl; intro k _
  have eq : A.filter (fun w ↦ w.card = k) = layer n k ∩ A := by
    ext w; simp only [mem_filter, mem_inter, mem_powersetCard]
    exact ⟨fun ⟨a, c⟩ ↦ ⟨⟨mem_powerset.mp (sub a), c⟩, a⟩,
      fun ⟨⟨_, c⟩, a⟩ ↦ ⟨a, c⟩⟩
  have e := sum_congr (s₁ := A.filter fun w ↦ w.card = k) rfl (fun w hw ↦
    congrArg (fun j ↦ (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j)) (mem_filter.mp hw).2)
  rw [e, eq]; simp [count, mul_assoc]

/-- **Exact two-sided decision probabilities.** Under iid Bernoulli trials with any bias
$p\in[0, 1]$, the lower envelope is the chance of acceptance, one minus the rejection
mass is the upper envelope, and their difference is exactly the probability of still
being undecided at the inspection.

Source: Nacu and Peres,
[§2, Proposition 3, pp. 4–5](https://arxiv.org/pdf/math/0309222v5#page=5),
for interior biases. Finite inspections also permit the two endpoints. -/
public theorem decision_probabilities (p : unitInterval) (X : ℕ → Ω → Bool) (ind : iIndepFun X μ)
    (law : ∀ i, MeasurePreserving (X i) μ (bernoulliMeasure true false p)) {n : ℕ}
    (t : Decision n) :
    μ.real {ω | heads X n ω ∈ t.yes} = mass n (count n t.yes) p ∧
    μ.real {ω | heads X n ω ∈ t.no} = mass n (count n t.no) p ∧
    μ.real {ω | heads X n ω ∉ t.yes ∧ heads X n ω ∉ t.no} =
      (1 - mass n (count n t.no) p) - mass n (count n t.yes) p := by
  have := ind.isProbabilityMeasure
  have yes := event_mass p X ind law t.yes_sub
  have no := event_mass p X ind law t.no_sub
  have hm := heads_meas X (fun i ↦ (law i).measurable) n
  let A := {ω | heads X n ω ∈ t.yes}
  let B := {ω | heads X n ω ∈ t.no}
  have ma : MeasurableSet A := hm t.yes.measurableSet
  have mb : MeasurableSet B := hm t.no.measurableSet
  have dis : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb ↦ disjoint_left.mp t.separate ha hb
  refine ⟨yes, no, ?_⟩; rw [← yes, ← no]
  change μ.real (Aᶜ ∩ Bᶜ) = (1 - μ.real B) - μ.real A
  rw [← Set.compl_union, probReal_compl_eq_one_sub (ma.union mb), measureReal_union dis mb]; ring

omit [MeasurableSpace Ω] in
private lemma prefix_heads {n m : ℕ} (mn : m ≤ n) (X : ℕ → Ω → Bool) (ω : Ω) :
    heads X n ω ∩ range m = heads X m ω := by
  ext i; simp only [heads, mem_inter, mem_filter, mem_range]; constructor
  · rintro ⟨⟨_, h⟩, i⟩; exact ⟨i, h⟩
  · rintro ⟨i, h⟩; exact ⟨⟨i.trans_le mn, h⟩, i⟩

/-- **Persistence across any two inspections.** Adjacent no-reversal constraints imply
that every decision persists across any number of inspections, including an arbitrary
jump in the number of tosses between successive inspections.

Source: Nacu and Peres,
[§2, Proposition 3(iv) and Remark B, pp. 4–6](https://arxiv.org/pdf/math/0309222v5#page=6). -/
public theorem extends_between (d : ℕ → ℕ) (hd : Monotone d) (T : (i : ℕ) → Decision (d i))
    {H : ℕ} (step : ∀ i < H, Extends (T i) (T (i + 1))) {i j : ℕ} (ij : i ≤ j) (jh : j ≤ H) :
    Extends (T i) (T j) := by
  induction j, ij using Nat.le_induction with
  | base => intro w hw; simp [inter_eq_left.mpr hw]
  | succ j ij ih =>
    have prior := ih (Nat.le_of_succ_le jh)
    intro w hw; let u := w ∩ range (d j)
    have q := prior u inter_subset_right
    have e : u ∩ range (d i) = w ∩ range (d i) := by
      rw [show u = w ∩ range (d j) from rfl, inter_assoc, inter_eq_right.mpr (range_mono (hd ij))]
    rw [e] at q; have h := step j jh w hw
    exact ⟨h.1 ∘ q.1, h.2 ∘ q.2⟩

/-- **Expected flips used by a capped inspection schedule.** Stop at the first acceptance
or rejection, or at the final inspection if still undecided. For independent tosses of
common bias $p$, nondecreasing depths, and decisions that persist along every prefix, the
expected cost is the first depth plus each later batch length times the probability that
the previous inspection was undecided. This formula does not require a terminal decision.

Source: deduced here from Nacu and Peres,
[§2, Proposition 3, pp. 4–5 and Remark B, p. 6](https://arxiv.org/pdf/math/0309222v5#page=5),
which identify the undecided probabilities with envelope gaps. -/
public theorem expected_capped_flips (d : ℕ → ℕ) (T : (i : ℕ) → Decision (d i)) (H : ℕ)
    (hd : Monotone d) (step : ∀ i < H, Extends (T i) (T (i + 1))) (p : unitInterval)
    (X : ℕ → Ω → Bool) (ind : iIndepFun X μ)
    (law : ∀ i, MeasurePreserving (X i) μ (bernoulliMeasure true false p)) :
    let U (i : ℕ) := {ω | heads X (d i) ω ∉ (T i).yes ∧ heads X (d i) ω ∉ (T i).no}
    (∫ ω, ((d 0 : ℝ) + ∑ i ∈ range H,
      (⋂ j ∈ range (i + 1), U j).indicator (fun _ ↦ ((d (i + 1) - d i : ℕ) : ℝ)) ω) ∂μ) =
      (d 0 : ℝ) + ∑ i ∈ range H, ((d (i + 1) - d i : ℕ) : ℝ) *
        ((1 - mass (d i) (count (d i) (T i).no) p) - mass (d i) (count (d i) (T i).yes) p) := by
  have := ind.isProbabilityMeasure
  dsimp only
  let U (i : ℕ) := {ω | heads X (d i) ω ∉ (T i).yes ∧ heads X (d i) ω ∉ (T i).no}
  let cost i : ℝ := (d (i + 1) - d i : ℕ)
  have before (i : ℕ) (ih : i ≤ H) : (⋂ j ∈ range (i + 1), U j) = U i := by
    ext ω; simp only [Set.mem_iInter]; constructor
    · intro h; exact h i (mem_range.mpr (Nat.lt_succ_self i))
    · intro h j hj; have le := Nat.le_of_lt_succ (mem_range.mp hj)
      have E := extends_between d hd T step le ih (heads X (d i) ω) (filter_subset ..)
      rw [prefix_heads (hd le)] at E; exact ⟨mt E.1 h.1, mt E.2 h.2⟩
  have changeSum (ω : Ω) := sum_congr (s₁ := range H) rfl (fun i hi ↦ congrArg
    (fun s : Set Ω ↦ s.indicator (fun _ ↦ cost i) ω) (before i (mem_range.mp hi).le))
  change (∫ ω, (d 0 : ℝ) + ∑ i ∈ range H,
    (⋂ j ∈ range (i + 1), U j).indicator (fun _ ↦ cost i) ω ∂μ) = _
  simp_rw [changeSum]
  have ms i : MeasurableSet (U i) := by
    have hm := heads_meas X (fun j ↦ (law j).measurable) (d i)
    exact (hm (T i).yes.measurableSet).compl.inter (hm (T i).no.measurableSet).compl
  have int i : Integrable ((U i).indicator (fun _ ↦ cost i)) μ :=
    (integrable_const _).indicator (ms i)
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun i _ ↦ int i)), integral_const,
    integral_finsetSum _ (fun i _ ↦ int i)]
  simp only [probReal_univ, one_smul]; congr 1; apply sum_congr rfl; intro i _
  rw [integral_indicator (ms i), setIntegral_const, smul_eq_mul, mul_comm]; congr 1
  exact (decision_probabilities p X ind law (T i)).2.2

end ProbabilityTheory.CoinEnvelopes
