/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BradleyTerryPlackettLuce
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import MathlibExt.Probability.ProbabilityMassFunction.ExpectationBind
import Mathlib.Tactic

/-!
# Noisy quicksort with Bradley–Terry comparisons

For a finite list of distinct items, noisy quicksort draws a pivot uniformly among the items to be
sorted, compares every other item with the pivot, puts the items that win before the pivot and the
others after it, and sorts both parts in the same way. Each item $y$ has a reward $r(x, y)$ for a
prompt $x$, and $y$ wins against the pivot $p$ with the Bradley–Terry probability
$e^{r(x,y)}/(e^{r(x,y)} + e^{r(x,p)})$ (`bradleyTerry`). Every other item is compared with the pivot
once, independently of all the rest; within a run no pair is compared twice, since two items are
compared only when one of them is the pivot, and the pivot leaves both parts. The law of this random
recursion is a probability mass function on lists (`PMF (List Y)`), defined by `sortWith` with a
bound on the depth of the recursion; the length of the list is enough as the bound
(`noisyQuicksort`), so the bound is no hypothesis.

For distinct items $i$ and $j$ of a list without repetitions, the output puts $i$ before $j$ with
the Bradley–Terry probability $e^{r(x,i)}/(e^{r(x,i)} + e^{r(x,j)})$. Every output is a permutation
of the list, and the mean position of an item $i$, with positions counted from $0$, is the sum over
the other items $j$ of the probability that $j$ comes before $i$. With equal rewards the output is
uniform over the $n!$ permutations of $n$ items. The Plackett–Luce law (`plackettLuce`) has the same
pairwise probabilities (`sum_plackettLuce_ranked_before_eq_bradleyTerry`), but noisy quicksort is
not the Plackett–Luce law: for the weights $3, 2, 1$ the order first, third, second has probability
$11/60$, and $1/6$ under the Plackett–Luce law.

* `perm_of_mem_support_partition`, `perm_of_mem_support`: the partition splits the list, and every
  output is a permutation of the list.
* `sum_before`: for two distinct items of a list without repetitions, the probability that one comes
  before the other is the Bradley–Terry probability.
* `sum_idxOf`: the mean positions.
* `apply_of_const`: equal rewards on a list of distinct items give the uniform law.
* `ne_plackettLuce`: the law is not the Plackett–Luce law.

**Reading.** For three items with rewards $\log 3$, $\log 2$ and $0$ (weights $3$, $2$, $1$), the
output puts the first item before the second with probability $3/5$, the first before the third
with probability $3/4$ and the second before the third with probability $2/3$. The mean positions
are $13/20$, $14/15$ and $17/12$.
-/

@[expose] public section

namespace Cslib.MachineLearning.NoisyQuicksort

open Finset
open scoped ENNReal

variable {X Y : Type*} [DecidableEq Y]

/-- The comparison of an item with the pivot: for a prompt $x$, rewards $r$, an item $y$ and a
pivot $p$, the law on true and false that gives true, meaning that $y$ is put before $p$, with the
Bradley–Terry probability $e^{r(x,y)}/(e^{r(x,y)} + e^{r(x,p)})$, and false with the complementary
probability $e^{r(x,p)}/(e^{r(x,y)} + e^{r(x,p)})$.

Source: in substance, N. Ailon, NIPS (2008). -/
noncomputable def comparison (r : X × Y → ℝ) (x : X) (y p : Y) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then bradleyTerry r x y p else bradleyTerry r x p y))
    (by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (bradleyTerry_pos r x y p).le (bradleyTerry_pos r x p y).le,
        bradleyTerry_add_bradleyTerry, ENNReal.ofReal_one])

/-- The partition of a list around a pivot $p$: every item of the list is compared with $p$ once,
independently, by the comparison above. The items put before $p$ form the first part and the
others the second, each part in the order of the list.

Source: in substance, N. Ailon, NIPS (2008). -/
noncomputable def partition (r : X × Y → ℝ) (x : X) (p : Y) : List Y → PMF (List Y × List Y)
  | [] => PMF.pure ([], [])
  | y :: ys => (comparison r x y p).bind fun b =>
      (partition r x p ys).map fun s => if b then (y :: s.1, s.2) else (s.1, y :: s.2)

/-- Noisy quicksort with the recursion depth bounded by $n$. With the bound $0$, or on the empty
list, the list is returned unchanged. Otherwise a pivot is drawn uniformly among the positions of
the list, the other items are partitioned around it, both parts are sorted with the bound $n - 1$,
and the output is the sorted first part, then the pivot, then the sorted second part. The law of the
output is a probability mass function on lists. A bound at least the length of the list is enough
for the recursion to sort the whole list.

Source: in substance, N. Ailon, NIPS (2008). -/
noncomputable def sortWith (r : X × Y → ℝ) (x : X) : ℕ → List Y → PMF (List Y)
  | 0, l => PMF.pure l
  | _ + 1, [] => PMF.pure []
  | n + 1, y :: ys => (PMF.uniformFintype (Fin (ys.length + 1))).bind fun k =>
      (partition r x ((y :: ys).get k) ((y :: ys).eraseIdx k)).bind fun s =>
        (sortWith r x n s.1).bind fun A =>
          (sortWith r x n s.2).map fun B => A ++ (y :: ys).get k :: B

/-- Noisy quicksort with Bradley–Terry comparisons: the sort above with the length of the list as
the bound on the recursion depth, which is enough. For a list of distinct items, every item is
compared once with the pivot of each part that it belongs to without being the pivot, and no pair is
compared twice.

Source: in substance, N. Ailon, NIPS (2008). -/
noncomputable def noisyQuicksort (r : X × Y → ℝ) (x : X) (l : List Y) : PMF (List Y) :=
  sortWith r x l.length l

/-! ### Means against a law -/

-- Two functions equal on the support have the same mean.
private theorem expectENN_congr {α : Type*} (P : PMF α) {G G' : α → ℝ≥0∞}
    (h : ∀ a ∈ P.support, G a = G' a) : P.expectENN G = P.expectENN G' :=
  le_antisymm (PMF.expectENN_mono fun a ha => (h a ha).le)
    (PMF.expectENN_mono fun a ha => (h a ha).symm.le)

-- A constant factor comes out of the mean.
private theorem expectENN_const_mul {α : Type*} (P : PMF α) (c : ℝ≥0∞) (G : α → ℝ≥0∞) :
    P.expectENN (fun a => c * G a) = c * P.expectENN G := by
  simp only [PMF.expectENN, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun a => by ring

omit [DecidableEq Y] in
-- The two values of a comparison.
private theorem comparison_apply (r : X × Y → ℝ) (x : X) (y p : Y) (b : Bool) :
    comparison r x y p b =
      ENNReal.ofReal (if b then bradleyTerry r x y p else bradleyTerry r x p y) := by
  simp [comparison]

/-! ### The partition -/

omit [DecidableEq Y] in
/-- **For every pivot $p$ and every list $l$, each outcome of the partition of $l$ around $p$
splits $l$: the first part followed by the second is a permutation of $l$.** This holds for all
rewards, the empty list included, and for lists with repeated items.

Source: derived here. -/
theorem perm_of_mem_support_partition (r : X × Y → ℝ) (x : X) (p : Y) :
    ∀ {l : List Y} {s : List Y × List Y}, s ∈ (partition r x p l).support → (s.1 ++ s.2).Perm l
  | [], s, hs => by
    simp only [partition, PMF.support_pure, Set.mem_singleton_iff] at hs
    subst hs
    rfl
  | y :: ys, s, hs => by
    simp only [partition, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hs
    obtain ⟨b, -, s', hs', rfl⟩ := hs
    have ih := perm_of_mem_support_partition r x p hs'
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact List.perm_middle.trans (ih.cons y)
    · simp only [↓reduceIte, List.cons_append]
      exact ih.cons y

omit [DecidableEq Y] in
-- After a partition of a list without repetitions, an item of the list is on exactly one side.
private theorem mem_snd_iff {r : X × Y → ℝ} {x : X} {p : Y} {l : List Y} (hl : l.Nodup)
    {s : List Y × List Y} (hs : s ∈ (partition r x p l).support) {y : Y} (hy : y ∈ l) :
    y ∈ s.2 ↔ y ∉ s.1 := by
  have hperm := perm_of_mem_support_partition r x p hs
  have hnd : (s.1 ++ s.2).Nodup := hperm.nodup_iff.2 hl
  have hmem : y ∈ s.1 ++ s.2 := hperm.mem_iff.2 hy
  rw [List.nodup_append] at hnd
  rw [List.mem_append] at hmem
  constructor
  · intro h2 h1
    exact hnd.2.2 y h1 y h2 rfl
  · intro h1
    exact hmem.resolve_left h1

-- The chance that the items of a set fall on prescribed sides is the product of their chances.
private theorem expectENN_partition_pattern (r : X × Y → ℝ) (x : X) (p : Y) (T : Y → Bool) :
    ∀ (l : List Y), l.Nodup → ∀ S : Finset Y, S ⊆ l.toFinset →
      (partition r x p l).expectENN (fun s => if ∀ y ∈ S, decide (y ∈ s.1) = T y then 1 else 0) =
        ∏ y ∈ S, comparison r x y p (T y)
  | [], _, S, hS => by
    have hS0 : S = ∅ := by simpa using hS
    subst hS0
    simp [partition, PMF.expectENN_pure]
  | y :: ys, hl, S, hS => by
    rw [List.nodup_cons] at hl
    simp only [partition, PMF.expectENN_bind, PMF.expectENN_map, Function.comp_def]
    have hmem : ∀ b : Bool, ∀ s' ∈ (partition r x p ys).support, ∀ z : Y,
        decide (z ∈ (if b then (y :: s'.1, s'.2) else (s'.1, y :: s'.2)).1) =
          if z = y then b else decide (z ∈ s'.1) := by
      intro b s' hs' z
      have hy : y ∉ s'.1 := fun h =>
        hl.1 ((perm_of_mem_support_partition r x p hs').subset (List.mem_append_left _ h))
      by_cases hz : z = y
      · subst hz
        cases b <;> simp [hy]
      · cases b <;> simp [hz]
    by_cases hyS : y ∈ S
    · have hS' : S.erase y ⊆ ys.toFinset := by
        intro z hz
        have hzy := Finset.ne_of_mem_erase hz
        have := hS (Finset.mem_of_mem_erase hz)
        simp only [List.mem_toFinset, List.mem_cons] at this ⊢
        exact this.resolve_left hzy
      have key : ∀ b : Bool, (partition r x p ys).expectENN (fun s' =>
          if ∀ z ∈ S, decide (z ∈ (if b then (y :: s'.1, s'.2) else (s'.1, y :: s'.2)).1) = T z
          then 1 else 0) = (if b = T y then 1 else 0) *
            ∏ z ∈ S.erase y, comparison r x z p (T z) := by
        intro b
        rw [← expectENN_partition_pattern r x p T ys hl.2 (S.erase y) hS', ← expectENN_const_mul]
        refine expectENN_congr _ fun s' hs' => ?_
        have hiff : (∀ z ∈ S, decide (z ∈ (if b then (y :: s'.1, s'.2) else
            (s'.1, y :: s'.2)).1) = T z) ↔
            (b = T y ∧ ∀ z ∈ S.erase y, decide (z ∈ s'.1) = T z) := by
          simp only [hmem b s' hs']
          constructor
          · intro h
            refine ⟨by simpa using h y hyS, fun z hz => ?_⟩
            have := h z (Finset.mem_of_mem_erase hz)
            rwa [ite_eq_right (Finset.ne_of_mem_erase hz)] at this
          · rintro ⟨hb, h⟩ z hz
            by_cases hzy : z = y
            · simp [hzy, hb]
            · rw [ite_eq_right hzy]
              exact h z (Finset.mem_erase.2 ⟨hzy, hz⟩)
        by_cases hc : b = T y ∧ ∀ z ∈ S.erase y, decide (z ∈ s'.1) = T z
        · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc.1, ite_eq_left hc.2, one_mul]
        · rw [ite_eq_right (fun h => hc (hiff.1 h))]
          by_cases hb : b = T y
          · rw [ite_eq_left hb, ite_eq_right (fun h => hc ⟨hb, h⟩), mul_zero]
          · rw [ite_eq_right hb, zero_mul]
      simp only [key, PMF.expectENN_eq_sum, Fintype.sum_bool, comparison_apply]
      rw [← Finset.mul_prod_erase S _ hyS]
      cases T y <;> simp
    · have hS' : S ⊆ ys.toFinset := by
        intro z hz
        have := hS hz
        simp only [List.mem_toFinset, List.mem_cons] at this ⊢
        exact this.resolve_left fun (h : z = y) => hyS (h ▸ hz)
      have key : ∀ b : Bool, (partition r x p ys).expectENN (fun s' =>
          if ∀ z ∈ S, decide (z ∈ (if b then (y :: s'.1, s'.2) else (s'.1, y :: s'.2)).1) = T z
          then 1 else 0) = ∏ z ∈ S, comparison r x z p (T z) := by
        intro b
        rw [← expectENN_partition_pattern r x p T ys hl.2 S hS']
        refine expectENN_congr _ fun s' hs' => ?_
        have hiff : (∀ z ∈ S, decide (z ∈ (if b then (y :: s'.1, s'.2) else
            (s'.1, y :: s'.2)).1) = T z) ↔ (∀ z ∈ S, decide (z ∈ s'.1) = T z) := by
          simp only [hmem b s' hs']
          refine forall₂_congr fun z hz => ?_
          rw [ite_eq_right fun (h : z = y) => hyS (h ▸ hz)]
        simp only [hiff]
      simp only [key]
      exact PMF.expectENN_const _ _

/-! ### The sort -/

omit [DecidableEq Y] in
-- Every output of the sort with any bound is a permutation of its input.
private theorem perm_of_mem_support_sortWith (r : X × Y → ℝ) (x : X) :
    ∀ (n : ℕ) {l o : List Y}, o ∈ (sortWith r x n l).support → o.Perm l
  | 0, l, o, ho => by
    simp only [sortWith, PMF.support_pure, Set.mem_singleton_iff] at ho
    rw [ho]
  | n + 1, [], o, ho => by
    simp only [sortWith, PMF.support_pure, Set.mem_singleton_iff] at ho
    rw [ho]
  | n + 1, y :: ys, o, ho => by
    simp only [sortWith, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ho
    obtain ⟨k, -, s, hs, A, hA, B, hB, rfl⟩ := ho
    have hpart := perm_of_mem_support_partition r x _ hs
    have h1 := perm_of_mem_support_sortWith r x n hA
    have h2 := perm_of_mem_support_sortWith r x n hB
    refine (List.perm_middle.trans ((h1.append h2).cons _)).trans ?_
    exact ((hpart.cons _).trans (List.getElem_cons_eraseIdx_perm k.2))

omit [DecidableEq Y] in
/-- **For every list $l$ and all rewards, every output of noisy quicksort on $l$ is a permutation of
$l$**, the empty list and lists with repeated items included.

Source: derived here. -/
theorem perm_of_mem_support (r : X × Y → ℝ) (x : X) {l o : List Y}
    (ho : o ∈ (noisyQuicksort r x l).support) : o.Perm l :=
  perm_of_mem_support_sortWith r x l.length ho

-- The indicator that `i` comes before `j` in a list.
private noncomputable def bef (i j : Y) (o : List Y) : ℝ≥0∞ :=
  if o.idxOf i < o.idxOf j then 1 else 0

-- Positions in a list `A ++ p :: B`.
private theorem idxOf_mid_left {A B : List Y} {p z : Y} (hz : z ∈ A) :
    (A ++ p :: B).idxOf z = A.idxOf z :=
  List.idxOf_append_of_mem hz

-- An item of `A` comes before the pivot in `A ++ p :: B`.
private theorem idxOf_mid_left_lt {A B : List Y} {p z : Y} (hz : z ∈ A) :
    (A ++ p :: B).idxOf z < A.length := by
  rw [idxOf_mid_left hz]
  exact List.idxOf_lt_length_of_mem hz

-- The position of the pivot in `A ++ p :: B`.
private theorem idxOf_mid_pivot {A B : List Y} {p : Y} (hp : p ∉ A) :
    (A ++ p :: B).idxOf p = A.length := by
  rw [List.idxOf_append_of_notMem hp, List.idxOf_cons_eq _ rfl, add_zero]

-- The position of an item of `B` in `A ++ p :: B`.
private theorem idxOf_mid_right {A B : List Y} {p z : Y} (hzA : z ∉ A) (hzp : z ≠ p) :
    (A ++ p :: B).idxOf z = A.length + 1 + B.idxOf z := by
  rw [List.idxOf_append_of_notMem hzA, List.idxOf_cons_ne _ (Ne.symm hzp)]
  omega

-- The real identity behind the marginal: with the pivot `p` apart from `i` and `j`.
omit [DecidableEq Y] in
private theorem bt_identity (r : X × Y → ℝ) (x : X) (i j p : Y) :
    bradleyTerry r x i j * (bradleyTerry r x i p * bradleyTerry r x j p +
        bradleyTerry r x p i * bradleyTerry r x p j) +
      bradleyTerry r x i p * bradleyTerry r x p j = bradleyTerry r x i j := by
  simp only [bradleyTerry]
  have hi := Real.exp_pos (r (x, i))
  have hj := Real.exp_pos (r (x, j))
  have hp := Real.exp_pos (r (x, p))
  field_simp
  ring

-- The probability that `i` comes before `j` is the Bradley–Terry preference, for a bound at
-- least the length of the list.
private theorem expectENN_sortWith_bef (r : X × Y → ℝ) (x : X) {i j : Y} (hij : i ≠ j) :
    ∀ (n : ℕ) (l : List Y), l.length ≤ n → l.Nodup → i ∈ l → j ∈ l →
      (sortWith r x n l).expectENN (bef i j) = ENNReal.ofReal (bradleyTerry r x i j)
  | 0, l, hn, _, hi, _ => by
    rw [Nat.le_zero, List.length_eq_zero_iff] at hn
    subst hn
    simp at hi
  | n + 1, [], _, _, hi, _ => by simp at hi
  | n + 1, y :: ys, hn, hl, hi, hj => by
    simp only [sortWith, PMF.expectENN_bind, PMF.expectENN_map, Function.comp_def]
    have hstep : ∀ k : Fin (ys.length + 1),
        (partition r x ((y :: ys).get k) ((y :: ys).eraseIdx k)).expectENN (fun s =>
          (sortWith r x n s.1).expectENN fun A => (sortWith r x n s.2).expectENN fun B =>
            bef i j (A ++ (y :: ys).get k :: B)) = ENNReal.ofReal (bradleyTerry r x i j) := by
      intro k
      set p := (y :: ys).get k with hp
      set rest := (y :: ys).eraseIdx k with hrest
      have hperm : (p :: rest).Perm (y :: ys) := List.getElem_cons_eraseIdx_perm k.2
      have hnd : (p :: rest).Nodup := hperm.nodup_iff.2 hl
      have hpr : p ∉ rest := (List.nodup_cons.1 hnd).1
      have hrnd : rest.Nodup := (List.nodup_cons.1 hnd).2
      have hlen : rest.length ≤ n := by
        have := hperm.length_eq
        simp only [List.length_cons] at this hn
        omega
      have hmemr : ∀ z, z ∈ y :: ys → z ≠ p → z ∈ rest := fun z hz hzp =>
        (List.mem_cons.1 (hperm.mem_iff.2 hz)).resolve_left hzp
      -- the value of the inner means for each outcome of the partition
      have hinner : ∀ s ∈ (partition r x p rest).support,
          ((sortWith r x n s.1).expectENN fun A =>
            (sortWith r x n s.2).expectENN fun B => bef i j (A ++ p :: B)) =
            (if i ∈ s.1 ∧ j ∈ s.1 then ENNReal.ofReal (bradleyTerry r x i j) else 0) +
            (if i ∈ s.2 ∧ j ∈ s.2 then ENNReal.ofReal (bradleyTerry r x i j) else 0) +
            (if (i ∈ s.1 ∨ i = p) ∧ (j ∈ s.2 ∨ j = p) then 1 else 0) := by
        intro s hs
        have hsp := perm_of_mem_support_partition r x p hs
        have hsnd : (s.1 ++ s.2).Nodup := hsp.nodup_iff.2 hrnd
        have hdisj : ∀ z, z ∈ s.1 → z ∉ s.2 := fun z h1 h2 =>
          (List.nodup_append.1 hsnd).2.2 z h1 z h2 rfl
        have hp1 : p ∉ s.1 := fun h => hpr (hsp.subset (List.mem_append_left _ h))
        have hp2 : p ∉ s.2 := fun h => hpr (hsp.subset (List.mem_append_right _ h))
        have hl1 : s.1.length ≤ n := by
          have := hsp.length_eq
          simp only [List.length_append] at this
          omega
        have hl2 : s.2.length ≤ n := by
          have := hsp.length_eq
          simp only [List.length_append] at this
          omega
        have hnd1 : s.1.Nodup := (List.nodup_append.1 hsnd).1
        have hnd2 : s.2.Nodup := (List.nodup_append.1 hsnd).2.1
        -- every item of the list other than the pivot is on one side
        have hside : ∀ z, z ∈ y :: ys → z ≠ p → (z ∈ s.1 ∨ z ∈ s.2) := fun z hz hzp =>
          List.mem_append.1 (hsp.mem_iff.2 (hmemr z hz hzp))
        by_cases h11 : i ∈ s.1 ∧ j ∈ s.1
        · have hv : ∀ A ∈ (sortWith r x n s.1).support,
              ((sortWith r x n s.2).expectENN fun B => bef i j (A ++ p :: B)) = bef i j A := by
            intro A hA
            have hAp := perm_of_mem_support_sortWith r x n hA
            have hiA : i ∈ A := hAp.mem_iff.2 h11.1
            have hjA : j ∈ A := hAp.mem_iff.2 h11.2
            have : ∀ B : List Y, bef i j (A ++ p :: B) = bef i j A := fun B => by
              simp only [bef, idxOf_mid_left hiA, idxOf_mid_left hjA]
            simp only [this]
            exact PMF.expectENN_const _ _
          rw [expectENN_congr _ hv, expectENN_sortWith_bef r x hij n s.1 hl1 hnd1 h11.1 h11.2]
          have h2 : ¬ (i ∈ s.2 ∧ j ∈ s.2) := fun h => hdisj i h11.1 h.1
          have h3 : ¬ ((i ∈ s.1 ∨ i = p) ∧ (j ∈ s.2 ∨ j = p)) := by
            rintro ⟨-, hj2 | rfl⟩
            · exact hdisj j h11.2 hj2
            · exact hp1 h11.2
          rw [ite_eq_left h11, ite_eq_right h2, ite_eq_right h3, add_zero, add_zero]
        by_cases h22 : i ∈ s.2 ∧ j ∈ s.2
        · have hiA : ∀ A ∈ (sortWith r x n s.1).support, i ∉ A ∧ j ∉ A := fun A hA =>
            ⟨fun h => hdisj i ((perm_of_mem_support_sortWith r x n hA).mem_iff.1 h) h22.1,
              fun h => hdisj j ((perm_of_mem_support_sortWith r x n hA).mem_iff.1 h) h22.2⟩
          have hip : i ≠ p := fun h => hp2 (h ▸ h22.1)
          have hjp : j ≠ p := fun h => hp2 (h ▸ h22.2)
          have hv : ∀ A ∈ (sortWith r x n s.1).support,
              ((sortWith r x n s.2).expectENN fun B => bef i j (A ++ p :: B)) =
                ENNReal.ofReal (bradleyTerry r x i j) := by
            intro A hA
            have : ∀ B : List Y, bef i j (A ++ p :: B) = bef i j B := fun B => by
              simp only [bef, idxOf_mid_right (hiA A hA).1 hip, idxOf_mid_right (hiA A hA).2 hjp]
              simp only [add_lt_add_iff_left]
            simp only [this]
            exact expectENN_sortWith_bef r x hij n s.2 hl2 hnd2 h22.1 h22.2
          rw [expectENN_congr _ hv, PMF.expectENN_const]
          have h3 : ¬ ((i ∈ s.1 ∨ i = p) ∧ (j ∈ s.2 ∨ j = p)) := by
            rintro ⟨hi1 | rfl, -⟩
            · exact hdisj i hi1 h22.1
            · exact hip rfl
          rw [ite_eq_right h11, ite_eq_left h22, ite_eq_right h3, zero_add, add_zero]
        -- the two items are on different sides, or one of them is the pivot
        have hval : ∀ A ∈ (sortWith r x n s.1).support, ∀ B ∈ (sortWith r x n s.2).support,
            bef i j (A ++ p :: B) =
              if (i ∈ s.1 ∨ i = p) ∧ (j ∈ s.2 ∨ j = p) then 1 else 0 := by
          intro A hA B hB
          have hAp := perm_of_mem_support_sortWith r x n hA
          have hBp := perm_of_mem_support_sortWith r x n hB
          have hpA : p ∉ A := fun h => hp1 (hAp.mem_iff.1 h)
          have hi' : i = p ∨ i ∈ s.1 ∨ i ∈ s.2 := by
            by_cases hip : i = p
            · exact Or.inl hip
            · exact Or.inr (hside i hi hip)
          have hj' : j = p ∨ j ∈ s.1 ∨ j ∈ s.2 := by
            by_cases hjp : j = p
            · exact Or.inl hjp
            · exact Or.inr (hside j hj hjp)
          have hi1n : i ∈ s.1 → i ∉ A → False := fun h1 h => h (hAp.mem_iff.2 h1)
          have hj1n : j ∈ s.1 → j ∉ A → False := fun h1 h => h (hAp.mem_iff.2 h1)
          have hi2A : i ∈ s.2 → i ∉ A := fun h2 h => hdisj i (hAp.mem_iff.1 h) h2
          have hj2A : j ∈ s.2 → j ∉ A := fun h2 h => hdisj j (hAp.mem_iff.1 h) h2
          have hi2p : i ∈ s.2 → i ≠ p := fun h2 h => hp2 (h ▸ h2)
          have hj2p : j ∈ s.2 → j ≠ p := fun h2 h => hp2 (h ▸ h2)
          have hi2n : i ∈ s.2 → i ∉ s.1 := fun h2 h1 => hdisj i h1 h2
          have hj2n : j ∈ s.2 → j ∉ s.1 := fun h2 h1 => hdisj j h1 h2
          simp only [bef]
          rcases hi' with hip | hi1 | hi2 <;> rcases hj' with hjp | hj1 | hj2
          · exact absurd (hip.trans hjp.symm) hij
          · have hjA : j ∈ A := hAp.mem_iff.2 hj1
            have h := idxOf_mid_left_lt (B := B) (p := p) hjA
            rw [hip, idxOf_mid_pivot hpA, ite_eq_right (by omega)]
            have hjp : j ≠ p := fun h => hij (hip.trans h.symm)
            rw [ite_eq_right]
            rintro ⟨-, h2 | h2⟩
            · exact hdisj j hj1 h2
            · exact hjp h2
          · rw [hip, idxOf_mid_pivot hpA, idxOf_mid_right (hj2A hj2) (hj2p hj2),
              ite_eq_left (by omega), ite_eq_left ⟨Or.inr rfl, Or.inl hj2⟩]
          · have hiA : i ∈ A := hAp.mem_iff.2 hi1
            have h := idxOf_mid_left_lt (B := B) (p := p) hiA
            rw [hjp, idxOf_mid_pivot hpA, ite_eq_left h, ite_eq_left ⟨Or.inl hi1, Or.inr rfl⟩]
          · exact absurd ⟨hi1, hj1⟩ h11
          · have hiA : i ∈ A := hAp.mem_iff.2 hi1
            have h := idxOf_mid_left_lt (B := B) (p := p) hiA
            rw [idxOf_mid_right (hj2A hj2) (hj2p hj2), ite_eq_left (by omega),
              ite_eq_left ⟨Or.inl hi1, Or.inl hj2⟩]
          · rw [hjp, idxOf_mid_right (hi2A hi2) (hi2p hi2), idxOf_mid_pivot hpA,
              ite_eq_right (by omega), ite_eq_right]
            rintro ⟨h1 | h1, -⟩
            · exact hi2n hi2 h1
            · exact hi2p hi2 h1
          · have hjA : j ∈ A := hAp.mem_iff.2 hj1
            have h := idxOf_mid_left_lt (B := B) (p := p) hjA
            rw [idxOf_mid_right (hi2A hi2) (hi2p hi2), ite_eq_right (by omega), ite_eq_right]
            rintro ⟨h1 | h1, -⟩
            · exact hi2n hi2 h1
            · exact hi2p hi2 h1
          · exact absurd ⟨hi2, hj2⟩ h22
        rw [expectENN_congr _ fun A hA => expectENN_congr _ fun B hB => hval A hA B hB,
          PMF.expectENN_const, PMF.expectENN_const]
        rw [ite_eq_right h11, ite_eq_right h22, zero_add, zero_add]
      have hadd : ∀ f g : List Y × List Y → ℝ≥0∞,
          (partition r x p rest).expectENN (fun s => f s + g s) =
            (partition r x p rest).expectENN f + (partition r x p rest).expectENN g :=
        fun f g => PMF.expectENN_add _ f g
      rw [expectENN_congr _ hinner, hadd, hadd]
      have hcomp : ∀ z b, comparison r x z p b =
          ENNReal.ofReal (if b then bradleyTerry r x z p else bradleyTerry r x p z) :=
        fun z b => comparison_apply r x z p b
      -- a pattern for one item
      have pat1 : ∀ z ∈ rest, ∀ b : Bool, (partition r x p rest).expectENN
          (fun s => if decide (z ∈ s.1) = b then 1 else 0) = comparison r x z p b := by
        intro z hz b
        have h := expectENN_partition_pattern r x p (fun _ => b) rest hrnd {z}
          (by simpa using hz)
        rw [Finset.prod_singleton] at h
        rw [← h]
        refine expectENN_congr _ fun s _ => ?_
        simp only [Finset.mem_singleton, forall_eq]
      -- a pattern for two items
      have pat2 : i ∈ rest → j ∈ rest → ∀ bi bj : Bool, (partition r x p rest).expectENN
          (fun s => if decide (i ∈ s.1) = bi ∧ decide (j ∈ s.1) = bj then 1 else 0) =
            comparison r x i p bi * comparison r x j p bj := by
        intro hir hjr bi bj
        have h := expectENN_partition_pattern r x p (fun z => if z = i then bi else bj) rest hrnd
          {i, j} (by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> simpa)
        rw [Finset.prod_pair hij, ite_eq_left rfl, ite_eq_right (Ne.symm hij)] at h
        rw [← h]
        refine expectENN_congr _ fun s _ => ?_
        simp [Ne.symm hij]
      by_cases hip : i = p
      · have hjp : j ≠ p := fun h => hij (hip.trans h.symm)
        have hjr := hmemr j hj hjp
        have h1 : ∀ s ∈ (partition r x p rest).support, (if i ∈ s.1 ∧ j ∈ s.1 then
            ENNReal.ofReal (bradleyTerry r x i j) else 0) = 0 := fun s hs => by
          have hsp := perm_of_mem_support_partition r x p hs
          refine ite_eq_right fun h => hpr ?_
          rw [← hip]
          exact hsp.subset (List.mem_append_left _ h.1)
        have h2 : ∀ s ∈ (partition r x p rest).support, (if i ∈ s.2 ∧ j ∈ s.2 then
            ENNReal.ofReal (bradleyTerry r x i j) else 0) = 0 := fun s hs => by
          have hsp := perm_of_mem_support_partition r x p hs
          refine ite_eq_right fun h => hpr ?_
          rw [← hip]
          exact hsp.subset (List.mem_append_right _ h.1)
        have h3 : ∀ s ∈ (partition r x p rest).support,
            (if (i ∈ s.1 ∨ i = p) ∧ (j ∈ s.2 ∨ j = p) then (1 : ℝ≥0∞) else 0) =
              if decide (j ∈ s.1) = false then 1 else 0 := fun s hs => by
          have := mem_snd_iff hrnd hs hjr
          by_cases hj1 : j ∈ s.1
          · rw [ite_eq_right, ite_eq_right] <;> simp_all
          · rw [ite_eq_left, ite_eq_left] <;> simp_all
        rw [expectENN_congr _ h1, expectENN_congr _ h2, expectENN_congr _ h3, PMF.expectENN_const,
          zero_add, zero_add]
        erw [pat1 j hjr false]
        rw [hcomp, hip]
        simp
      by_cases hjp : j = p
      · have hir := hmemr i hi hip
        have h1 : ∀ s ∈ (partition r x p rest).support, (if i ∈ s.1 ∧ j ∈ s.1 then
            ENNReal.ofReal (bradleyTerry r x i j) else 0) = 0 := fun s hs => by
          have hsp := perm_of_mem_support_partition r x p hs
          refine ite_eq_right fun h => hpr ?_
          rw [← hjp]
          exact hsp.subset (List.mem_append_left _ h.2)
        have h2 : ∀ s ∈ (partition r x p rest).support, (if i ∈ s.2 ∧ j ∈ s.2 then
            ENNReal.ofReal (bradleyTerry r x i j) else 0) = 0 := fun s hs => by
          have hsp := perm_of_mem_support_partition r x p hs
          refine ite_eq_right fun h => hpr ?_
          rw [← hjp]
          exact hsp.subset (List.mem_append_right _ h.2)
        have h3 : ∀ s ∈ (partition r x p rest).support,
            (if (i ∈ s.1 ∨ i = p) ∧ (j ∈ s.2 ∨ j = p) then (1 : ℝ≥0∞) else 0) =
              if decide (i ∈ s.1) = true then 1 else 0 := fun s hs => by
          by_cases hi1 : i ∈ s.1
          · rw [ite_eq_left, ite_eq_left] <;> simp_all
          · rw [ite_eq_right, ite_eq_right] <;> simp_all
        rw [expectENN_congr _ h1, expectENN_congr _ h2, expectENN_congr _ h3, PMF.expectENN_const,
          zero_add, zero_add]
        erw [pat1 i hir true]
        rw [hcomp, hjp]
        simp
      have hir := hmemr i hi hip
      have hjr := hmemr j hj hjp
      have h1 : ∀ s ∈ (partition r x p rest).support, (if i ∈ s.1 ∧ j ∈ s.1 then
          ENNReal.ofReal (bradleyTerry r x i j) else 0) = ENNReal.ofReal (bradleyTerry r x i j) *
            if decide (i ∈ s.1) = true ∧ decide (j ∈ s.1) = true then 1 else 0 := fun s _ => by
        by_cases h : i ∈ s.1 ∧ j ∈ s.1 <;> simp [h]
      have h2 : ∀ s ∈ (partition r x p rest).support, (if i ∈ s.2 ∧ j ∈ s.2 then
          ENNReal.ofReal (bradleyTerry r x i j) else 0) = ENNReal.ofReal (bradleyTerry r x i j) *
            if decide (i ∈ s.1) = false ∧ decide (j ∈ s.1) = false then 1 else 0 :=
        fun s hs => by
          simp only [mem_snd_iff hrnd hs hir, mem_snd_iff hrnd hs hjr]
          by_cases h : i ∉ s.1 ∧ j ∉ s.1 <;> simp [h]
      have h3 : ∀ s ∈ (partition r x p rest).support,
          (if (i ∈ s.1 ∨ i = p) ∧ (j ∈ s.2 ∨ j = p) then (1 : ℝ≥0∞) else 0) =
            if decide (i ∈ s.1) = true ∧ decide (j ∈ s.1) = false then 1 else 0 :=
        fun s hs => by
          simp only [mem_snd_iff hrnd hs hjr, hip, hjp, or_false, decide_eq_true_eq,
            decide_eq_false_iff_not]
      rw [expectENN_congr _ h1, expectENN_congr _ h2, expectENN_congr _ h3, expectENN_const_mul,
        expectENN_const_mul]
      erw [pat2 hir hjr true true, pat2 hir hjr false false, pat2 hir hjr true false]
      simp only [hcomp, ↓reduceIte, Bool.false_eq_true]
      have hb := fun a b : Y => (bradleyTerry_pos r x a b).le
      conv_rhs => rw [← bt_identity r x i j p]
      rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg (hb i j) (add_nonneg
          (mul_nonneg (hb i p) (hb j p)) (mul_nonneg (hb p i) (hb p j)))) (le_refl 0) |>.trans
          (le_of_eq (add_zero _)) |> fun _ => mul_nonneg (hb i j) (add_nonneg
          (mul_nonneg (hb i p) (hb j p)) (mul_nonneg (hb p i) (hb p j))))
          (mul_nonneg (hb i p) (hb p j)),
        ENNReal.ofReal_mul (hb i j), ENNReal.ofReal_add (mul_nonneg (hb i p) (hb j p))
          (mul_nonneg (hb p i) (hb p j)), ENNReal.ofReal_mul (hb i p), ENNReal.ofReal_mul (hb p i),
        ENNReal.ofReal_mul (hb i p)]
      ring
    refine (expectENN_congr _ fun k _ => hstep k).trans (PMF.expectENN_const _ _)

-- A mean against the law of the sort is a finite sum over the permutations of the input.
private theorem expectENN_eq_sum_perms (r : X × Y → ℝ) (x : X) (l : List Y) (G : List Y → ℝ≥0∞) :
    (noisyQuicksort r x l).expectENN G =
      ∑ o ∈ l.permutations.toFinset, noisyQuicksort r x l o * G o := by
  refine PMF.expectENN_eq_sum_of_finite_support _ _ (fun o ho => ?_) G
  by_contra h
  exact ho (List.mem_toFinset.2 (List.mem_permutations.2
    (perm_of_mem_support r x ((PMF.mem_support_iff _ _).2 h))))

-- In a list without repetitions, the position of an item is the number of items before it.
private theorem idxOf_eq_card : ∀ {o : List Y}, o.Nodup → ∀ {i : Y}, i ∈ o →
    o.idxOf i = (o.toFinset.filter fun j => o.idxOf j < o.idxOf i).card
  | [], _, i, hi => absurd hi List.not_mem_nil
  | a :: o, hnd, i, hi => by
    rw [List.nodup_cons] at hnd
    by_cases hia : a = i
    · subst hia
      rw [List.idxOf_cons_self]
      simp
    · have hio : i ∈ o := (List.mem_cons.1 hi).resolve_left (Ne.symm hia)
      rw [List.idxOf_cons_ne _ hia, List.toFinset_cons, Finset.filter_insert,
        List.idxOf_cons_self, ite_eq_left (Nat.succ_pos _), Finset.card_insert_of_notMem
          (fun h => hnd.1 (List.mem_toFinset.1 (Finset.mem_of_mem_filter _ h)))]
      conv_lhs => rw [idxOf_eq_card hnd.2 hio]
      congr 2
      refine Finset.filter_congr fun j hj => ?_
      have hja : a ≠ j := fun h => hnd.1 (h ▸ List.mem_toFinset.1 hj)
      rw [List.idxOf_cons_ne _ hja]
      omega

/-- **For a finite list of distinct items, a pivot uniform among the items to be sorted, independent
comparisons with the pivot and no comparison repeated, noisy quicksort puts the item $i$ before the
item $j$ with the Bradley–Terry probability $e^{r(x,i)}/(e^{r(x,i)} + e^{r(x,j)})$, for all
distinct items $i$ and $j$ of the list.** Here the probability that $i$ comes before $j$ is the sum
of the probabilities of the orders of the list in which the position of $i$ is less than that of
$j$. The Plackett–Luce law has the same pairwise probabilities.

Source: in substance, N. Ailon, NIPS (2008). -/
theorem sum_before (r : X × Y → ℝ) (x : X) {l : List Y} (hl : l.Nodup) {i j : Y} (hi : i ∈ l)
    (hj : j ∈ l) (hij : i ≠ j) :
    ∑ o ∈ l.permutations.toFinset with o.idxOf i < o.idxOf j,
      (noisyQuicksort r x l o).toReal = bradleyTerry r x i j := by
  have h := expectENN_sortWith_bef r x hij l.length l le_rfl hl hi hj
  rw [← noisyQuicksort, expectENN_eq_sum_perms] at h
  rw [Finset.sum_filter, ← ENNReal.toReal_ofReal (bradleyTerry_pos r x i j).le, ← h,
    ENNReal.toReal_sum fun o _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by
      unfold bef
      split_ifs <;> simp)]
  refine Finset.sum_congr rfl fun o _ => ?_
  unfold bef
  split_ifs <;> simp

/-- **For a finite list of distinct items and every item $i$ of the list, the mean position of $i$
in the output of noisy quicksort, with positions counted from $0$, is
$\sum_{j \ne i} e^{r(x,j)}/(e^{r(x,j)} + e^{r(x,i)})$, the sum over the other items $j$ of the
list.** Each term is the probability that $j$ comes before $i$. For a list of one item the mean
position is $0$.

Source: derived here. -/
theorem sum_idxOf (r : X × Y → ℝ) (x : X) {l : List Y} (hl : l.Nodup) {i : Y} (hi : i ∈ l) :
    ∑ o ∈ l.permutations.toFinset, (noisyQuicksort r x l o).toReal * o.idxOf i =
      ∑ j ∈ l.toFinset.erase i, bradleyTerry r x j i := by
  have hpos : ∀ o ∈ l.permutations.toFinset, (o.idxOf i : ℝ) =
      ∑ j ∈ l.toFinset.erase i, if o.idxOf j < o.idxOf i then 1 else 0 := by
    intro o ho
    have hop : o.Perm l := List.mem_permutations.1 (List.mem_toFinset.1 ho)
    have hio : i ∈ o := hop.mem_iff.2 hi
    conv_lhs => rw [idxOf_eq_card (hop.nodup_iff.2 hl) hio]
    rw [Finset.sum_boole, List.toFinset_eq_of_perm _ _ hop]
    congr 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hj, hlt⟩
      exact ⟨⟨fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, hj⟩, hlt⟩
    · rintro ⟨⟨-, hj⟩, hlt⟩
      exact ⟨hj, hlt⟩
  calc ∑ o ∈ l.permutations.toFinset, (noisyQuicksort r x l o).toReal * o.idxOf i
      = ∑ o ∈ l.permutations.toFinset, ∑ j ∈ l.toFinset.erase i,
          (noisyQuicksort r x l o).toReal * if o.idxOf j < o.idxOf i then 1 else 0 :=
        Finset.sum_congr rfl fun o ho => by rw [hpos o ho, Finset.mul_sum]
    _ = ∑ j ∈ l.toFinset.erase i, ∑ o ∈ l.permutations.toFinset with o.idxOf j < o.idxOf i,
          (noisyQuicksort r x l o).toReal := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun o _ => ?_
        split_ifs <;> simp
    _ = ∑ j ∈ l.toFinset.erase i, bradleyTerry r x j i := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        exact sum_before r x hl (List.mem_toFinset.1 (Finset.mem_of_mem_erase hj)) hi hji

-- The value of a law at a point is the mean of the indicator of that point.
private theorem expectENN_eq_apply' {α : Type*} (P : PMF α) (b : α) [DecidableEq α] (K : ℝ≥0∞) :
    P.expectENN (fun a => if a = b then K else 0) = P b * K := by
  simp only [PMF.expectENN, mul_ite, mul_zero]
  rw [tsum_eq_single b fun a ha => ite_eq_right ha]
  exact ite_eq_left rfl

-- The value of a law at a point, as a mean.
private theorem expectENN_eq_apply {α : Type*} (P : PMF α) (b : α) [DecidableEq α] :
    P.expectENN (fun a => if a = b then 1 else 0) = P b := by
  rw [expectENN_eq_apply', mul_one]

-- A list `A ++ p :: B` with `p ∉ A` is `o` exactly when `A` and `B` are the parts of `o` before
-- and after its first `p`.
private theorem append_cons_eq_iff {A B o : List Y} {p : Y} (hp : p ∉ A) :
    A ++ p :: B = o ↔ p ∈ o ∧ A = o.take (o.idxOf p) ∧ B = o.drop (o.idxOf p + 1) := by
  constructor
  · rintro rfl
    rw [idxOf_mid_pivot hp]
    refine ⟨by simp, by simp, ?_⟩
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show A.length + 1 - A.length = 1 by omega]
    rfl
  · rintro ⟨hpo, hA, hB⟩
    rw [hA, hB]
    have hlt : o.idxOf p < o.length := List.idxOf_lt_length_of_mem hpo
    conv_rhs => rw [← List.take_append_drop (o.idxOf p) o]
    congr 1
    rw [List.drop_eq_getElem_cons hlt, List.getElem_idxOf hlt]

-- Outside the permutations of its input the sort puts no weight.
omit [DecidableEq Y] in
private theorem sortWith_apply_eq_zero (r : X × Y → ℝ) (x : X) (n : ℕ) {l o : List Y}
    (h : ¬ o.Perm l) : sortWith r x n l o = 0 := by
  by_contra h'
  exact h (perm_of_mem_support_sortWith r x n ((PMF.mem_support_iff _ _).2 h'))

omit [DecidableEq Y] in
-- A list with at most one item is sorted with probability one.
private theorem sortWith_apply_self_of_length_le_one (r : X × Y → ℝ) (x : X) (n : ℕ) {l : List Y}
    (hl : l.length ≤ 1) : sortWith r x n l l = 1 := by
  classical
  rw [← expectENN_eq_apply]
  refine (expectENN_congr _ (G' := fun _ => 1) fun o ho => ?_).trans (PMF.expectENN_const _ _)
  have hp := perm_of_mem_support_sortWith r x n ho
  have : o = l := by
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact List.Perm.nil_eq hp.symm |>.symm
    · exact List.perm_singleton.1 hp
    · simp at hl
  rw [ite_eq_left this]

-- The probability of an output after one more call: the pivot, the partition and the two sorts.
private theorem sortWith_succ_apply (r : X × Y → ℝ) (x : X) (n : ℕ) {y : Y} {ys : List Y}
    (hl : (y :: ys).Nodup) (o : List Y) :
    sortWith r x (n + 1) (y :: ys) o = ∑ k : Fin (ys.length + 1),
      ((ys.length + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        (partition r x ((y :: ys).get k) ((y :: ys).eraseIdx k)).expectENN
        (fun s => if (y :: ys).get k ∈ o then
          sortWith r x n s.1 (o.take (o.idxOf ((y :: ys).get k))) *
            sortWith r x n s.2 (o.drop (o.idxOf ((y :: ys).get k) + 1)) else 0) := by
  rw [← expectENN_eq_apply]
  simp only [sortWith, PMF.expectENN_bind, PMF.expectENN_map, Function.comp_def]
  rw [PMF.expectENN_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PMF.uniformFintype_apply, Fintype.card_fin]
  congr 1
  refine expectENN_congr _ fun s hs => ?_
  set p := (y :: ys).get k
  have hperm : (p :: (y :: ys).eraseIdx k).Perm (y :: ys) := List.getElem_cons_eraseIdx_perm k.2
  have hpr : p ∉ (y :: ys).eraseIdx k := (List.nodup_cons.1 (hperm.nodup_iff.2 hl)).1
  have hp1 : p ∉ s.1 := fun h =>
    hpr ((perm_of_mem_support_partition r x p hs).subset (List.mem_append_left _ h))
  have hA : ∀ A ∈ (sortWith r x n s.1).support,
      ((sortWith r x n s.2).expectENN fun B => if A ++ p :: B = o then 1 else 0) =
        if p ∈ o ∧ A = o.take (o.idxOf p) then sortWith r x n s.2 (o.drop (o.idxOf p + 1))
        else 0 := by
    intro A hA
    have hpA : p ∉ A := fun h => hp1 ((perm_of_mem_support_sortWith r x n hA).mem_iff.1 h)
    simp only [append_cons_eq_iff hpA]
    by_cases hc : p ∈ o ∧ A = o.take (o.idxOf p)
    · simp only [hc, true_and, ↓reduceIte]
      exact expectENN_eq_apply _ _
    · rw [ite_eq_right hc]
      refine (expectENN_congr _ fun B _ => ite_eq_right fun h => hc ⟨h.1, h.2.1⟩).trans
        (PMF.expectENN_const _ _)
  rw [expectENN_congr _ hA]
  by_cases hpo : p ∈ o
  · simp only [hpo, true_and, ↓reduceIte]
    exact expectENN_eq_apply' _ _ _
  · simp only [hpo, false_and, ↓reduceIte]
    exact PMF.expectENN_const _ _

-- The real identity behind the uniform law: the sum over the position of the pivot.
private theorem sum_factorial_identity (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (1 / (n + 1 : ℝ)) * ((1 / 2) ^ n /
      ((j.factorial : ℝ) * ((n - j).factorial : ℝ))) = 1 / ((n + 1).factorial : ℝ) := by
  have hterm : ∀ j ∈ Finset.range (n + 1), (1 / (n + 1 : ℝ)) * ((1 / 2) ^ n /
      ((j.factorial : ℝ) * ((n - j).factorial : ℝ))) =
        (1 / (n + 1 : ℝ)) * (1 / 2) ^ n / (n.factorial : ℝ) * (n.choose j : ℝ) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hc := Nat.choose_mul_factorial_mul_factorial hjn
    have hf1 : (j.factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((n - j).factorial : ℝ) ≠ 0 := by positivity
    have hcr : (n.choose j : ℝ) * j.factorial * (n - j).factorial = n.factorial := by
      exact_mod_cast hc
    field_simp
    rw [← hcr]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hsum, Nat.factorial_succ, Nat.cast_mul]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  field_simp
  push_cast
  linear_combination ((n : ℝ) + 1) * h2

omit [DecidableEq Y] in
-- With equal rewards every permutation has the probability `1 / n!`, for a bound at least the
-- length of the list.
private theorem sortWith_apply_of_const (r : X × Y → ℝ) (x : X) {c : ℝ} :
    ∀ (n : ℕ) (l : List Y), l.length ≤ n → l.Nodup → (∀ y ∈ l, r (x, y) = c) →
      ∀ o : List Y, o.Perm l → sortWith r x n l o = ENNReal.ofReal (1 / l.length.factorial)
  | 0, l, hn, _, _, o, ho => by
    rw [Nat.le_zero, List.length_eq_zero_iff] at hn
    subst hn
    rw [List.Perm.nil_eq ho.symm |>.symm, sortWith_apply_self_of_length_le_one r x 0 (by simp)]
    simp
  | n + 1, [], _, _, _, o, ho => by
    rw [List.Perm.nil_eq ho.symm |>.symm, sortWith_apply_self_of_length_le_one r x _ (by simp)]
    simp
  | n + 1, y :: ys, hn, hl, hc, o, ho => by
    classical
    rw [sortWith_succ_apply r x n hl o]
    set m := ys.length + 1 with hm
    -- each pivot contributes according to its position in `o`
    have hbt : ∀ z ∈ y :: ys, ∀ w ∈ y :: ys, bradleyTerry r x z w = 1 / 2 := by
      intro z hz w hw
      rw [bradleyTerry, hc z hz, hc w hw]
      have := Real.exp_pos c
      field_simp
      ring
    have hk : ∀ k : Fin m,
        (partition r x ((y :: ys).get k) ((y :: ys).eraseIdx k)).expectENN (fun s =>
        if (y :: ys).get k ∈ o then
          sortWith r x n s.1 (o.take (o.idxOf ((y :: ys).get k))) *
            sortWith r x n s.2 (o.drop (o.idxOf ((y :: ys).get k) + 1)) else 0) =
        ENNReal.ofReal ((1 / 2) ^ ys.length / ((o.idxOf ((y :: ys).get k)).factorial *
          (ys.length - o.idxOf ((y :: ys).get k)).factorial)) := by
      intro k
      set p := (y :: ys).get k with hp
      set rest := (y :: ys).eraseIdx k with hrest
      set a := o.idxOf p with ha
      have hperm : (p :: rest).Perm (y :: ys) := List.getElem_cons_eraseIdx_perm k.2
      have hnd : (p :: rest).Nodup := hperm.nodup_iff.2 hl
      have hpr : p ∉ rest := (List.nodup_cons.1 hnd).1
      have hrnd : rest.Nodup := (List.nodup_cons.1 hnd).2
      have hrlen : rest.length = ys.length := by
        have := hperm.length_eq
        simp only [List.length_cons] at this
        omega
      have hrl : ∀ z ∈ rest, z ∈ y :: ys := fun z hz => hperm.subset (List.mem_cons_of_mem _ hz)
      have hpl : p ∈ y :: ys := hperm.subset List.mem_cons_self
      have hpo : p ∈ o := ho.mem_iff.2 hpl
      have hond : o.Nodup := ho.nodup_iff.2 hl
      have hlt : a < o.length := List.idxOf_lt_length_of_mem hpo
      have hpT : p ∉ o.take a := by
        intro h
        have h1 : (o.take a ++ o.drop a).idxOf p = (o.take a).idxOf p :=
          List.idxOf_append_of_mem h
        rw [List.take_append_drop] at h1
        have h2 := List.idxOf_lt_length_of_mem h
        rw [List.length_take] at h2
        omega
      have hsplit : o.take a ++ p :: o.drop (a + 1) = o :=
        (append_cons_eq_iff hpT).2 ⟨hpo, rfl, rfl⟩
      have hTD : (o.take a ++ o.drop (a + 1)).Perm rest := by
        have h1 : (o.take a ++ p :: o.drop (a + 1)).Perm (p :: rest) := by
          rw [hsplit]
          exact ho.trans hperm.symm
        exact (List.perm_middle.symm.trans h1).cons_inv
      have hTDnd : (o.take a ++ o.drop (a + 1)).Nodup := hTD.nodup_iff.2 hrnd
      have hTnd : (o.take a).Nodup := (List.nodup_append.1 hTDnd).1
      have hDnd : (o.drop (a + 1)).Nodup := (List.nodup_append.1 hTDnd).2.1
      have hTD_disj : ∀ z, z ∈ o.take a → z ∉ o.drop (a + 1) := fun z h1 h2 =>
        (List.nodup_append.1 hTDnd).2.2 z h1 z h2 rfl
      have hTlen : (o.take a).length = a := by
        rw [List.length_take]
        omega
      have hDlen : (o.drop (a + 1)).length = ys.length - a := by
        rw [List.length_drop, ho.length_eq]
        simp
      -- the value for each outcome of the partition
      have hval : ∀ s ∈ (partition r x p rest).support,
          (if p ∈ o then sortWith r x n s.1 (o.take a) * sortWith r x n s.2 (o.drop (a + 1))
            else 0) =
          (ENNReal.ofReal (1 / a.factorial) * ENNReal.ofReal (1 / (ys.length - a).factorial)) *
            if ∀ z ∈ rest.toFinset, decide (z ∈ s.1) = decide (z ∈ o.take a) then 1 else 0 := by
        intro s hs
        rw [ite_eq_left hpo]
        have hsp := perm_of_mem_support_partition r x p hs
        have hsnd : (s.1 ++ s.2).Nodup := hsp.nodup_iff.2 hrnd
        have h1nd : s.1.Nodup := (List.nodup_append.1 hsnd).1
        have h2nd : s.2.Nodup := (List.nodup_append.1 hsnd).2.1
        have hs1 : ∀ z ∈ s.1, z ∈ rest := fun z h => hsp.subset (List.mem_append_left _ h)
        have hs2 : ∀ z ∈ s.2, z ∈ rest := fun z h => hsp.subset (List.mem_append_right _ h)
        have hT : ∀ z ∈ o.take a, z ∈ rest := fun z h => hTD.subset (List.mem_append_left _ h)
        have hD : ∀ z ∈ o.drop (a + 1), z ∈ rest := fun z h =>
          hTD.subset (List.mem_append_right _ h)
        have hlen1 : s.1.length ≤ n := by
          have := hsp.length_eq
          simp only [List.length_append] at this
          simp only [List.length_cons] at hn
          omega
        have hlen2 : s.2.length ≤ n := by
          have := hsp.length_eq
          simp only [List.length_append] at this
          simp only [List.length_cons] at hn
          omega
        by_cases hpat : ∀ z ∈ rest.toFinset, decide (z ∈ s.1) = decide (z ∈ o.take a)
        · have hmem : ∀ z, z ∈ s.1 ↔ z ∈ o.take a := by
            intro z
            by_cases hz : z ∈ rest
            · simpa using hpat z (List.mem_toFinset.2 hz)
            · exact iff_of_false (fun h => hz (hs1 z h)) (fun h => hz (hT z h))
          have hp1 : (o.take a).Perm s.1 := (List.perm_ext_iff_of_nodup hTnd h1nd).2 fun z =>
            (hmem z).symm
          have hp2 : (o.drop (a + 1)).Perm s.2 := by
            refine (List.perm_ext_iff_of_nodup hDnd h2nd).2 fun z => ?_
            constructor
            · intro h
              have hzr := hD z h
              rw [mem_snd_iff hrnd hs hzr, hmem]
              exact fun h' => hTD_disj z h' h
            · intro h
              have hzr := hs2 z h
              rw [mem_snd_iff hrnd hs hzr, hmem] at h
              rcases List.mem_append.1 (hTD.mem_iff.2 hzr) with h' | h'
              · exact absurd h' h
              · exact h'
          have hc1 : ∀ z ∈ s.1, r (x, z) = c := fun z h => hc z (hrl z (hs1 z h))
          have hc2 : ∀ z ∈ s.2, r (x, z) = c := fun z h => hc z (hrl z (hs2 z h))
          rw [sortWith_apply_of_const r x n s.1 hlen1 h1nd hc1 _ hp1,
            sortWith_apply_of_const r x n s.2 hlen2 h2nd hc2 _ hp2, ite_eq_left hpat, mul_one,
            ← hp1.length_eq, ← hp2.length_eq, hTlen, hDlen]
        · rw [ite_eq_right hpat, mul_zero]
          have hnp : ¬ (o.take a).Perm s.1 := by
            intro hp1
            exact hpat fun z _ => by simp [hp1.mem_iff]
          rw [sortWith_apply_eq_zero r x n hnp, zero_mul]
      rw [expectENN_congr _ hval, expectENN_const_mul,
        expectENN_partition_pattern r x p (fun z => decide (z ∈ o.take a)) rest hrnd rest.toFinset
          subset_rfl]
      have hcomp : ∀ z ∈ rest.toFinset, comparison r x z p (decide (z ∈ o.take a)) =
          ENNReal.ofReal (1 / 2) := by
        intro z hz
        have hzl := hrl z (List.mem_toFinset.1 hz)
        rw [comparison_apply]
        split_ifs <;> rw [hbt _ (by assumption) _ (by assumption)]
      rw [Finset.prod_congr rfl hcomp, Finset.prod_const, List.toFinset_card_of_nodup hrnd, hrlen,
        ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    rw [Finset.sum_congr rfl fun k _ => by rw [hk k]]
    have hinv : ((ys.length + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (ys.length + 1 : ℝ)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 1
      exact_mod_cast (ENNReal.ofReal_natCast (ys.length + 1)).symm
    rw [hinv, Finset.sum_congr rfl fun k _ => (ENNReal.ofReal_mul (by positivity)).symm,
      ← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
    congr 1
    have hlt : ∀ k : Fin m, o.idxOf ((y :: ys).get k) < m := fun k => by
      have := List.idxOf_lt_length_of_mem (ho.mem_iff.2 (List.get_mem (y :: ys) k))
      rwa [ho.length_eq] at this
    let e : Fin m → Fin m := fun k => ⟨o.idxOf ((y :: ys).get k), hlt k⟩
    have he : Function.Injective e := by
      intro k k' h
      have h1 : o.idxOf ((y :: ys).get k) = o.idxOf ((y :: ys).get k') := congrArg Fin.val h
      have h2 : (y :: ys).get k = (y :: ys).get k' :=
        (List.idxOf_inj (ho.mem_iff.2 (List.get_mem (y :: ys) k))).1 h1
      exact (List.Nodup.get_inj_iff hl).1 h2
    let F : ℕ → ℝ := fun j => 1 / (ys.length + 1 : ℝ) *
      ((1 / 2) ^ ys.length / ((j.factorial : ℝ) * ((ys.length - j).factorial : ℝ)))
    rw [Fintype.sum_bijective e (Finite.injective_iff_bijective.1 he) (fun k => F (e k))
      (fun j => F j) (fun _ => rfl), Fin.sum_univ_eq_sum_range F m, hm,
      sum_factorial_identity ys.length]
    rfl

omit [DecidableEq Y] in
/-- **For a finite list of $n$ distinct items with equal rewards, noisy quicksort outputs every
permutation of the list with probability $1/n!$**, the empty list included. All comparisons are
then fair coins.

Source: derived here. -/
theorem apply_of_const (r : X × Y → ℝ) (x : X) {l : List Y} (hl : l.Nodup) {c : ℝ}
    (hc : ∀ y ∈ l, r (x, y) = c) {o : List Y} (ho : o.Perm l) :
    (noisyQuicksort r x l o).toReal = 1 / l.length.factorial := by
  rw [noisyQuicksort, sortWith_apply_of_const r x l.length l le_rfl hl hc o ho,
    ENNReal.toReal_ofReal (by positivity)]

/-- **Noisy quicksort is not the Plackett–Luce law: for the weights $3, 2, 1$ the order first,
third, second has probability $11/60$, and $1/6$ under the Plackett–Luce law.** Here the items are
$0$, $1$ and $2$, listed in this order, with rewards $\log 3$, $\log 2$ and $\log 1 = 0$ for one
prompt, so that their weights $e^{r}$ are $3$, $2$ and $1$. The Plackett–Luce law of an order picks
its items one after the other, each with probability proportional to its weight among the items not
yet picked; the order first, third, second is the permutation that swaps the last two ranks.

Source: derived here. -/
theorem ne_plackettLuce :
    (noisyQuicksort (fun z : Unit × Fin 3 => Real.log (![3, 2, 1] z.2)) () [0, 1, 2]
        [0, 2, 1]).toReal = 11 / 60 ∧
      plackettLuce (fun z : Unit × Fin 3 => Real.log (![3, 2, 1] z.2)) () id
        (Equiv.swap 1 2) = 1 / 6 := by
  set R : Unit × Fin 3 → ℝ := fun z => Real.log (![3, 2, 1] z.2) with hR
  constructor
  · have hw : ∀ a b : Fin 3, bradleyTerry R () a b =
        ![3, 2, 1] a / (![3, 2, 1] a + ![3, 2, 1] b) := by
      intro a b
      have h0 : ∀ c : Fin 3, (0 : ℝ) < ![3, 2, 1] c := by
        intro c
        fin_cases c <;> norm_num
      simp only [bradleyTerry, hR, Real.exp_log (h0 a), Real.exp_log (h0 b)]
    have hz : ∀ (n : ℕ) (l o : List (Fin 3)), ¬ o.Perm l →
        sortWith R () n l o = 0 :=
      fun n l o h => sortWith_apply_eq_zero _ _ n h
    rw [noisyQuicksort, show ([0, 1, 2] : List (Fin 3)).length = 2 + 1 from rfl,
      sortWith_succ_apply _ _ _ (by decide)]
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero]
    simp only [List.get_cons_zero, Fin.val_zero, Fin.val_succ,
      List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, partition, PMF.expectENN_bind,
      PMF.expectENN_map, Function.comp_def, PMF.expectENN_pure, PMF.expectENN_eq_sum,
      Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    simp (config := { decide := true }) only [List.idxOf_cons,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      ↓reduceIte, zero_add]
    simp (disch := decide) only [hz, mul_zero, add_zero, zero_add]
    simp (disch := decide) only [sortWith_apply_self_of_length_le_one, mul_one, one_mul]
    have v1 : sortWith R () 2 [1, 2] [2, 1] =
        ENNReal.ofReal (bradleyTerry R () 2 1) := by
      rw [show sortWith R () 2 = sortWith R () (1 + 1) from rfl,
        sortWith_succ_apply _ _ _ (by decide)]
      simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Fin.sum_univ_succ,
        Fin.sum_univ_zero, add_zero]
      simp only [List.get_cons_zero, Fin.val_zero, Fin.val_succ,
        List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, partition, PMF.expectENN_bind,
        PMF.expectENN_map, Function.comp_def, PMF.expectENN_pure, PMF.expectENN_eq_sum,
        Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      simp (config := { decide := true }) only [List.idxOf_cons,
        List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        ↓reduceIte, zero_add]
      simp (disch := decide) only [hz, mul_zero, add_zero, zero_add]
      simp (disch := decide) only [sortWith_apply_self_of_length_le_one, mul_one]
      simp only [comparison_apply, ↓reduceIte, Bool.false_eq_true, List.get_eq_getElem,
        Fin.val_succ, Fin.val_zero, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [Nat.cast_ofNat]
      rw [← mul_add, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero
        ENNReal.ofNat_ne_top, one_mul]
    have v2 : sortWith R () 2 [0, 2] [0, 2] =
        ENNReal.ofReal (bradleyTerry R () 0 2) := by
      rw [show sortWith R () 2 = sortWith R () (1 + 1) from rfl,
        sortWith_succ_apply _ _ _ (by decide)]
      simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Fin.sum_univ_succ,
        Fin.sum_univ_zero, add_zero]
      simp only [List.get_cons_zero, Fin.val_zero, Fin.val_succ,
        List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, partition, PMF.expectENN_bind,
        PMF.expectENN_map, Function.comp_def, PMF.expectENN_pure, PMF.expectENN_eq_sum,
        Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      simp (config := { decide := true }) only [List.idxOf_cons,
        List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        ↓reduceIte, zero_add]
      simp (disch := decide) only [hz, mul_zero, add_zero, zero_add]
      simp (disch := decide) only [sortWith_apply_self_of_length_le_one, mul_one]
      simp only [comparison_apply, ↓reduceIte, Bool.false_eq_true, List.get_eq_getElem,
        Fin.val_succ, Fin.val_zero, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [Nat.cast_ofNat]
      rw [← mul_add, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero
        ENNReal.ofNat_ne_top, one_mul]
    rw [v1, v2]
    simp only [comparison_apply, hw, ↓reduceIte, Bool.false_eq_true, List.get_eq_getElem,
      Fin.val_succ, Fin.val_zero, List.getElem_cons_succ, List.getElem_cons_zero]
    simp [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.add_eq_top, ENNReal.mul_eq_top]
    norm_num [ENNReal.toReal_ofReal]
  · have h0 : ∀ c : Fin 3, Real.exp (Real.log (![3, 2, 1] c)) = ![3, 2, 1] c := by
      intro c
      have : (0 : ℝ) < ![3, 2, 1] c := by fin_cases c <;> norm_num
      exact Real.exp_log this
    have hI0 : Finset.Ici (0 : Fin 3) = {0, 1, 2} := by decide
    have hI1 : Finset.Ici (1 : Fin 3) = {1, 2} := by decide
    have hI2 : Finset.Ici (2 : Fin 3) = {2} := by decide
    simp only [plackettLuce, Fin.prod_univ_three, hI0, hI1, hI2, id, hR, h0]
    have hs0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    simp [Finset.sum_insert, Equiv.swap_apply_left, Equiv.swap_apply_right, hs0]
    norm_num

end Cslib.MachineLearning.NoisyQuicksort
