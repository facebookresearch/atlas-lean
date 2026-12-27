/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.StorageTimeSequencingDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to STORAGE-TIME SEQUENCING

This module proves `satDec_polyManyOneRed_storageTimeSequencing`: SAT many-one reduces in
polynomial time to STORAGE-TIME SEQUENCING.

The reduction goes through CLIQUE and DENSEST k-SUBGRAPH. A long separator task splits the
schedule in two; the vertex tasks scheduled before it form the candidate dense subgraph, and the
edge tasks scheduled before it are the edges that subgraph induces.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StorageTimeSequencing

section Helpers

open MetaMathlibExt.BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Finset

private structure Gadget where
  n : ℕ
  es : List (ℕ × ℕ)
  k : ℕ
  m : ℕ

namespace Gadget

variable (g : Gadget)

private def r := g.n - g.k
private def a := 2 * g.r + 1
private def noise := (g.a + 2 * g.n) * (1 + (g.n + g.es.length))
private def big := (g.es.length + 1) * (g.noise + 1)
private def small := 1 + g.n * g.big + (g.n + g.es.length)
private def w := g.es.length * g.small + 1
private def long := g.w * (g.noise + 1)
private def base (s t : ℕ) :=
  g.w * ((g.a + 2 * g.n) * g.long + g.big * (g.a * s + t * (t + 1)))
private def bound :=
  g.base g.k g.r + (g.es.length - g.m) * g.long + (g.long - 1)

private def v (i : ℕ) := 2 + i
private def y (i : ℕ) := 2 + g.n + i
private def z (i : ℕ) := 2 + g.n + g.n + i
private def edge (i : ℕ) := g.es.getD i (0, 0)
private def lens := 1 :: g.long :: (List.replicate g.n g.big ++
  List.replicate (g.n + g.es.length) 1)
private def vr (i : ℕ) :=
  [(0, v i, 0), (v i, g.y i, 0), (1, g.y i, 2 * g.w)]
private def er (j : ℕ) :=
  [(v (g.edge j).1, g.z j, 0), (v (g.edge j).2, g.z j, 0), (0, g.z j, 1)]
private def inst : StorageTimeSequencingInstance :=
  (g.lens, (0, 1, g.a * g.w) :: ((List.range g.n).flatMap g.vr ++
    (List.range g.es.length).flatMap g.er), g.bound)

private def Valid : Prop :=
  ∀ i < g.es.length, (g.edge i).1 < g.n ∧ (g.edge i).2 < g.n ∧ (g.edge i).1 ≠ (g.edge i).2

private def Ordered (p : ℕ → ℕ) : Prop :=
  p 0 < p 1 ∧
  (∀ i < g.n, p 0 < p (v i) ∧ p (v i) < p (g.y i) ∧ p 1 < p (g.y i)) ∧
  ∀ j < g.es.length, p (v (g.edge j).1) < p (g.z j) ∧
    p (v (g.edge j).2) < p (g.z j) ∧ p 0 < p (g.z j)

private theorem ordered_iff (p : ℕ → ℕ) :
    (∀ e ∈ g.inst.2.1, p e.1 < p e.2.1) ↔ g.Ordered p := by
  simp [inst, vr, er, Ordered, or_imp, forall_and]
  grind

private def span (l q : List ℕ) (u b : ℕ) :=
  ∑ k ∈ Icc (min (q.idxOf u) (q.idxOf b)) (max (q.idxOf u) (q.idxOf b)),
    l.getD (q.getD k 0) 0

private theorem flat_sum {α : Type} (n : ℕ) (rows : ℕ → List α) (f : α → ℕ) :
    (((List.range n).flatMap rows).map f).sum =
      ∑ i ∈ range n, ((rows i).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

private theorem cost (q : List ℕ) :
    storageTime g.inst q = g.a * g.w * span g.lens q 0 1 +
      ((∑ i ∈ range g.n, 2 * g.w * span g.lens q 1 (g.y i)) +
      ∑ j ∈ range g.es.length, span g.lens q 0 (g.z j)) := by
  simp only [storageTime, inst, List.map_cons, List.sum_cons, List.map_append,
    List.sum_append, flat_sum, vr, er, zero_mul, one_mul, List.map_nil, List.sum_nil,
    add_zero, zero_add, span]

private theorem idx_inj {q : List ℕ} {i j : ℕ} (hi : i ∈ q) (hj : j ∈ q)
    (h : q.idxOf i = q.idxOf j) : i = j := by
  simpa [List.getElem?_idxOf hi, List.getElem?_idxOf hj] using congrArg (q[·]?) h

private theorem span_eq {q : List ℕ} (hq : q.Perm (List.range g.lens.length))
    {u b : ℕ} (hb : b < g.lens.length) (ho : q.idxOf u < q.idxOf b) :
    span g.lens q u b = ∑ i ∈ range g.lens.length,
      if q.idxOf i ∈ Icc (q.idxOf u) (q.idxOf b) then g.lens.getD i 0 else 0 := by
  have mem (i : ℕ) : i ∈ q ↔ i < g.lens.length := hq.mem_iff.trans List.mem_range
  have ht := List.idxOf_lt_length_of_mem ((mem b).mpr hb)
  rw [span, min_eq_left ho.le, max_eq_right ho.le, ← sum_filter, eq_comm]
  apply sum_bij (fun i _ => q.idxOf i)
  · exact fun _ h => (mem_filter.mp h).2
  · intro i hi j hj
    exact idx_inj ((mem i).mpr (mem_range.mp (mem_filter.mp hi).1))
      ((mem j).mpr (mem_range.mp (mem_filter.mp hj).1))
  · intro k hk
    have h := (mem_Icc.mp hk).2.trans_lt ht
    have e := (hq.nodup_iff.mpr List.nodup_range).idxOf_getElem k h
    exact ⟨q[k], mem_filter.mpr ⟨mem_range.mpr ((mem _).mp (List.getElem_mem h)),
      by rwa [e]⟩, e⟩
  · intro i hi
    have h := (mem i).mpr (mem_range.mp (mem_filter.mp hi).1)
    simp [List.getD, List.getElem?_idxOf h]


private theorem len : g.lens.length = 2 + g.n + (g.n + g.es.length) := by
  simp [lens]
  omega

private def count (p : ℕ → ℕ) (u b : ℕ) :=
  ((range g.n).filter fun i => p (v i) ∈ Icc (p u) (p b)).card

private theorem approx {q : List ℕ} (hq : q.Perm (List.range g.lens.length))
    {u b : ℕ} (hb : b < g.lens.length) (ho : q.idxOf u < q.idxOf b) :
    ∃ d ≤ 1 + (g.n + g.es.length), span g.lens q u b =
      (if q.idxOf 1 ∈ Icc (q.idxOf u) (q.idxOf b) then g.long else 0) +
        g.count q.idxOf u b * g.big + d := by
  let F := fun i => if q.idxOf i ∈ Icc (q.idxOf u) (q.idxOf b) then g.lens.getD i 0 else 0
  have hv : (∑ i ∈ range g.n, F (2 + i)) = g.count q.idxOf u b * g.big := by
    unfold count
    rw [← smul_eq_mul, ← sum_const, sum_filter]
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    simp [F, v, lens, List.getD, Nat.add_comm 2, List.getElem?_append_left, h]
  have ht : (∑ i ∈ range (g.n + g.es.length), F (2 + g.n + i)) ≤ g.n + g.es.length := by
    apply le_trans (b := ∑ _i ∈ range (g.n + g.es.length), (1 : ℕ))
    · apply sum_le_sum
      intro i hi
      have h := mem_range.mp hi
      rw [show 2 + g.n + i = g.n + i + 2 by omega]
      simp [F, lens, List.getD, h]
      split <;> omega
    · simp
  have h0 : F 0 ≤ 1 := by simp [F, lens, List.getD]; split <;> omega
  refine ⟨_, Nat.add_le_add h0 ht, ?_⟩
  rw [g.span_eq hq hb ho]
  change (∑ i ∈ range g.lens.length, F i) = _
  rw [g.len, sum_range_add, sum_range_add, hv, sum_range_succ, sum_range_one]
  have h1 : F 1 = if q.idxOf 1 ∈ Icc (q.idxOf u) (q.idxOf b) then g.long else 0 := rfl
  rw [h1]
  omega

private theorem triangle (s : Finset ℕ) (p : ℕ → ℕ) (hp : Set.InjOn p s) :
    2 * (∑ i ∈ s, (s.filter fun j => p j ≤ p i).card) = s.card * (s.card + 1) := by
  have hc (i : ℕ) : (s.filter fun j => p j ≤ p i).card =
      ∑ j ∈ s, if p j ≤ p i then 1 else 0 := by rw [← sum_filter]; simp
  simp only [hc]
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  have h (i : ℕ) (hi : i ∈ s) :
      (∑ j ∈ s, if p j ≤ p i then 1 else 0) + (∑ j ∈ s, if p i ≤ p j then 1 else 0) =
        s.card + 1 := by
    rw [← sum_add_distrib]
    trans ∑ j ∈ s, (1 + if i = j then 1 else 0)
    · apply sum_congr rfl
      intro j hj
      have he : p i = p j → i = j := hp hi hj
      have : i = j → p i = p j := congrArg p
      split_ifs <;> omega
    · simp [sum_add_distrib, hi]
  rw [sum_congr rfl h]
  simp

private def late (p : ℕ → ℕ) := (range g.n).filter fun i => p 1 < p (v i)
private def before (p : ℕ → ℕ) := (range g.n).filter fun i => p (v i) < p 1
private def missed (p : ℕ → ℕ) := (range g.es.length).filter fun i => p 1 ≤ p (g.z i)

private def Tight (p : ℕ → ℕ) : Prop :=
  ∀ i < g.n, ∀ j < g.n, p 1 < p (v j) → p (v j) ≤ p (g.y i) → p (v j) ≤ p (v i)

private def total (p : ℕ → ℕ) := ∑ i ∈ range g.n, g.count p 1 (g.y i)

private theorem dbl {p : ℕ → ℕ} (ho : g.Ordered p)
    (hp : ∀ i < g.n, p (v i) ≠ p 1)
    (hin : Set.InjOn (fun i => p (v i)) (range g.n)) :
    (g.late p).card * ((g.late p).card + 1) ≤ 2 * g.total p ∧
    (g.Tight p → (g.late p).card * ((g.late p).card + 1) = 2 * g.total p) := by
  let F (i : ℕ) := (g.late p).filter fun j => p (v j) ≤ p (v i)
  have h : (g.late p).card * ((g.late p).card + 1) = 2 * ∑ i ∈ range g.n, (F i).card := by
    rw [← triangle (g.late p) (fun i => p (v i)) (hin.mono (by exact filter_subset _ _))]
    congr 1
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    simp only [mem_filter, hi, true_and, not_lt] at hn
    apply card_eq_zero.mpr
    ext j
    simp only [late, mem_filter, notMem_empty, iff_false]
    omega
  have sub (i : ℕ) (hi : i ∈ range g.n) : F i ⊆
      (range g.n).filter fun j => p (v j) ∈ Icc (p 1) (p (g.y i)) := by
    intro j hj
    simp only [F, late, mem_filter, mem_Icc] at hj ⊢
    refine ⟨hj.1.1, hj.1.2.le, ?_⟩
    have := (ho.2.1 i (mem_range.mp hi)).2.1
    omega
  rw [h]
  refine ⟨Nat.mul_le_mul_left _ (sum_le_sum fun i hi => card_le_card (sub i hi)), ?_⟩
  intro ht
  congr 1
  apply sum_congr rfl
  intro i hi
  unfold count
  congr 1
  apply Subset.antisymm (sub i hi)
  intro j hj
  simp only [F, late, mem_filter, mem_Icc, mem_range] at hj hi ⊢
  have := hp j hj.1
  exact ⟨⟨hj.1, by omega⟩, ht i hi j hj.1 (by omega) hj.2.2⟩


private theorem bounds {q : List ℕ} (hq : q.Perm (List.range g.lens.length))
    (ho : g.Ordered q.idxOf) :
    let p := q.idxOf
    let B := g.base (g.before p).card (g.late p).card + (g.missed p).card * g.long
    (g.before p).card + (g.late p).card = g.n ∧
    B ≤ storageTime g.inst q ∧ (g.Tight p → storageTime g.inst q ≤ B + (g.long - 1)) := by
  let p := q.idxOf
  have hm (i : ℕ) : i ∈ q ↔ i < g.lens.length := hq.mem_iff.trans List.mem_range
  rw [g.len] at hm
  have hv (i : ℕ) (hi : i < g.n) : v i ∈ q := (hm _).mpr (by unfold v; omega)
  have hp (i : ℕ) (hi : i < g.n) : p (v i) ≠ p 1 :=
    fun h => by have := idx_inj (hv i hi) ((hm _).mpr (by omega)) h; unfold v at this; omega
  have inj : Set.InjOn (fun i => p (v i)) (range g.n) := by
    intro i hi j hj h
    have := idx_inj (hv i (mem_range.mp hi)) (hv j (mem_range.mp hj)) h
    unfold v at this
    omega
  have hs : g.count p 0 1 = (g.before p).card := by
    unfold count before
    congr 1
    apply filter_congr
    intro i hi
    have := hp i (mem_range.mp hi)
    have h : p 0 < p (v i) := (ho.2.1 i (mem_range.mp hi)).1
    rw [mem_Icc]
    omega
  have ht : g.late p = (range g.n).filter fun i => ¬p (v i) < p 1 := by
    apply filter_congr
    intro i hi
    have := hp i (mem_range.mp hi)
    omega
  refine ⟨by rw [ht, before, card_filter_add_card_filter_not, card_range], ?_⟩
  let d := 1 + (g.n + g.es.length)
  obtain ⟨e, he, h₀⟩ := g.approx hq (by rw [g.len]; omega) ho.1
  rw [ite_eq_left (mem_Icc.mpr ⟨ho.1.le, le_rfl⟩), hs] at h₀
  have hy (i : ℕ) (hi : i ∈ range g.n) :
      ∃ e ≤ d, span g.lens q 1 (g.y i) = g.long + g.count p 1 (g.y i) * g.big + e := by
    have h := (ho.2.1 i (mem_range.mp hi)).2.2
    simpa only [ite_eq_left (mem_Icc.mpr ⟨le_rfl, h.le⟩)] using
      g.approx hq (by rw [g.len, y]; simp at hi; omega) h
  choose! f hf hfy using hy
  have hY : (∑ i ∈ range g.n, 2 * g.w * span g.lens q 1 (g.y i)) =
      2 * g.w * (g.n * g.long + g.total p * g.big + ∑ i ∈ range g.n, f i) := by
    rw [← mul_sum, sum_congr rfl hfy]
    simp [sum_add_distrib, total, sum_mul]
  have hz (j : ℕ) (hj : j ∈ range g.es.length) :
      ∃ e ≤ g.small, span g.lens q 0 (g.z j) = (if p 1 ≤ p (g.z j) then g.long else 0) + e := by
    have h := (ho.2.2 j (mem_range.mp hj)).2.2
    obtain ⟨a, ha, hh⟩ := g.approx hq (by rw [g.len, z]; simp at hj; omega) h
    simp only [mem_Icc, and_iff_right ho.1.le, add_assoc] at hh
    refine ⟨_, ?_, hh⟩
    have hc : g.count p 0 (g.z j) ≤ g.n := (card_filter_le _ _).trans (by simp)
    unfold small
    have := Nat.mul_le_mul_right g.big hc
    change g.count p 0 (g.z j) * g.big + a ≤ _
    omega
  choose! b hb hbz using hz
  have hZ : (∑ j ∈ range g.es.length, span g.lens q 0 (g.z j)) =
      (g.missed p).card * g.long + ∑ j ∈ range g.es.length, b j := by
    rw [sum_congr rfl hbz, sum_add_distrib, ← sum_filter]
    simp [missed]
  let err := g.a * g.w * e + 2 * g.w * (∑ i ∈ range g.n, f i) + ∑ j ∈ range g.es.length, b j
  have herr : err ≤ g.long - 1 := by
    have hf' := sum_le_sum hf
    have hb' := sum_le_sum hb
    simp only [sum_const, card_range, smul_eq_mul] at hf' hb'
    have h : err + 1 ≤ g.a * g.w * d + 2 * g.w * (g.n * d) + g.es.length * g.small + 1 := by
      unfold err
      gcongr
    have eq : g.a * g.w * d + 2 * g.w * (g.n * d) + g.es.length * g.small + 1 = g.long := by
      rw [long, noise]
      change _ = g.w * ((g.a + 2 * g.n) * d + 1)
      unfold w
      ring
    omega
  have eq : storageTime g.inst q = g.w * ((g.a + 2 * g.n) * g.long +
      g.big * (g.a * (g.before p).card + 2 * g.total p)) + (g.missed p).card * g.long + err := by
    rw [g.cost, h₀, hY, hZ]
    unfold err
    ring
  obtain ⟨hl, hu⟩ := g.dbl ho hp inj
  rw [eq, base]
  constructor
  · apply le_trans _ (Nat.le_add_right _ err)
    gcongr
  · intro h
    rw [hu h]
    exact Nat.add_le_add_left herr _


private theorem pos : 0 < g.long := by unfold long w; positivity

private theorem cutoff (hk : g.k ≤ g.n) {s t b : ℕ} (hs : s + t = g.n)
    (h : g.base s t + b * g.long ≤ g.bound) : s = g.k ∧ b ≤ g.es.length - g.m := by
  have hr : g.k + g.r = g.n := by unfold r; omega
  have hl := g.pos
  unfold bound at h
  have he : s = g.k := by
    by_contra hn
    have hq : g.a * g.k + g.r * (g.r + 1) + 1 ≤ g.a * s + t * (t + 1) := by
      unfold a
      have hmul := congrArg (fun x => 2 * g.r * x) (hs.trans hr.symm)
      rcases lt_or_gt_of_ne (show t ≠ g.r by omega) with ht | ht
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt ht
        rw [hd] at hmul ⊢
        nlinarith
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt ht
        rw [hd] at hmul ⊢
        nlinarith
    have step : g.base g.k g.r + (g.es.length + 1) * g.long ≤ g.base s t := by
      rw [show (g.es.length + 1) * g.long = g.w * g.big by unfold long big; ring]
      unfold base
      nlinarith [Nat.mul_le_mul_left g.w (Nat.mul_le_mul_left g.big hq)]
    have := Nat.mul_le_mul_right g.long (Nat.sub_le g.es.length g.m)
    rw [Nat.succ_mul] at step
    omega
  subst s
  have : t = g.r := by omega
  subst t
  refine ⟨rfl, ?_⟩
  by_contra! hlt
  have := Nat.mul_le_mul_right g.long hlt
  rw [Nat.succ_mul] at this
  omega


private theorem wf (h : g.Valid) : WellFormed g.inst := by
  have hd (e) (he : e ∈ g.inst.2.1) : e.1 < e.2.1 ∧ e.2.1 < g.lens.length := by
    rw [g.len]
    simp only [inst, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range,
      vr, er, List.not_mem_nil, or_false, v, y, z] at he
    rcases he with rfl | ⟨i, hi, he⟩ | ⟨j, hj, he⟩
    · dsimp; omega
    · rcases he with rfl | rfl | rfl <;> dsimp <;> omega
    · have := h j hj
      rcases he with rfl | rfl | rfl <;> dsimp <;> omega
  refine ⟨?_, fun e he => ⟨(hd e he).1.trans (hd e he).2, (hd e he).2⟩, ?_, ?_, ?_⟩
  · have hl := g.pos
    have hb : 0 < g.big := by unfold big; positivity
    simp [inst, lens, List.mem_replicate]
    grind
  · simp only [inst, List.map_cons, List.map_append, List.map_flatMap, List.nodup_cons,
      List.nodup_append, List.nodup_flatMap]
    refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · simp [vr, er, v, y, z]
      grind
    · intro i hi
      simp [vr, v, y]
      omega
    · refine List.nodup_range.imp fun {i j} hij => List.disjoint_left.mpr ?_
      intro e hi hj
      simp [vr, v, y] at hi hj
      grind
    · intro i hi
      have := h i (List.mem_range.mp hi)
      simp [er, v, z]
      omega
    · refine List.nodup_range.imp fun {i j} hij => List.disjoint_left.mpr ?_
      intro e hi hj
      simp [er, v, z] at hi hj
      grind
    · simp [vr, er, v, y, z]
      grind
  · have inc {i j} (ha : (Graph g.inst).Adj i j) : i < j := by
      obtain ⟨e, he, h₁, h₂⟩ := ha
      exact show i.val < j.val from h₁ ▸ h₂ ▸ (hd e he).1
    have trans {i j} (ht : Relation.TransGen (Graph g.inst).Adj i j) : i < j := by
      induction ht with
      | single h' => exact inc h'
      | tail _ h' ih => exact ih.trans (inc h')
    exact fun i hi => (lt_irrefl i) (trans hi)
  · change 0 < g.bound
    have hl := g.pos
    have hw : 0 < g.w := by unfold w; omega
    unfold bound base a
    positivity

private theorem sort_order (N : ℕ) (f : ℕ → ℕ) :
    ∃ q : List ℕ, q.Perm (List.range N) ∧
      ∀ i < N, ∀ j < N, f i < f j → q.idxOf i < q.idxOf j := by
  let q := (List.range N).mergeSort fun i j => decide (f i ≤ f j)
  have hq : q.Perm (List.range N) := List.mergeSort_perm ..
  have hs : q.Pairwise (fun i j => f i ≤ f j) := by
    simpa [q] using List.pairwise_mergeSort (le := fun a b => decide (f a ≤ f b))
      (fun _ _ _ h g => by simpa using le_trans (of_decide_eq_true h) (of_decide_eq_true g))
      (fun x y => by simpa using le_total (f x) (f y)) (List.range N)
  refine ⟨q, hq, ?_⟩
  intro i hi j hj h
  have mi := hq.mem_iff.mpr (List.mem_range.mpr hi)
  have mj := hq.mem_iff.mpr (List.mem_range.mpr hj)
  rcases lt_trichotomy (q.idxOf i) (q.idxOf j) with hl | he | hl
  · exact hl
  · exact (h.ne (congrArg f (idx_inj mi mj he))).elim
  · have := List.pairwise_iff_getElem.mp hs _ _ (List.idxOf_lt_length_of_mem mj)
      (List.idxOf_lt_length_of_mem mi) hl
    simp only [List.getElem_idxOf] at this
    omega


private def inside (S : Finset ℕ) (e : ℕ × ℕ) := decide (e.1 ∈ S ∧ e.2 ∈ S)

private def key (S : Finset ℕ) (i : ℕ) :=
  if i = 0 then 0 else if i = 1 then 3 else
  if i < 2 + g.n then if i - 2 ∈ S then 1 else 5 + 2 * (i - 2)
  else if i < 2 + g.n + g.n then
    if i - (2 + g.n) ∈ S then 4 else 6 + 2 * (i - (2 + g.n))
  else if inside S (g.edge (i - (2 + g.n + g.n))) then 2 else 7 + 2 * g.n

private def bad (S : Finset ℕ) :=
  (range g.es.length).filter fun j => inside S (g.edge j) = false

private theorem build (h : g.Valid) (S : Finset ℕ) (hS : ∀ i ∈ S, i < g.n) :
    ∃ q : List ℕ, q.Perm (List.range g.lens.length) ∧ g.Ordered q.idxOf ∧ g.Tight q.idxOf ∧
      g.before q.idxOf = S ∧ g.missed q.idxOf = g.bad S := by
  obtain ⟨q, hq, H⟩ := sort_order g.lens.length (g.key S)
  rw [g.len] at H
  have h0 : g.key S 0 = 0 := rfl
  have h1 : g.key S 1 = 3 := rfl
  have kv (i : ℕ) (hi : i < g.n) :
      g.key S (v i) = if i ∈ S then 1 else 5 + 2 * i := by
    simp [key, v, hi]
    grind
  have ky (i : ℕ) (hi : i < g.n) :
      g.key S (g.y i) = if i ∈ S then 4 else 6 + 2 * i := by
    simp [key, y, hi]
    grind
  have kz (j : ℕ) : g.key S (g.z j) =
      if inside S (g.edge j) then 2 else 7 + 2 * g.n := by
    simp [key, z]
    grind
  have bv (i : ℕ) (hi : i < g.n) : v i < 2 + g.n + (g.n + g.es.length) := by
    unfold v
    omega
  have by' (i : ℕ) (hi : i < g.n) : g.y i < 2 + g.n + (g.n + g.es.length) := by
    unfold y
    omega
  have bz (i : ℕ) (hi : i < g.es.length) : g.z i < 2 + g.n + (g.n + g.es.length) := by
    unfold z
    omega
  refine ⟨q, hq, ⟨H 0 (by omega) 1 (by omega) (by rw [h0, h1]; decide), ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨H _ (by omega) _ (bv i hi) ?_, H _ (bv i hi) _ (by' i hi) ?_,
      H _ (by omega) _ (by' i hi) ?_⟩
    all_goals simp only [h0, h1, kv i hi, ky i hi]; split <;> omega
  · intro j hj
    obtain ⟨hl, hr, -⟩ := h j hj
    refine ⟨H _ (bv _ hl) _ (bz j hj) ?_, H _ (bv _ hr) _ (bz j hj) ?_,
      H _ (by omega) _ (bz j hj) ?_⟩
    all_goals simp only [h0, kv _ hl, kv _ hr, kz, inside, decide_eq_true_eq]; split_ifs <;> grind
  · intro i hi j hj ha hb
    have hn : j ∉ S := by
      intro hj'
      exact ha.not_gt (H _ (bv j hj) _ (by omega) (by rw [kv j hj, h1, ite_eq_left hj']; decide))
    by_cases he : i = j
    · subst j
      exact le_rfl
    by_cases hlt : g.key S (g.y i) < g.key S (v j)
    · exact (hb.not_gt (H _ (by' i hi) _ (bv j hj) hlt)).elim
    apply le_of_lt (H _ (bv j hj) _ (bv i hi) _)
    rw [ky i hi, kv j hj, ite_eq_right hn] at hlt
    rw [kv j hj, kv i hi, ite_eq_right hn]
    split_ifs at * <;> omega
  · ext i
    simp only [before, mem_filter, mem_range]
    by_cases hi : i ∈ S
    · have hb := hS i hi
      exact iff_of_true ⟨hb, H _ (bv i hb) _ (by omega)
        (by rw [kv i hb, h1, ite_eq_left hi]; decide)⟩ hi
    · exact iff_of_false (fun ⟨hb, ht⟩ => ht.not_gt (H _ (by omega) _ (bv i hb)
        (by rw [h1, kv i hb, ite_eq_right hi]; omega))) hi
  · apply filter_congr
    intro j hj
    have hb := bz j (mem_range.mp hj)
    cases he : inside S (g.edge j) with
    | false =>
      exact iff_of_true (H _ (by omega) _ hb (by rw [h1, kz, he]; simp; omega)).le rfl
    | true =>
      exact iff_of_false (H _ hb _ (by omega) (by rw [h1, kz, he]; simp)).not_ge (by decide)


private theorem partition (S : Finset ℕ) :
    (g.es.filter (inside S)).length + (g.bad S).card = g.es.length := by
  have he : (List.range g.es.length).map g.edge = g.es := by
    apply List.ext_getElem
    · simp
    · intro i _ hi
      simp [edge, List.getElem?_eq_getElem hi]
  conv_lhs => lhs; arg 1; arg 2; rw [← he]
  rw [List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter]
  have hb : g.bad S = (range g.es.length).filter fun i => ¬(inside S ∘ g.edge) i := by
    ext
    simp [bad]
  rw [hb, List.toFinset_range, card_filter_add_card_filter_not, card_range]

private def feasible := DensestKSubgraph.DensestKSubgraphFeasible (g.n, g.es, g.k, g.m)

private theorem correct (h : g.Valid) (hk : g.k ≤ g.n) (hm : g.m ≤ g.es.length) :
    g.feasible ↔ StorageTimeSequencingFeasible g.inst := by
  constructor
  · rintro ⟨S, hS, hs, E, hE, hlen, hmem⟩
    change S.card = g.k at hs
    change g.m ≤ E.length at hlen
    have hf : E.filter (inside S) = E := List.filter_eq_self.mpr fun e he => by
      simpa [inside] using hmem e he
    have ht := (hE.filter (inside S)).length_le
    rw [hf] at ht
    change E.length ≤ (g.es.filter (inside S)).length at ht
    have hb : (g.bad S).card ≤ g.es.length - g.m := by have := g.partition S; omega
    obtain ⟨q, hq, ho, hT, hB, hM⟩ := g.build h S hS
    refine ⟨q, hq, (g.ordered_iff _).mpr ho, ?_⟩
    obtain ⟨hc, -, hu⟩ := g.bounds hq ho
    rw [hB, hs] at hc
    specialize hu hT
    have hl : (g.late q.idxOf).card = g.r := by unfold r; omega
    rw [hB, hs, hl, hM] at hu
    change _ ≤ g.bound
    unfold bound
    exact hu.trans (by gcongr)
  · rintro ⟨q, hq, horder, hc⟩
    have ho := (g.ordered_iff q.idxOf).mp horder
    obtain ⟨hs, hl, -⟩ := g.bounds hq ho
    obtain ⟨he, hb⟩ := g.cutoff hk hs (hl.trans hc)
    let S := g.before q.idxOf
    have sub : g.bad S ⊆ g.missed q.idxOf := by
      intro j hj
      obtain ⟨hj, hf⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨hj, ?_⟩
      by_contra! hlt
      have hh := h j (mem_range.mp hj)
      have ht := ho.2.2 j (mem_range.mp hj)
      have he' : inside S (g.edge j) = true := decide_eq_true
        ⟨mem_filter.mpr ⟨mem_range.mpr hh.1, ht.1.trans hlt⟩,
          mem_filter.mpr ⟨mem_range.mpr hh.2.1, ht.2.1.trans hlt⟩⟩
      simp [he'] at hf
    refine ⟨S, fun i hi => mem_range.mp (mem_filter.mp hi).1, he,
      g.es.filter (inside S), List.filter_sublist, ?_, ?_⟩
    · change g.m ≤ _
      have := g.partition S
      have := card_le_card sub
      omega
    · intro e he'
      exact of_decide_eq_true (List.mem_filter.mp he').2

end Gadget
open ComplexityTheory Computability Turing Function TM2Program
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private abbrev Bits := List Bool

/-! ### Polynomial-time loops -/

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyIter {f : Bits → Bits} (hf : IsPolyTime f) (c : ℕ)
    (h : ∀ x, (f x).length ≤ x.length + c) :
    IsPolyTime (fun x => f^[(bitEncode x).length + 1] x) :=
  IsPolyTime.iterate hf (3 * c) fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := h x
    omega

-- Delete one bit of the reserve for each bit emitted.
private def trim (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem trim_run (a b : Bits) (k : ℕ) (hk : a.length ≤ k) :
    afterFrame (trim^[k] (delimit a ++ b)) = b.drop a.length := by
  induction a generalizing b k with
  | nil =>
    rw [iterate_fixed (show trim (delimit [] ++ b) = delimit [] ++ b by simp [trim])]
    simp
  | cons x a ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [iterate_succ_apply, show trim (delimit (x :: a) ++ b) = delimit a ++ b.tail by
        simp [trim], ih _ _ (by simpa using hk)]
      simp

private theorem polyDrop {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (b x).drop (a x).length) := by
  have ht : IsPolyTime trim := polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := polyIter ht 1 fun s => by
    have := length_frames s
    unfold trim
    split
    · omega
    simp only [List.length_append, length_delimit, List.length_tail]
    omega
  convert ((polyPack ha hb).comp hi).comp polyAfterFrame using 2 with x
  exact (trim_run _ _ _ (by
    rw [length_bitEncode_bits, List.length_append, length_delimit]
    omega)).symm

private def unary (i : ℕ) : Bits := List.replicate i false

private def collect (f : Bits → Bits) (n : ℕ) (x : Bits) : Bits :=
  (List.range n).flatMap fun i => f (delimit (unary i) ++ x)

-- The state stores a unary countdown, the unchanged context, a reserve and the output.
private def state (c x p a : Bits) : Bits := delimit c ++ (delimit x ++ (delimit p ++ a))

private def step (f : Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let x := firstFrame (afterFrame s)
  let p := firstFrame (afterFrame (afterFrame s))
  let a := afterFrame (afterFrame (afterFrame s))
  let y := f (delimit c.tail ++ x)
  if c.isEmpty then s else
    if decide (y.length ≤ p.length) then state c.tail x (p.drop y.length) (y ++ a) else s

private theorem polyStep {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (step f) := by
  have hc := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hp := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hy := (polyPack hc hx).comp hf
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyIte ((polyPair hp hy).comp polyLengthLe)
      (polyPack hc (polyPack hx (polyPack (polyDrop hy hp) (polyAppend hy ha)))) polyId)

private theorem length_step (f : Bits → Bits) (s : Bits) :
    (step f s).length ≤ s.length + 3 := by
  have := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  simp only [step, decide_eq_true_eq]
  split
  · omega
  split
  · simp only [state, List.length_append, length_delimit, List.length_tail, List.length_drop]
    omega
  · omega

private def outPart (s : Bits) := afterFrame (afterFrame (afterFrame s))

private theorem step_run (f : Bits → Bits) (x : Bits) (m : ℕ) (n k : ℕ) (p a : Bits)
    (hf : ∀ i < n, (f (delimit (unary i) ++ x)).length ≤ m)
    (hp : n * m ≤ p.length) (hk : n ≤ k) :
    outPart ((step f)^[k] (state (unary n) x p a)) = collect f n x ++ a := by
  induction n generalizing k p a with
  | zero =>
    rw [iterate_fixed (show step f (state (unary 0) x p a) = state (unary 0) x p a by
      simp [step, state, unary])]
    simp [outPart, state, collect]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      let y := f (delimit (unary n) ++ x)
      have hy : y.length ≤ m := hf n (by omega)
      rw [Nat.succ_mul] at hp
      have h : y.length ≤ p.length := by omega
      have hs : step f (state (unary (n + 1)) x p a) =
          state (unary n) x (p.drop y.length) (y ++ a) := by
        rw [show unary (n + 1) = false :: unary n from List.replicate_succ]
        simp [step, state, ← show y = f (delimit (unary n) ++ x) from rfl, h]
      rw [iterate_succ_apply, hs, ih _ _ _ (fun i hi => hf i (by omega))
        (by rw [List.length_drop]; omega) (by omega)]
      simp [collect, List.range_succ, y]

private theorem polyCollect {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => collect f (firstFrame s).length (afterFrame s)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let r := Polynomial.X * q.comp (Polynomial.X + 1)
  have hu : IsPolyTime (fun x : Bits => unary x.length) := by
    simpa [unary] using polySize Polynomial.X
  have hinit := polyPack (polyFirstFrame.comp hu)
    (polyPack polyAfterFrame (polyPack (polySize r) (polyConst [])))
  have hi := polyIter (polyStep hf) 3 (length_step f)
  convert (hinit.comp hi).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
    using 2 with s
  symm
  have hs := length_frames s
  refine (step_run f (afterFrame s) (q.eval (s.length + 1)) (firstFrame s).length
    _ (unary (r.eval s.length)) [] ?_ ?_ ?_).trans (List.append_nil _)
  · intro i hi
    apply (hq _).trans
    apply TM2Composition.eval_mono
    simp only [List.length_append, length_delimit, unary, List.length_replicate]
    omega
  · simp only [unary, List.length_replicate, r, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ (by omega)
  · simp only [length_bitEncode_bits, List.length_append, length_delimit, unary,
      List.length_replicate, comp_apply]
    omega

private theorem polyNumber : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  let c := PolynomialEncoding.UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

private theorem unary_add (a b : ℕ) : unary (a + b) = unary a ++ unary b := List.replicate_add ..

private theorem flatMap_unary (l : List ℕ) (c : ℕ) :
    l.flatMap (fun _ => unary c) = unary (l.length * c) := by
  induction l with
  | nil => simp [unary]
  | cons a l ih => rw [List.flatMap_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm,
      unary_add]

private theorem polyLoop {f a b : Bits → Bits} (hf : IsPolyTime f) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun x => collect f (a x).length (b x) := by
  have h := (polyPack ha hb).comp (polyCollect hf)
  simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using h


/- Polynomial-time computations on a family of valid inputs. The witness runs in
polynomial time on every string, including strings outside the family. -/
private def Code {α : Type} (x v : α → Bits) :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ i, f (x i) = v i

private def Fast {α : Type} (x : α → Bits) (n : α → ℕ) := Code x fun i => unary (n i)

private def ctx {α : Type} (x : α → Bits) (n : α → ℕ) (i : (a : α) × Fin (n a)) :=
  delimit (unary i.2.val) ++ x i.1

variable {α : Type} {x v u : α → Bits} {n m : α → ℕ}

private theorem Code.cat (h : Code x v) (g : Code x u) : Code x (fun i => v i ++ u i) := by
  obtain ⟨_, hf, ef⟩ := h
  obtain ⟨_, hg, eg⟩ := g
  exact ⟨_, polyAppend hf hg, by simp [ef, eg]⟩

private theorem Code.frame (h : Code x v) : Code x (fun i => delimit (v i)) := by
  obtain ⟨_, hf, ef⟩ := h
  exact ⟨_, hf.comp polyDelimit, by simp [ef]⟩

private theorem Code.pair {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ]
    {a : α → β} {b : α → γ} (ha : Code x fun i => bitEncode (a i))
    (hb : Code x fun i => bitEncode (b i)) :
    Code x fun i => bitEncode (a i, b i) := ha.frame.cat hb

private theorem Code.fst (h : Code x v) : Code x fun i => firstFrame (v i) := by
  obtain ⟨_, hf, ef⟩ := h
  exact ⟨_, hf.comp polyFirstFrame, by simp [ef]⟩

private theorem Code.snd (h : Code x v) : Code x fun i => afterFrame (v i) := by
  obtain ⟨_, hf, ef⟩ := h
  exact ⟨_, hf.comp polyAfterFrame, by simp [ef]⟩

private theorem Code.lift (n : α → ℕ) (h : Code x v) :
    Code (ctx x n) fun i => v i.1 := by
  obtain ⟨_, hf, ef⟩ := h
  exact ⟨_, polyAfterFrame.comp hf, by simp [ctx, ef]⟩

private theorem Fast.index (x : α → Bits) (n : α → ℕ) :
    Fast (ctx x n) fun i => i.2.val :=
  ⟨_, polyFirstFrame, by simp [ctx]⟩

private theorem Fast.lift (n : α → ℕ) (h : Fast x m) :
    Fast (ctx x n) fun i => m i.1 := Code.lift n h

private theorem Fast.const (x : α → Bits) (k : ℕ) : Fast x (fun _ => k) :=
  ⟨_, polyConst (unary k), fun _ => rfl⟩

private theorem Fast.add (h : Fast x n) (g : Fast x m) :
    Fast x (fun i => n i + m i) := by
  unfold Fast
  simp only [unary_add]
  exact Code.cat h g

private theorem Fast.sub (h : Fast x n) (g : Fast x m) :
    Fast x (fun i => n i - m i) := by
  obtain ⟨_, hf, ef⟩ := h
  obtain ⟨_, hg, eg⟩ := g
  exact ⟨_, polyDrop hg hf, by simp [ef, eg, unary]⟩

private theorem Fast.bin (h : Fast x n) : Code x (fun i => bitEncode (n i)) := by
  obtain ⟨_, hf, ef⟩ := h
  exact ⟨_, hf.comp polyNumber, by simp [ef, unary]⟩

private theorem Fast.loop (h : Fast x n) {F : α → ℕ → Bits}
    (hf : Code (ctx x n) fun i => F i.1 i.2.val) :
    Code x fun i => (List.range (n i)).flatMap (F i) := by
  obtain ⟨_, ha, ea⟩ := h
  obtain ⟨_, hb, eb⟩ := hf
  refine ⟨_, polyLoop hb ha polyId, fun i => ?_⟩
  simp only [ea, unary, List.length_replicate, collect]
  apply List.flatMap_congr
  intro j hj
  exact eb ⟨i, j, List.mem_range.mp hj⟩

private theorem Fast.mul (h : Fast x n) (g : Fast x m) :
    Fast x (fun i => n i * m i) := by
  have t := h.loop (F := fun i _ => unary (m i)) (g.lift n)
  unfold Fast
  convert t using 2 with i
  rw [flatMap_unary, List.length_range]

private theorem lookup_unary (a b : ℕ) (h : a < b) :
    (List.range b).flatMap (fun i => if i = a then unary i else []) = unary a := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases he : b = a
    · subst b
      have hn : (List.range a).flatMap (fun i => if i = a then unary i else []) = [] := by
        simp only [List.flatMap_eq_nil_iff, List.mem_range]
        intro i hi
        simp [hi.ne]
      simp [hn]
    · simp [he, ih (by omega)]

private theorem Fast.read (h : Fast x n) (g : Code x fun i => bitEncode (m i))
    (hb : ∀ i, m i < n i) : Fast x m := by
  have hi := (Fast.index x n).bin
  obtain ⟨_, hf, ef⟩ := hi
  obtain ⟨_, hg, eg⟩ := g.lift n
  have t : Code (ctx x n) fun i => if i.2.val = m i.1 then unary i.2.val else [] := by
    refine ⟨_, polyIte (polyNatEq hf hg) polyFirstFrame (polyConst []), fun i => ?_⟩
    simp only [ef, eg, BinaryNatEncoding.bitEncode_nat, decode_encodeNat, decide_eq_true_eq]
    simp [ctx]
  have h' := h.loop (F := fun i j => if j = m i then unary j else []) t
  unfold Fast
  convert h' using 2 with i
  exact (lookup_unary _ _ (hb i)).symm

private theorem Fast.size {es : α → List (ℕ × ℕ)} (h : Fast x n)
    (g : Code x fun i => bitEncode (es i)) (hb : ∀ i, (es i).length < n i) :
    Fast x fun i => (es i).length := by
  obtain ⟨_, hf, ef⟩ := (Fast.index x n).bin
  obtain ⟨_, hg, eg⟩ := g.lift n
  have t : Code (ctx x n) fun i => if i.2.val = (es i.1).length then unary i.2.val else [] := by
    refine ⟨_, polyIte (polyFrameCountEq hf hg) polyFirstFrame (polyConst []), fun i => ?_⟩
    simp only [ef, eg, frameCountEq_decode (bitDecode_bitEncode _),
      BinaryNatEncoding.bitEncode_nat, decode_encodeNat, decide_eq_true_eq]
    simp [ctx, eq_comm]
  have h' := h.loop (F := fun i j => if j = (es i).length then unary j else []) t
  unfold Fast
  convert h' using 2 with i
  exact (lookup_unary _ _ (hb i)).symm


private theorem Code.cons {β : Type} [BitstringEncoding β] {a : α → β} {b : α → List β}
    (ha : Code x fun i => bitEncode (a i)) (hb : Code x fun i => bitEncode (b i)) :
    Code x fun i => bitEncode (a i :: b i) := ha.frame.cat hb

private theorem Code.nil (x : α → Bits) (β : Type) [BitstringEncoding β] :
    Code x fun _ => bitEncode ([] : List β) := ⟨_, polyConst [], fun _ => rfl⟩

private theorem enc_append {β : Type} [BitstringEncoding β] (a b : List β) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  change (((a ++ b).map bitEncode).map delimit).flatten = _
  rw [List.map_append, List.map_append, List.flatten_append]
  rfl

private theorem Code.append {β : Type} [BitstringEncoding β] {a b : α → List β}
    (ha : Code x fun i => bitEncode (a i)) (hb : Code x fun i => bitEncode (b i)) :
    Code x fun i => bitEncode (a i ++ b i) := by
  simp only [enc_append]
  exact ha.cat hb

private theorem Fast.rows {β : Type} [BitstringEncoding β] (h : Fast x n)
    {F : α → ℕ → List β} (hf : Code (ctx x n) fun i => bitEncode (F i.1 i.2.val)) :
    Code x fun i => bitEncode ((List.range (n i)).flatMap (F i)) := by
  have he (l : List ℕ) (i : α) : bitEncode (l.flatMap (F i)) =
      l.flatMap (fun j => bitEncode (F i j)) := by
    induction l with
    | nil => rfl
    | cons j l ih => rw [List.flatMap_cons, enc_append, ih, List.flatMap_cons]
  simp only [he]
  exact h.loop (F := fun i j => bitEncode (F i j)) hf

private theorem Fast.rep (h : Fast x n) (g : Fast x m) :
    Code x fun i => bitEncode (List.replicate (n i) (m i)) := by
  have he (l : List ℕ) (i : α) : l.flatMap (fun _ => [m i]) = List.replicate l.length (m i) := by
    induction l with
    | nil => rfl
    | cons j l ih => simp [ih, List.replicate_succ]
  have t := h.rows (F := fun i _ => [m i]) (((g.lift n).bin).cons (Code.nil _ ℕ))
  simpa only [he, List.length_range] using t

private theorem Fast.triple {k : α → ℕ} (h : Fast x n) (g : Fast x m) (w : Fast x k) :
    Code x fun i => bitEncode (n i, m i, k i) := h.bin.pair (g.bin.pair w.bin)

private theorem Code.atEdge {es : α → List (ℕ × ℕ)} (h : Code x fun i => bitEncode (es i))
    (hn : Fast x n) (hb : ∀ i, n i < (es i).length) :
    Code x fun i => bitEncode ((es i).getD (n i) (0, 0)) := by
  obtain ⟨_, hf, ef⟩ := h
  obtain ⟨_, hg, eg⟩ := hn.bin
  refine ⟨_, polyFrameAt hg hf, fun i => ?_⟩
  rw [eg, ef, frameAt]
  change (match undelimitBlocks (((es i).map bitEncode).map delimit).flatten with
    | some bs => bs.getD (decodeNat (bitEncode (n i))) []
    | none => []) = _
  rw [undelimitBlocks_flatten_delimit]
  simp [decode_encodeNat, List.getD, hb i]

private theorem Code.left {a : α → ℕ × ℕ} (h : Code x fun i => bitEncode (a i)) :
    Code x fun i => bitEncode (a i).1 := by
  change Code x (fun i => delimit (bitEncode (a i).1) ++ bitEncode (a i).2) at h
  simpa only [firstFrame_delimit] using h.fst

private theorem Code.right {a : α → ℕ × ℕ} (h : Code x fun i => bitEncode (a i)) :
    Code x fun i => bitEncode (a i).2 := by
  change Code x (fun i => delimit (bitEncode (a i).1) ++ bitEncode (a i).2) at h
  simpa only [afterFrame_delimit] using h.snd

private theorem emit {G : α → Gadget} (hv : ∀ i, (G i).Valid)
    (hn : Fast x fun i => (G i).n) (hk : Fast x fun i => (G i).k)
    (hm : Fast x fun i => (G i).m) (hl : Fast x fun i => (G i).es.length)
    (he : Code x fun i => bitEncode (G i).es) :
    Code x fun i => bitEncode (G i).inst := by
  have one := Fast.const x 1
  have two := Fast.const x 2
  have hr := hn.sub hk
  have ha := (two.mul hr).add one
  have noise := (ha.add (two.mul hn)).mul (one.add (hn.add hl))
  have big := (hl.add one).mul (noise.add one)
  have small := (one.add (hn.mul big)).add (hn.add hl)
  have w := (hl.mul small).add one
  have long := w.mul (noise.add one)
  have base := w.mul (((ha.add (two.mul hn)).mul long).add
    (big.mul ((ha.mul hk).add (hr.mul (hr.add one)))))
  have bound := (base.add ((hl.sub hm).mul long)).add (long.sub one)
  have lens := one.bin.cons (long.bin.cons ((hn.rep big).append ((hn.add hl).rep one)))
  have vr : Code x fun i => bitEncode ((List.range (G i).n).flatMap (G i).vr) := by
    apply hn.rows (F := fun i => (G i).vr)
    let N := fun i => (G i).n
    have j := Fast.index x N
    have v := (two.lift N).add j
    have y := ((two.add hn).lift N).add j
    have zero := Fast.const (ctx x N) 0
    exact (zero.triple v zero).cons ((v.triple y zero).cons
      (((one.lift N).triple y ((two.mul w).lift N)).cons (Code.nil _ _)))
  have er : Code x fun i => bitEncode ((List.range (G i).es.length).flatMap (G i).er) := by
    apply hl.rows (F := fun i => (G i).er)
    let L := fun i => (G i).es.length
    have j := Fast.index x L
    have z := (((two.add hn).add hn).lift L).add j
    have edge := (he.lift L).atEdge j (fun i => i.2.isLt)
    have l := (hn.lift L).read edge.left (fun i => (hv i.1 _ i.2.isLt).1)
    have r := (hn.lift L).read edge.right (fun i => (hv i.1 _ i.2.isLt).2.1)
    have zero := Fast.const (ctx x L) 0
    exact (((two.lift L).add l).triple z zero).cons
      ((((two.lift L).add r).triple z zero).cons
      ((zero.triple z (one.lift L)).cons (Code.nil _ _)))
  exact lens.pair ((((Fast.const x 0).triple one (ha.mul w)).cons (vr.append er)).pair bound.bin)

private theorem Code.self (x : α → Bits) : Code x x := ⟨_, polyId, fun _ => rfl⟩

private theorem Code.const (x : α → Bits) (c : Bits) : Code x fun _ => c :=
  ⟨_, polyConst c, fun _ => rfl⟩

private theorem Code.congr (h : Code x v) (e : ∀ i, v i = u i) : Code x u := by
  obtain ⟨f, hf, ef⟩ := h
  exact ⟨f, hf, fun i => (ef i).trans (e i)⟩

private theorem Code.restrict (c : α → Prop) (h : Code x v) :
    Code (fun i : {i // c i} => x i) fun i => v i := by
  obtain ⟨f, hf, ef⟩ := h
  exact ⟨f, hf, fun i => ef i⟩

private theorem Code.cond {a b : α → ℕ} (ha : Code x fun i => bitEncode (a i))
    (hb : Code x fun i => bitEncode (b i)) (h1 : Code x v) (h2 : Code x u) :
    Code x fun i => if a i < b i then v i else u i := by
  obtain ⟨_, hfa, ea⟩ := ha
  obtain ⟨_, hfb, eb⟩ := hb
  obtain ⟨_, hf1, e1⟩ := h1
  obtain ⟨_, hf2, e2⟩ := h2
  refine ⟨_, polyIte (polyNatLt hfa hfb) hf1 hf2, fun i => ?_⟩
  simp [ea, eb, e1, e2, BinaryNatEncoding.bitEncode_nat, decode_encodeNat]

private theorem Code.select {c : α → Prop} [DecidablePred c]
    (hc : Code x fun i => if c i then [true] else [])
    (h1 : Code (fun i : {i // c i} => x i) fun i => v i) (h2 : Code x u) :
    Code x fun i => if c i then v i else u i := by
  obtain ⟨_, hfc, ec⟩ := hc
  obtain ⟨_, hf1, e1⟩ := h1
  obtain ⟨_, hf2, e2⟩ := h2
  refine ⟨_, polyIte (hfc.comp polyIsEmpty) hf2 hf1, fun i => ?_⟩
  by_cases h : c i
  · simpa [ec, h] using e1 ⟨i, h⟩
  · simp [ec, h, e2]

private theorem Fast.restrict (c : α → Prop) (h : Fast x n) :
    Fast (fun i : {i // c i} => x i) fun i => n i := Code.restrict c h

private theorem Fast.len (h : Code x v) : Fast x fun i => (v i).length := by
  have hu : IsPolyTime (fun s : Bits => unary s.length) := by
    simpa [unary] using polySize Polynomial.X
  obtain ⟨_, hf, ef⟩ := h
  exact ⟨_, hf.comp hu, by simp [ef]⟩

private theorem Code.pfst {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ]
    {a : α → β × γ} (h : Code x fun i => bitEncode (a i)) :
    Code x fun i => bitEncode (a i).1 := by
  change Code x (fun i => delimit (bitEncode (a i).1) ++ bitEncode (a i).2) at h
  simpa only [firstFrame_delimit] using h.fst

private theorem Code.psnd {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ]
    {a : α → β × γ} (h : Code x fun i => bitEncode (a i)) :
    Code x fun i => bitEncode (a i).2 := by
  change Code x (fun i => delimit (bitEncode (a i).1) ++ bitEncode (a i).2) at h
  simpa only [afterFrame_delimit] using h.snd

/-! ### From CLIQUE instances to storage-time instances -/

/-- CLIQUE data `(k, n, bits)` with one bit for each vertex pair. -/
private abbrev KG := {p : ℕ × ℕ × List Bool // p.2.2.length = (Karp.pairs p.2.1).length}

private def dks (p : KG) : Gadget :=
  ⟨p.1.2.1, edgesOfBits p.1.2.1 p.1.2.2, p.1.1, p.1.1.choose 2⟩

private def input (p : KG) : Bits :=
  delimit (Karp.encodeKG p.1.1 p.1.2.1 p.1.2.2) ++
    bitEncode ((dks p).n, (dks p).es, (dks p).k, (dks p).m)

private def Good (p : KG) : Prop := p.1.1 ≤ p.1.2.1 ∧ p.1.1.choose 2 ≤ (dks p).es.length

private instance : DecidablePred Good := fun p => by unfold Good; infer_instance

private def noInst : Bits := bitEncode (([], [], 0) : StorageTimeSequencingInstance)

private def out (p : KG) : Bits := if Good p then bitEncode (dks p).inst else noInst

private theorem mem_edges {n : ℕ} {bits : List Bool} {e : ℕ × ℕ}
    (he : e ∈ edgesOfBits n bits) : e.1 < e.2 ∧ e.2 < n := by
  simp only [edgesOfBits, DensestKSubgraph.Internal.markedEdges, List.mem_filterMap] at he
  obtain ⟨⟨e', b⟩, hm, hb⟩ := he
  cases b
  · simp at hb
  · simp only [ite_true, Option.some.injEq] at hb
    subst hb
    exact Karp.mem_pairs.mp (List.of_mem_zip hm).1

private theorem length_edges (n : ℕ) (bits : List Bool) :
    (edgesOfBits n bits).length ≤ bits.length := by
  unfold edgesOfBits DensestKSubgraph.Internal.markedEdges
  exact (List.length_filterMap_le _ _).trans (by simp)

private theorem dks_valid (p : KG) : (dks p).Valid := by
  intro i hi
  have hm : (dks p).edge i ∈ (dks p).es := by
    rw [Gadget.edge, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have := mem_edges hm
  exact ⟨this.1.trans this.2, this.2, this.1.ne⟩

private theorem code_out : Code input out := by
  have one := Fast.const input 1
  have hy : Code input fun p => bitEncode ((dks p).n, (dks p).es, (dks p).k, (dks p).m) :=
    ⟨afterFrame, polyAfterFrame, fun p => by simp [input]⟩
  have nb := hy.pfst
  have eb := hy.psnd.pfst
  have kb := hy.psnd.psnd.pfst
  have mb := hy.psnd.psnd.psnd
  have lx : Fast input fun p => (Karp.encodeKG p.1.1 p.1.2.1 p.1.2.2).length :=
    Fast.len ⟨firstFrame, polyFirstFrame, fun p => by simp [input]⟩
  have le := (lx.add one).size eb fun p => by
    have := length_edges p.1.2.1 p.1.2.2
    simp only [dks, Karp.encodeKG, List.length_append, List.length_replicate,
      List.length_cons] at this ⊢
    omega
  have guard : Code input fun p => if Good p then [true] else [] := by
    refine (Code.cond nb kb (Code.const _ []) (Code.cond le.bin mb (Code.const _ [])
      (Code.const _ [true]))).congr fun p => ?_
    dsimp only [Good, dks]
    by_cases h1 : p.1.2.1 < p.1.1
    · simp only [h1, ↓reduceIte]
      exact (ite_eq_right_iff.mpr fun h => absurd h.1 (by omega)).symm
    by_cases h2 : (edgesOfBits p.1.2.1 p.1.2.2).length < p.1.1.choose 2
    · simp only [h1, h2, ↓reduceIte]
      exact (ite_eq_right_iff.mpr fun h => absurd h.2 (by omega)).symm
    · simp only [h1, h2, ↓reduceIte]
      exact (ite_eq_left_iff.mpr fun h => absurd ⟨by omega, by omega⟩ h).symm
  let c := Good
  have nS := ((lx.add (Fast.const _ 2)).restrict c).read (nb.restrict c) fun p => by
    simp only [dks, Karp.encodeKG, List.length_append, List.length_replicate, List.length_cons]
    omega
  have kS := (nS.add (Fast.const _ 1)).read (kb.restrict c) fun p => by
    have := p.2.1
    simp only [dks]
    omega
  have lS := le.restrict c
  have mS := (lS.add (Fast.const _ 1)).read (mb.restrict c) fun p => by
    have := p.2.2
    simp only [dks] at this ⊢
    omega
  have hS := emit (G := fun p : {p // c p} => dks p.1) (fun p => dks_valid p.1) nS kS mS lS
    (eb.restrict c)
  exact Code.select guard hS (Code.const _ noInst)

private theorem noInst_no : storageTimeSequencingDec noInst = false := by
  simp [storageTimeSequencingDec, noInst, bitDecode_bitEncode, WellFormed]

private theorem out_correct (p : KG) :
    cliqueDec (Karp.encodeKG p.1.1 p.1.2.1 p.1.2.2) = storageTimeSequencingDec (out p) := by
  have hc : cliqueDec (Karp.encodeKG p.1.1 p.1.2.1 p.1.2.2) = true ↔ (dks p).feasible := by
    change Karp.kgDec _ _ = true ↔ _
    rw [Karp.kgDec_encodeKG_eq_true, Gadget.feasible, dks, feasible_edges_iff p.2]
    exact and_iff_right p.2
  unfold out
  split_ifs with hg
  · classical
    simp only [storageTimeSequencingDec, bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, hc, decide_eq_true_eq]
    exact (Gadget.correct _ (dks_valid p) hg.1 hg.2).trans
      (and_iff_right (Gadget.wf _ (dks_valid p))).symm
  · rw [noInst_no, Bool.eq_false_iff]
    intro h
    obtain ⟨S, hS, hs, E, hE, hm, -⟩ := hc.mp h
    refine hg ⟨?_, hm.trans hE.length_le⟩
    have := Finset.card_le_card (show S ⊆ Finset.range p.1.2.1 from
      fun v hv => Finset.mem_range.mpr (hS v hv))
    simp only [Finset.card_range] at this
    change S.card = p.1.1 at hs
    omega

private def finalMap (f : Bits → Bits) (x : Bits) : Bits :=
  if (cliqueToDensest x).isEmpty then noInst else f (delimit x ++ cliqueToDensest x)

private theorem finalMap_correct {f : Bits → Bits} (ef : ∀ p, f (input p) = out p) (x : Bits) :
    cliqueDec x = storageTimeSequencingDec (finalMap f x) := by
  have hnil : cliqueToDensest x = [] → cliqueDec x = storageTimeSequencingDec (finalMap f x) := by
    intro h
    rw [cliqueDec_eq_densestKSubgraphDec, finalMap, h]
    simp only [List.isEmpty_nil, ↓reduceIte, noInst_no]
    rfl
  cases hx : decodeKG x with
  | none => exact hnil (by simp [cliqueToDensest, hx])
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    by_cases hl : bits.length = (Karp.pairs n).length
    · have he : cliqueToDensest x = bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by
        simp [cliqueToDensest, hx, hl]
      rw [Karp.decodeKG_eq_some_iff] at hx
      subst hx
      have hne : (cliqueToDensest (Karp.encodeKG k n bits)).isEmpty = false := by
        rw [he]
        change (delimit _ ++ _).isEmpty = false
        rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff, ← List.length_eq_zero_iff]
        simp
      rw [finalMap, hne, he]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (out_correct ⟨(k, n, bits), hl⟩).trans (congrArg _ (ef ⟨(k, n, bits), hl⟩).symm)
    · exact hnil (by simp [cliqueToDensest, hx, hl])

private theorem reduction : PolyManyOneRed Cslib.CookLevin.satDec storageTimeSequencingDec := by
  obtain ⟨r, hr, er⟩ := satDec_polyManyOneRed_cliqueDec
  obtain ⟨f, hf, ef⟩ := code_out
  have ht := isPolyTime_cliqueToDensest
  exact ⟨fun x => finalMap f (r x), hr.comp (polyIte (ht.comp polyIsEmpty) (polyConst noInst)
    ((polyPack polyId ht).comp hf)), fun x => (er x).trans (finalMap_correct ef (r x))⟩

end Helpers

end MetaMathlibExt.Complexity.NPComplete.StorageTimeSequencing

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StorageTimeSequencing

/-- **SAT reduces to STORAGE-TIME SEQUENCING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM STORAGE-TIME SEQUENCING; Rao
and Richa (2005); Garey and Johnson (1979), [GT43] (special case). -/
public theorem satDec_polyManyOneRed_storageTimeSequencing :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec storageTimeSequencingDec
    := reduction

end MetaMathlibExt.Complexity.NPComplete.StorageTimeSequencing
