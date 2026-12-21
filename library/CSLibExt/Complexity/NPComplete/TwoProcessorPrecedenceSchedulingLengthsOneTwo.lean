/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwoMemNP
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Fintype.EquivFin

/-!
# SAT reduces to two-processor precedence scheduling with lengths one and two

`satDec_polyManyOneRed_twoProcessorPrecedenceSchedulingLengthsOneTwo` uses a chain
that occupies one processor throughout. On the other processor, fixed unit tasks
separate a row of isolated slots. Only vertex tasks fit these slots. Each edge
task takes two slots and must follow both endpoints.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwo

open PrecedenceConstrainedScheduling (PrecedenceConstrainedSchedulingInstance
  PrecedenceConstrainedSchedulingFeasible Task taskLength Prec running)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode polySize)
open DensestKSubgraph (DensestKSubgraphFeasible)

section Helpers

private abbrev Bits := List Bool

private structure Plan where
  n : ℕ
  m : ℕ
  k : ℕ
  q : ℕ
  edge : ℕ → ℕ × ℕ

namespace Plan

private def cut (p : Plan) := p.k + 2 * p.q
private def gap (p : Plan) := p.n - p.k
private def tailStart (p : Plan) := p.cut + 2 * p.gap + 1
private def deadline (p : Plan) := p.tailStart + 2 * (p.m - p.q)
private def base (p : Plan) := p.deadline + p.gap + 1
private def mid (p : Plan) := p.base + p.n
private def total (p : Plan) := p.mid + p.m
private def stamp (p : Plan) (i : ℕ) :=
  if i < p.deadline then i else p.cut + 2 * (i - p.deadline)
private def dur (p : Plan) (i : ℕ) : ℕ := if i < p.mid then 1 else 2

private def clocks (p : Plan) :=
  (List.range p.base).flatMap fun i => (List.range p.base).flatMap fun j =>
    if p.stamp i < p.stamp j then [(i, j)] else []

private def links (p : Plan) :=
  (List.range p.m).flatMap fun j =>
    [(p.base + (p.edge j).1, p.mid + j), (p.base + (p.edge j).2, p.mid + j)]

private def inst (p : Plan) : PrecedenceConstrainedSchedulingInstance :=
  (List.replicate p.mid 1 ++ List.replicate p.m 2, 2, p.clocks ++ p.links, p.deadline)

private def Bounded (p : Plan) := ∀ j < p.m, (p.edge j).1 < p.n ∧ (p.edge j).2 < p.n

private def Select (p : Plan) :=
  ∃ S E : Finset ℕ, (∀ i ∈ S, i < p.n) ∧ S.card = p.k ∧
    (∀ j ∈ E, j < p.m) ∧ E.card = p.q ∧
    ∀ j ∈ E, (p.edge j).1 ∈ S ∧ (p.edge j).2 ∈ S

private theorem size (p : Plan) : p.inst.1.length = p.total := by simp [inst, total]

private theorem duration (p : Plan) (i : Task p.inst) : taskLength p.inst i = p.dur i := by
  unfold taskLength
  rw [List.get_eq_getElem]
  simp only [inst, dur]
  split
  · rw [List.getElem_append_left (by simpa), List.getElem_replicate]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]

private theorem rel (p : Plan) (i j : ℕ) : (i,j) ∈ p.inst.2.2.1 ↔
    (i < p.base ∧ j < p.base ∧ p.stamp i < p.stamp j) ∨
    ∃ e < p.m, (p.base + (p.edge e).1 = i ∨ p.base + (p.edge e).2 = i) ∧ p.mid + e = j := by
  simp only [inst, List.mem_append, clocks, links, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  simp [apply_ite (fun l => (i,j) ∈ l)]
  grind

private theorem wf (p : Plan) (hb : p.Bounded) : WellFormed p.inst := by
  have bounds {i j : ℕ} (h : (i,j) ∈ p.inst.2.2.1) :
      i < p.mid ∧ j < p.total ∧ (i < p.base ↔ j < p.base) := by
    rcases (p.rel i j).mp h with h | ⟨e, he, h, rfl⟩
    · unfold total mid
      omega
    · have := hb e he
      unfold total mid
      omega
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · simp [inst, List.mem_replicate]
    grind
  · rintro ⟨i,j⟩ h
    rw [p.size]
    exact ⟨(bounds h).1.trans_le (Nat.le_add_right _ _), (bounds h).2.1⟩
  · refine { irrefl := ?_, trans := ?_ }
    · intro i hi
      have h := (bounds hi).1
      rcases (p.rel _ _).mp hi with h | ⟨e, _, _, he⟩
      · exact lt_irrefl _ h.2.2
      · omega
    · intro i j k hij hjk
      have hj := (bounds hjk).1
      apply (p.rel _ _).mpr
      rcases (p.rel _ _).mp hij with h | ⟨e, _, _, he⟩
      · rcases (p.rel _ _).mp hjk with g | ⟨e, _, he, _⟩
        · exact .inl ⟨h.1, g.2.1, h.2.2.trans g.2.2⟩
        · omega
      · omega
  · change 0 < p.deadline
    unfold deadline tailStart
    omega

private def Fits (p : Plan) (s : ℕ → ℕ) :=
  (∀ i < p.base, s i = p.stamp i) ∧
  (∀ i < p.total, s i + p.dur i ≤ p.deadline) ∧
  (∀ i < p.total, ∀ j < p.total, p.deadline ≤ i → p.deadline ≤ j →
    ∀ u, s i ≤ u → u < s i + p.dur i → s j ≤ u → u < s j + p.dur j → i = j) ∧
  ∀ j < p.m, s (p.base + (p.edge j).1) < s (p.mid + j) ∧
    s (p.base + (p.edge j).2) < s (p.mid + j)

set_option maxHeartbeats 2000000 in
-- The two directions reason about all three task classes and their index bounds.
private theorem normal (p : Plan) (hb : p.Bounded) :
    PrecedenceConstrainedSchedulingFeasible p.inst ↔ ∃ s, p.Fits s := by
  have db : p.deadline ≤ p.base := by unfold base; omega
  have bm : p.base ≤ p.mid := Nat.le_add_right _ _
  have mt : p.mid ≤ p.total := Nat.le_add_right _ _
  constructor
  · rintro ⟨σ, cap, due, before⟩
    let s (i : ℕ) := if h : i < p.inst.1.length then σ ⟨i,h⟩ else 0
    have hs (i : Task p.inst) : s i = σ i := dite_eq_left i.isLt
    have finish (i : ℕ) (hi : i < p.total) : s i + p.dur i ≤ p.deadline := by
      let a : Task p.inst := ⟨i, by rwa [p.size]⟩
      have h := due a
      rw [p.duration, ← hs] at h
      exact h
    have step (i j : ℕ) (hi : i < p.total) (hj : j < p.total)
        (h : (i,j) ∈ p.inst.2.2.1) : s i < s j := by
      let a : Task p.inst := ⟨i, by rw [p.size]; exact hi⟩
      let b : Task p.inst := ⟨j, by rw [p.size]; exact hj⟩
      have g := before a b h
      rw [p.duration, ← hs, ← hs] at g
      change s i + p.dur i ≤ s j at g
      unfold dur at g
      split at g <;> omega
    have inc (i j : ℕ) (hi : i < p.base) (hj : j < p.base)
        (h : p.stamp i < p.stamp j) := step i j (by omega) (by omega)
          ((p.rel _ _).mpr (.inl ⟨hi,hj,h⟩))
    have fixed (i : ℕ) (hi : i < p.deadline) : s i = i := by
      have lo (a : ℕ) (ha : a < p.deadline) : a ≤ s a := by
        induction a with
        | zero => omega
        | succ a ih =>
          have := inc a (a+1) (by omega) (by omega)
            (by simp [stamp, ha, show a < p.deadline by omega])
          exact (ih (by omega)).trans_lt this
      let rec up (a : ℕ) (ha : a < p.deadline) : s a ≤ a := by
        by_cases h : a + 1 < p.deadline
        · have := inc a (a+1) (by omega) (by omega) (by simp [stamp, ha, h])
          have := up (a+1) h
          omega
        · have := finish a (by omega)
          rw [dur, ite_eq_left (show a < p.mid by omega)] at this
          omega
      termination_by p.deadline - a
      exact le_antisymm (up i hi) (lo i hi)
    refine ⟨s, ?_, finish, ?_, ?_⟩
    · intro i hi
      have lt : p.stamp i < p.deadline := by
        unfold stamp deadline tailStart
        unfold base deadline tailStart at hi
        split <;> omega
      have si := finish i (by omega)
      rw [dur, ite_eq_left (show i < p.mid by omega)] at si
      have eq : p.stamp (s i) = s i := ite_eq_left (by omega)
      have eq' := fixed (s i) (by omega)
      rcases lt_trichotomy (s i) (p.stamp i) with h | h | h
      · have := inc (s i) i (by omega) hi (by rwa [eq])
        omega
      · exact h
      · have := inc i (s i) hi (by omega) (by rwa [eq])
        omega
    · intro i hi j hj di dj u li ui lj uj
      by_contra ne
      have hu : u < p.deadline := ui.trans_le (finish i hi)
      let a : Task p.inst := ⟨i, by rwa [p.size]⟩
      let b : Task p.inst := ⟨j, by rwa [p.size]⟩
      let c : Task p.inst := ⟨u, by rw [p.size]; omega⟩
      have mem (t : Task p.inst) (l : s t ≤ u) (r : u < s t + p.dur t) :
          t ∈ running p.inst σ u := by simp [running, p.duration, ← hs, l, r]
      have sub : ({a,b,c} : Finset _) ⊆ running p.inst σ u := by
        simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
          And.intro (mem a li ui) (And.intro (mem b lj uj)
            (mem c (fixed u hu).le (by
              change u < s u + p.dur u
              rw [fixed u hu, dur]; split <;> omega)))
      have hab : a ≠ b := fun e => ne (congrArg Fin.val e)
      have hac : a ≠ c := fun e => (show i ≠ u by omega) (congrArg Fin.val e)
      have hbc : b ≠ c := fun e => (show j ≠ u by omega) (congrArg Fin.val e)
      have h : ({a,b,c} : Finset _).card ≤ 2 := (Finset.card_le_card sub).trans (cap u)
      simp [hab,hac,hbc] at h
    · intro j hj
      have := hb j hj
      constructor
      · exact step _ _ (by unfold total mid; omega) (by unfold total; omega)
          ((p.rel _ _).mpr (.inr ⟨j,hj,.inl rfl,rfl⟩))
      · exact step _ _ (by unfold total mid; omega) (by unfold total; omega)
          ((p.rel _ _).mpr (.inr ⟨j,hj,.inr rfl,rfl⟩))
  · rintro ⟨s, fixed, due, sep, pre⟩
    have bound (a : Task p.inst) : a.val < p.total := by rw [← p.size]; exact a.isLt
    refine ⟨fun a => s a, ?_, fun a => by rw [p.duration]; exact due _ (bound a), ?_⟩
    · intro u
      change (running _ _ _).card ≤ 2
      apply le_trans (Finset.card_le_card_of_injOn (fun a : Task p.inst =>
        if a.val < p.deadline then 0 else 1) (t := Finset.range 2) ?_ ?_) (by simp)
      · intro a _
        simp only [Finset.mem_coe, Finset.mem_range]
        split <;> decide
      · intro a ha b hb' eq
        simp only [Finset.mem_coe, running, Finset.mem_filter, p.duration] at ha hb'
        apply Fin.ext
        dsimp at eq
        split at eq <;> split at eq <;> try contradiction
        · rename_i h g
          rw [fixed _ (by omega), stamp, ite_eq_left h, dur, ite_eq_left (by omega)] at ha
          rw [fixed _ (by omega), stamp, ite_eq_left g, dur, ite_eq_left (by omega)] at hb'
          omega
        · exact sep _ (bound a) _ (bound b) (by omega) (by omega) u ha.2.1 ha.2.2
            hb'.2.1 hb'.2.2
    · intro a b h
      rw [p.duration]
      change s a + p.dur a ≤ s b
      rcases (p.rel _ _).mp h with h | ⟨j,hj,he,hb'⟩
      · rw [fixed _ h.1, fixed _ h.2.1, dur, ite_eq_left (h.1.trans_le bm)]
        exact h.2.2
      · have := hb j hj
        rw [dur, ite_eq_left (by unfold mid; omega), ← hb']
        rcases he with he | he
        · rw [← he]; exact (pre j hj).1
        · rw [← he]; exact (pre j hj).2

-- Give members and nonmembers separate consecutive ranks.
private theorem ranks (A : Finset ℕ) (n : ℕ) (ha : ∀ i ∈ A, i < n) :
    ∃ r : ℕ → ℕ, (∀ i < n, r i < if i ∈ A then A.card else n - A.card) ∧
      ∀ i < n, ∀ j < n, (i ∈ A ↔ j ∈ A) → r i = r j → i = j := by
  classical
  let B := Finset.range n \ A
  have hB : B.card = n - A.card := by
    rw [Finset.card_sdiff_of_subset (show A ⊆ Finset.range n from
      fun i hi => Finset.mem_range.mpr (ha i hi)), Finset.card_range]
  let f := Fintype.equivFin A
  let g := Fintype.equivFin B
  refine ⟨fun i => if h : i ∈ A then (f ⟨i,h⟩).val else
    if k : i ∈ B then (g ⟨i,k⟩).val else 0, ?_, ?_⟩
  · intro i hi
    by_cases h : i ∈ A
    · simpa [h] using (f ⟨i,h⟩).isLt
    · have k : i ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hi,h⟩
      simpa [h,k,hB] using (g ⟨i,k⟩).isLt
  · intro i hi j hj he eq
    by_cases h : i ∈ A
    · simp only [dite_eq_left h, dite_eq_left (he.mp h)] at eq
      exact congrArg Subtype.val (f.injective (Fin.ext eq))
    · have ki : i ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hi,h⟩
      have kj : j ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hj,mt he.mpr h⟩
      simp only [dite_eq_right h, dite_eq_right (mt he.mpr h),
        dite_eq_left ki, dite_eq_left kj] at eq
      exact congrArg Subtype.val (g.injective (Fin.ext eq))

set_option maxHeartbeats 2000000 in
-- Each pair of task classes requires a separate interval disjointness check.
private theorem schedule (p : Plan) (hb : p.Bounded) (sel : p.Select) : ∃ s, p.Fits s := by
  obtain ⟨S,E,hs,cs,he,ce,ends⟩ := sel
  obtain ⟨v,hv,iv⟩ := ranks S _ hs
  obtain ⟨e,hw,iw⟩ := ranks E _ he
  rw [cs] at hv
  rw [ce] at hw
  let V (i : ℕ) := if i ∈ S then v i else p.cut + 2 * v i + 1
  let W (j : ℕ) := if j ∈ E then p.k + 2 * e j else p.tailStart + 2 * e j
  let s (a : ℕ) := if a < p.base then p.stamp a else
    if a < p.mid then V (a - p.base) else W (a - p.mid)
  have vs (i : ℕ) (hi : i < p.n) : s (p.base + i) = V i := by simp [s, mid, hi]
  have ws (j : ℕ) : s (p.mid + j) = W j := by
    simp [s, mid, Nat.not_lt.mpr (show p.base ≤ p.base + p.n + j by omega)]
  have ck : p.cut = p.k + 2 * p.q := rfl
  have tg : p.tailStart = p.cut + 2 * (p.n - p.k) + 1 := rfl
  have dd : p.deadline = p.tailStart + 2 * (p.m - p.q) := rfl
  have bd : p.base = p.deadline + (p.n - p.k) + 1 := rfl
  have mb : p.mid = p.base + p.n := rfl
  have tm : p.total = p.mid + p.m := rfl
  have vb (i : ℕ) (hi : i < p.n) :
      (i ∈ S ∧ V i = v i ∧ V i < p.k) ∨
      (i ∉ S ∧ V i = p.cut + 2 * v i + 1 ∧ V i < p.tailStart) := by
    have h := hv i hi
    by_cases m : i ∈ S <;> simp [V,m] at h ⊢ <;> omega
  have wb (j : ℕ) (hj : j < p.m) :
      (j ∈ E ∧ W j = p.k + 2 * e j ∧ W j + 2 ≤ p.cut) ∨
      (j ∉ E ∧ W j = p.tailStart + 2 * e j ∧ W j + 2 ≤ p.deadline) := by
    have h := hw j hj
    by_cases m : j ∈ E <;> simp [W,m] at h ⊢ <;> omega
  have kinds (a : ℕ) (ha : a < p.total) :
      (a < p.base ∧ s a = p.stamp a ∧ p.dur a = 1) ∨
      (∃ i < p.n, a = p.base + i ∧ s a = V i ∧ p.dur a = 1) ∨
      (∃ j < p.m, a = p.mid + j ∧ s a = W j ∧ p.dur a = 2) := by
    by_cases h : a < p.base
    · exact .inl ⟨h,ite_eq_left h,ite_eq_left (by omega)⟩
    by_cases g : a < p.mid
    · exact .inr (.inl ⟨a-p.base,by omega,by omega,by simp [s,h,g],ite_eq_left g⟩)
    · exact .inr (.inr ⟨a-p.mid,by omega,by omega,by simp [s,h,g],ite_eq_right g⟩)
  refine ⟨s, fun _ h => ite_eq_left h, ?_, ?_, ?_⟩
  · intro a ha
    rcases kinds a ha with h | ⟨i,hi,h⟩ | ⟨j,hj,h⟩
    · unfold stamp at h
      split at h <;> omega
    · have := vb i hi
      omega
    · have := wb j hj
      omega
  · intro a ha b hb' da db u la ua lb ub
    have atSlot (i : ℕ) (hi : i < p.total) (di : p.deadline ≤ i)
        (l : s i ≤ u) (r : u < s i + p.dur i) :
        (i < p.base ∧ u = p.cut + 2 * (i - p.deadline) ∧ u < p.tailStart) ∨
        (∃ x < p.n, i = p.base + x ∧ u = V x) ∨
        (∃ y < p.m, i = p.mid + y ∧ W y ≤ u ∧ u < W y + 2) := by
      rcases kinds i hi with h | ⟨x,hx,h⟩ | ⟨y,hy,h⟩
      · rw [stamp, ite_eq_right (not_lt.mpr di)] at h
        exact .inl (by omega)
      · exact .inr (.inl ⟨x,hx,h.1,by omega⟩)
      · exact .inr (.inr ⟨y,hy,h.1,by omega⟩)
    rcases atSlot a ha da la ua with h | ⟨i,hi,h⟩ | ⟨j,hj,h⟩ <;>
      rcases atSlot b hb' db lb ub with g | ⟨x,hx,g⟩ | ⟨y,hy,g⟩
    · omega
    · have := vb x hx
      omega
    · have := wb y hy
      omega
    · have := vb i hi
      omega
    · rcases vb i hi with l | l <;> rcases vb x hx with r | r
      · have := iv i hi x hx (iff_of_true l.1 r.1) (by omega)
        omega
      · omega
      · omega
      · have := iv i hi x hx (iff_of_false l.1 r.1) (by omega)
        omega
    · have := vb i hi
      have := wb y hy
      omega
    · have := wb j hj
      omega
    · have := wb j hj
      have := vb x hx
      omega
    · rcases wb j hj with l | l <;> rcases wb y hy with r | r
      · have := iw j hj y hy (iff_of_true l.1 r.1) (by omega)
        omega
      · omega
      · omega
      · have := iw j hj y hy (iff_of_false l.1 r.1) (by omega)
        omega
  · intro j hj
    rw [vs _ (hb j hj).1, vs _ (hb j hj).2, ws]
    have := vb _ (hb j hj).1
    have := vb _ (hb j hj).2
    rcases wb j hj with h | h
    · obtain ⟨l,r⟩ := ends j h.1
      have := hv _ (hb j hj).1
      have := hv _ (hb j hj).2
      simp only [V, l, r, ite_true] at *
      omega
    · omega

set_option maxHeartbeats 1200000 in
-- Both cardinality bounds use the same interval separation hypotheses.
open Finset in
private theorem recover (p : Plan) (hb : p.Bounded) (hk : p.k ≤ p.n) (hq : p.q ≤ p.m)
    (fit : ∃ s, p.Fits s) : p.Select := by
  obtain ⟨s,fix,due,sep,pre⟩ := fit
  let V (i : ℕ) := s (p.base + i)
  let W (j : ℕ) := s (p.mid + j)
  have bd : p.base = p.deadline + p.gap + 1 := rfl
  have mb : p.mid = p.base + p.n := rfl
  have tm : p.total = p.mid + p.m := rfl
  have tg : p.tailStart = p.cut + 2 * p.gap + 1 := rfl
  have dd : p.deadline = p.tailStart + 2 * (p.m - p.q) := rfl
  have dv (i : ℕ) (hi : i < p.n) : p.dur (p.base+i) = 1 := ite_eq_left (by omega)
  have dw (j : ℕ) : p.dur (p.mid+j) = 2 := ite_eq_right (by omega)
  have window (j : ℕ) (hj : j < p.m) :
      W j + 2 ≤ p.cut ∨ p.tailStart ≤ W j := by
    by_contra! h
    let t := (W j + 1 - p.cut) / 2
    have ht : t ≤ p.gap := by dsimp [t]; omega
    let a := p.deadline + t
    have ha : a < p.base := by dsimp [a]; omega
    have eq : s a = p.cut + 2 * t := by
      rw [fix a ha, stamp, ite_eq_right (show ¬a < p.deadline by dsimp [a]; omega)]
      simp [a]
    have ha' : p.deadline ≤ a := Nat.le_add_right _ _
    have h1 : W j ≤ s a ∧ s a < W j + 2 := by rw [eq]; dsimp [t]; omega
    have eq' := sep a (by omega) (p.mid+j) (by omega) ha' (by omega) (s a)
      le_rfl (by rw [dur, ite_eq_left (by omega)]; omega) h1.1 (by rw [dw]; exact h1.2)
    omega
  have apart (i j : ℕ) (hi : i < p.m) (hj : j < p.m)
      (h : W i < W j + 2) (g : W j < W i + 2) : i = j := by
    suffices p.mid + i = p.mid + j from Nat.add_left_cancel this
    apply sep _ (by omega) _ (by omega) (by omega) (by omega) (max (W i) (W j))
    · exact le_max_left _ _
    · rw [dw]; exact max_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2)) g
    · exact le_max_right _ _
    · rw [dw]; exact max_lt h (Nat.lt_add_of_pos_right (by decide : 0 < 2))
  let A := (range p.m).filter fun j => W j + 2 ≤ p.cut
  let B := (range p.m).filter fun j => ¬ W j + 2 ≤ p.cut
  have late (i : ℕ) (hi : i ∈ B) : i < p.m ∧ p.tailStart ≤ W i ∧ W i + 2 ≤ p.deadline := by
    obtain ⟨hi,g⟩ := mem_filter.mp hi
    have h := mem_range.mp hi
    refine ⟨h,(window i h).resolve_left g,?_⟩
    have f := due (p.mid+i) (by omega)
    rw [dw] at f
    exact f
  have small : B.card ≤ p.m - p.q := by
    rw [← card_range (p.m - p.q)]
    apply card_le_card_of_injOn (fun i => (W i - p.tailStart) / 2)
    · intro i hi
      have := late i hi
      exact mem_range.mpr (by dsimp; omega)
    · intro i hi j hj eq
      have l := late i hi
      have r := late j hj
      dsimp at eq
      exact apart i j l.1 r.1 (by omega) (by omega)
  have count : A.card + B.card = p.m :=
    (card_filter_add_card_filter_not (s := range p.m) (fun j => W j + 2 ≤ p.cut)).trans
      (card_range _)
  obtain ⟨E,hE,cE⟩ := exists_subset_card_eq (show p.q ≤ A.card by omega)
  have early (j : ℕ) (hj : j ∈ E) : j < p.m ∧ W j + 2 ≤ p.cut := by
    simpa [A] using hE hj
  let S := (range p.n).filter fun i => V i < p.cut
  have vertex (i : ℕ) (hi : i ∈ S) : i < p.n ∧ V i < p.cut := by simpa [S] using hi
  have distinct (i j : ℕ) (hi : i ∈ S) (hj : j ∈ E) :
      V i < W j ∨ W j + 2 ≤ V i := by
    have l := (vertex i hi).1
    have r := (early j hj).1
    by_contra! h
    have := sep (p.base+i) (by omega) (p.mid+j) (by omega) (by omega) (by omega)
      (V i) le_rfl (by rw [dv i l]; exact Nat.lt_succ_self _) h.1 (by rw [dw]; exact h.2)
    omega
  let Z := fun j => W j + 1
  have sub : S.image V ∪ (E.image W ∪ E.image Z) ⊆ range p.cut := by
    intro u hu
    apply mem_range.mpr
    simp only [mem_union,mem_image] at hu
    rcases hu with ⟨i,hi,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · exact (vertex i hi).2
    · have := (early j hj).2
      omega
    · exact (early j hj).2
  have d₁ : Disjoint (S.image V) (E.image W ∪ E.image Z) := by
    rw [disjoint_left]
    intro u hu gu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    simp only [mem_union,mem_image,Z] at gu
    rcases gu with ⟨j,hj,h⟩ | ⟨j,hj,h⟩ <;> have := distinct i j hi hj <;> omega
  have d₂ : Disjoint (E.image W) (E.image Z) := by
    rw [disjoint_left]
    intro u hu gu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,h⟩ := mem_image.mp gu
    unfold Z at h
    have := apart i j (early i hi).1 (early j hj).1 (by omega) (by omega)
    subst j
    omega
  have inj : Set.InjOn V S := by
    intro i hi j hj eq
    have l := (vertex i hi).1
    have r := (vertex j hj).1
    suffices p.base + i = p.base + j from Nat.add_left_cancel this
    apply sep _ (by omega) _ (by omega) (by omega) (by omega) (V i) le_rfl
    · rw [dv i l]; exact Nat.lt_succ_self _
    · exact eq.ge
    · rw [dv j r, eq]; exact Nat.lt_succ_self _
  have iw : Set.InjOn W E := fun i hi j hj eq =>
    apart i j (early i hi).1 (early j hj).1 (by omega) (by omega)
  have iz : Set.InjOn Z E := fun _ hi _ hj h => iw hi hj (Nat.add_right_cancel h)
  have c := card_le_card sub
  rw [card_union_of_disjoint d₁, card_union_of_disjoint d₂, card_image_of_injOn inj,
    card_image_of_injOn iw, card_image_of_injOn iz, cE, card_range, cut] at c
  obtain ⟨T,st,ht,ct⟩ := exists_subsuperset_card_eq
    (show S ⊆ range p.n from filter_subset _ _) (show S.card ≤ p.k by omega)
    (by simpa using hk)
  refine ⟨T,E,fun _ h => mem_range.mp (ht h),ct,fun _ h => (early _ h).1,cE,?_⟩
  intro j hj
  obtain ⟨h,g⟩ := early j hj
  exact ⟨st (mem_filter.mpr ⟨mem_range.mpr (hb j h).1,
    (pre j h).1.trans (show W j < p.cut by omega)⟩),
    st (mem_filter.mpr ⟨mem_range.mpr (hb j h).2,
    (pre j h).2.trans (show W j < p.cut by omega)⟩)⟩

end Plan

private def graphPlan (n k q : ℕ) (es : List (ℕ × ℕ)) : Plan :=
  ⟨n, es.length, k, q, fun j => es.getD j (0,0)⟩

open Finset in
private theorem indexed (n k q : ℕ) (es : List (ℕ × ℕ)) :
    (graphPlan n k q es).Select ↔ DensestKSubgraphFeasible (n,es,k,q) := by
  let f := fun j => es.getD j (0,0)
  let l := List.range es.length
  have eq : l.map f = es := by
    apply List.ext_getElem
    · simp [l]
    · intro i hi hj
      simp [l,f,hj]
  change (∃ S E : Finset ℕ, (∀ i ∈ S, i < n) ∧ S.card = k ∧
    (∀ j ∈ E, j < es.length) ∧ E.card = q ∧
    ∀ j ∈ E, (f j).1 ∈ S ∧ (f j).2 ∈ S) ↔ _
  have count (g : ℕ → Bool) :
      (l.filter g).toFinset.card = (l.filter g).length :=
    List.toFinset_card_of_nodup (List.nodup_range.filter _)
  constructor
  · rintro ⟨S,E,hs,cs,he,ce,h⟩
    let L := l.filter fun j => decide (j ∈ E)
    have hl : L.toFinset = E := by
      ext j
      simp [L,l, and_iff_right_of_imp (he j)]
    refine ⟨S,hs,cs,L.map f,?_,?_,?_⟩
    · exact eq ▸ (show (L.map f).Sublist (l.map f) from List.filter_sublist.map _)
    · rw [List.length_map, ← count, hl, ce]
    · intro e he'
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he'
      exact h j (hl ▸ List.mem_toFinset.mpr hj)
  · rintro ⟨S,hs,cs,L,sub,c,h⟩
    let good (e : ℕ × ℕ) := decide (e.1 ∈ S ∧ e.2 ∈ S)
    have keep : L.filter good = L := List.filter_eq_self.mpr fun e he => decide_eq_true (h e he)
    have le := (sub.filter good).length_le
    rw [keep] at le
    have map : (l.filter (good ∘ f)).map f = es.filter good := by
      rw [← List.filter_map, eq]
    have big : q ≤ (l.filter (good ∘ f)).toFinset.card := by
      rw [count, ← List.length_map (f := f), map]
      exact c.trans le
    obtain ⟨E,he,ce⟩ := exists_subset_card_eq big
    have mem (j : ℕ) (hj : j ∈ E) : j < es.length ∧ (f j).1 ∈ S ∧ (f j).2 ∈ S := by
      simpa [l,good] using he hj
    exact ⟨S,E,hs,cs,fun _ hj => (mem _ hj).1,ce,fun _ hj => (mem _ hj).2⟩

/-! ### Bounded unary counts and the output string -/

private def tally (n b : ℕ) (keep : Bool) :=
  (List.range n).flatMap fun i => if decide (i < b) = keep then [false] else []

private theorem tally_eq (n b : ℕ) (keep : Bool) :
    tally n b keep = List.replicate (if keep then min n b else n - b) false := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have e (c : Prop) [Decidable c] (a : ℕ) :
        List.replicate a false ++ (if c then [false] else []) =
          List.replicate (a + if c then 1 else 0) false := by
      split <;> simp [List.replicate_succ']
    unfold tally at *
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, e]
    congr 1
    cases keep <;>
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] <;>
      split_ifs <;> omega

private def Count (f : Bits → ℕ) := IsPolyTime fun x => List.replicate (f x) false

private theorem lenCount {f : Bits → Bits} (h : IsPolyTime f) : Count fun x => (f x).length := by
  simpa [Count, Function.comp_def] using h.comp (polySize Polynomial.X)

private theorem Count.bin {f : Bits → ℕ} (h : Count f) :
    IsPolyTime fun x => encodeNat (f x) := by
  have a := IsPolyTime.comp h CardinalitySubsetSum.polyFramedLength
  have cut (l : Bits) : firstFrame (delimit l) = l := by simpa using firstFrame_delimit l []
  simpa [Function.comp_def,cut] using a.comp polyFirstFrame

private theorem Count.add {f g : Bits → ℕ} (a : Count f) (b : Count g) :
    Count fun x => f x + g x := by
  simp only [Count,List.replicate_add]
  exact polyAppend a b

private theorem Count.double {f : Bits → ℕ} (a : Count f) :
    Count fun x => 2 * f x := by simpa only [two_mul] using a.add a

private theorem Count.lt {f g : Bits → ℕ} (a : Count f) (b : Count g) :
    IsPolyTime fun x => decide (f x < g x) := by
  simpa only [decode_encodeNat] using polyNatLt a.bin b.bin

private theorem tallyPoly {f : Bits → ℕ} {g : Bits → Bits} (a : Count f) (b : IsPolyTime g)
    (keep : Bool) : IsPolyTime fun x => tally (f x) (decodeNat (g x)) keep := by
  unfold tally
  apply polyFlatMapRange a
  have h := polyNatLt (lenCount polyFirstFrame).bin (polyAfterFrame.comp b)
  simp only [Function.comp_def,decode_encodeNat] at h
  cases keep
  · simpa only [not_decide_eq_true, decide_eq_false_iff_not] using
      polyIte (polyNotB h) (polyConst [false]) (polyConst [])
  · exact polyIte h (polyConst [false]) (polyConst [])

private theorem Count.sub {f g : Bits → ℕ} (a : Count f) (b : Count g) :
    Count fun x => f x - g x := by
  simpa only [Count,tally_eq,decode_encodeNat,Bool.false_eq_true,ite_false] using
    tallyPoly a b.bin false

private def readNum (x y : Bits) := min x.length (decodeNat y)

private theorem readCount {x y : Bits → Bits} (a : IsPolyTime x) (b : IsPolyTime y) :
    Count fun s => readNum (x s) (y s) := by
  simpa only [Count,readNum,tally_eq,ite_true] using tallyPoly (lenCount a) b true

private def readPlan (x y : Bits) : Plan :=
  let es := firstFrame (afterFrame y)
  let m := frameMarks es
  let kq := afterFrame (afterFrame y)
  ⟨readNum x (firstFrame y), m.length, readNum x (firstFrame kq), readNum m (afterFrame kq),
    fun j => (readNum x (firstFrame (frameAt (encodeNat j) es)),
      readNum x (afterFrame (frameAt (encodeNat j) es)))⟩

private structure Efficient (p : Bits → Plan) : Prop where
  n : Count fun x => (p x).n
  m : Count fun x => (p x).m
  k : Count fun x => (p x).k
  q : Count fun x => (p x).q
  edge : ∀ (x : Bits → Bits) (j : Bits → ℕ), IsPolyTime x → Count j →
    Count (fun s => ((p (x s)).edge (j s)).1) ∧ Count (fun s => ((p (x s)).edge (j s)).2)

private theorem efficient {x y : Bits → Bits} (a : IsPolyTime x) (b : IsPolyTime y) :
    Efficient (fun s => readPlan (x s) (y s)) := by
  have e := (b.comp polyAfterFrame).comp polyFirstFrame
  have t := (b.comp polyAfterFrame).comp polyAfterFrame
  have m := e.comp (show IsPolyTime frameMarks from polyScan _ _ _)
  refine ⟨readCount a (b.comp polyFirstFrame), lenCount m, readCount a (t.comp polyFirstFrame),
    readCount m (t.comp polyAfterFrame), ?_⟩
  intro z j hz hj
  have f := polyFrameAt hj.bin (hz.comp e)
  exact ⟨readCount (hz.comp a) (f.comp polyFirstFrame),
    readCount (hz.comp a) (f.comp polyAfterFrame)⟩

private theorem cnst (c : ℕ) : Count fun _ => c := polyConst _

private theorem Count.comp {f : Bits → ℕ} {g : Bits → Bits} (a : Count f) (h : IsPolyTime g) :
    Count fun x => f (g x) := by
  simpa [Count, Function.comp_def] using h.comp a

private theorem Count.ite {c : Bits → Prop} [DecidablePred c] {f g : Bits → ℕ}
    (hc : IsPolyTime fun x => decide (c x)) (a : Count f) (b : Count g) :
    Count fun x => if c x then f x else g x := by
  have e : (fun x => List.replicate (if c x then f x else g x) false) =
      fun x => if decide (c x) = true then List.replicate (f x) false
        else List.replicate (g x) false := by
    funext x
    by_cases h : c x <;> simp [h]
  unfold Count
  rw [e]
  exact polyIte hc a b

private theorem Efficient.comp {p : Bits → Plan} (e : Efficient p) {h : Bits → Bits}
    (hh : IsPolyTime h) : Efficient fun s => p (h s) :=
  ⟨Count.comp e.n hh, Count.comp e.m hh, Count.comp e.k hh, Count.comp e.q hh,
    fun x j hx hj => e.edge (fun s => h (x s)) j (hx.comp hh) hj⟩

private theorem Efficient.cut {p : Bits → Plan} (e : Efficient p) :
    Count fun x => (p x).cut :=
  Count.add e.k (Count.double e.q)

private theorem Efficient.gap {p : Bits → Plan} (e : Efficient p) :
    Count fun x => (p x).gap :=
  Count.sub e.n e.k

private theorem Efficient.tailStart {p : Bits → Plan} (e : Efficient p) :
    Count fun x => (p x).tailStart :=
  Count.add (Count.add e.cut (Count.double e.gap)) (cnst 1)

private theorem Efficient.deadline {p : Bits → Plan} (e : Efficient p) :
    Count fun x => (p x).deadline :=
  Count.add e.tailStart (Count.double (Count.sub e.m e.q))

private theorem Efficient.base {p : Bits → Plan} (e : Efficient p) :
    Count fun x => (p x).base :=
  Count.add (Count.add e.deadline e.gap) (cnst 1)

private theorem Efficient.mid {p : Bits → Plan} (e : Efficient p) :
    Count fun x => (p x).mid :=
  Count.add e.base e.n

private theorem Efficient.stamp {p : Bits → Plan} (e : Efficient p) {i : Bits → ℕ}
    (hi : Count i) : Count fun x => (p x).stamp (i x) :=
  Count.ite (Count.lt hi e.deadline) hi (Count.add e.cut (Count.double (Count.sub hi e.deadline)))

/-! ### The output string -/

private def pairCode (a b : ℕ) : Bits := delimit (delimit (encodeNat a) ++ encodeNat b)

namespace Plan

private def lenPart (p : Plan) : Bits :=
  (List.range p.mid).flatMap (fun _ => delimit (encodeNat 1)) ++
    (List.range p.m).flatMap (fun _ => delimit (encodeNat 2))

private def clockPart (p : Plan) : Bits :=
  (List.range p.base).flatMap fun i => (List.range p.base).flatMap fun j =>
    if p.stamp i < p.stamp j then pairCode i j else []

private def linkPart (p : Plan) : Bits :=
  (List.range p.m).flatMap fun j =>
    pairCode (p.base + (p.edge j).1) (p.mid + j) ++ pairCode (p.base + (p.edge j).2) (p.mid + j)

private theorem flatMap_replicate {β : Type} (n a : ℕ) (g : ℕ → List β) :
    (List.replicate n a).flatMap g = (List.range n).flatMap fun _ => g a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', List.range_succ, List.flatMap_append,
      List.flatMap_append, ih]; simp

private theorem encode_list {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = l.flatMap fun a => delimit (bitEncode a) := by
  change ((l.map bitEncode).map delimit).flatten = _
  rw [List.map_map]
  rfl

private theorem encode_inst (p : Plan) : bitEncode p.inst = delimit p.lenPart ++
    (delimit (encodeNat 2) ++ (delimit (p.clockPart ++ p.linkPart) ++ encodeNat p.deadline)) := by
  change delimit (bitEncode (List.replicate p.mid 1 ++ List.replicate p.m 2)) ++
    (delimit (bitEncode (2 : ℕ)) ++ (delimit (bitEncode (p.clocks ++ p.links)) ++
      bitEncode p.deadline)) = _
  have hc : (p.clocks.flatMap fun a => delimit (bitEncode a)) = p.clockPart := by
    unfold clocks clockPart
    rw [List.flatMap_assoc]
    congr 1
    funext i
    rw [List.flatMap_assoc]
    congr 1
    funext j
    split
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rfl
    · rfl
  have hl : (p.links.flatMap fun a => delimit (bitEncode a)) = p.linkPart := by
    unfold links linkPart
    rw [List.flatMap_assoc]
    congr 1
    funext j
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  rw [encode_list, encode_list, List.flatMap_append, List.flatMap_append, hc, hl,
    flatMap_replicate, flatMap_replicate]
  rfl

private theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
      ih (fun b hb => h b (by simp [hb]))]

private theorem inst_congr (n m k q : ℕ) (f g : ℕ → ℕ × ℕ) (h : ∀ j < m, f j = g j) :
    (⟨n, m, k, q, f⟩ : Plan).inst = (⟨n, m, k, q, g⟩ : Plan).inst := by
  have e : (⟨n, m, k, q, f⟩ : Plan).links = (⟨n, m, k, q, g⟩ : Plan).links :=
    flatMap_congr' fun j hj => by
      change [(_ + (f j).1, _), (_ + (f j).2, _)] = [(_ + (g j).1, _), (_ + (g j).2, _)]
      rw [h j (List.mem_range.mp hj)]
      rfl
  unfold inst
  rw [e]
  rfl

end Plan

private theorem polyInst {p : Bits → Plan} (e : Efficient p) :
    IsPolyTime fun x => bitEncode (p x).inst := by
  simp only [Plan.encode_inst]
  have len : IsPolyTime fun x => (p x).lenPart :=
    polyAppend (polyFlatMapRange e.mid (polyConst _)) (polyFlatMapRange e.m (polyConst _))
  have clock : IsPolyTime fun x => (p x).clockPart := by
    apply polyFlatMapRange e.base
    have e' := e.comp polyAfterFrame
    apply polyFlatMapRange e'.base
    have e'' := e.comp (polyAfterFrame.comp polyAfterFrame)
    have i := lenCount (polyAfterFrame.comp polyFirstFrame)
    have j := lenCount polyFirstFrame
    simpa only [decide_eq_true_eq, Function.comp_def, pairCode] using
      polyIte ((e''.stamp i).lt (e''.stamp j)) ((polyPack i.bin j.bin).comp polyDelimit)
        (polyConst [])
  have link : IsPolyTime fun x => (p x).linkPart := by
    apply polyFlatMapRange e.m
    have e' := e.comp polyAfterFrame
    have j := lenCount polyFirstFrame
    have ed := e.edge afterFrame (fun s => (firstFrame s).length) polyAfterFrame j
    exact polyAppend ((polyPack (e'.base.add ed.1).bin (e'.mid.add j).bin).comp polyDelimit)
      ((polyPack (e'.base.add ed.2).bin (e'.mid.add j).bin).comp polyDelimit)
  exact polyPack len (polyAppend (polyConst _) (polyPack (polyAppend clock link) e.deadline.bin))

/-! ### Reading the DENSEST k-SUBGRAPH word back -/

private theorem frameAt_list (es : List (ℕ × ℕ)) (j : ℕ) (hj : j < es.length) :
    frameAt (encodeNat j) (bitEncode es) = bitEncode es[j] := by
  simp only [frameAt]
  rw [show bitEncode es = ((es.map bitEncode).map delimit).flatten from rfl,
    undelimitBlocks_flatten_delimit]
  simp [hj]

private theorem readPlan_eq (k n q : ℕ) (bs : Bits) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hq : q ≤ es.length) :
    (readPlan (encodeKG k n bs) (bitEncode (n, es, k, q))).inst = (graphPlan n k q es).inst := by
  have hx : n ≤ (encodeKG k n bs).length ∧ k ≤ (encodeKG k n bs).length := by
    simp [encodeKG]
    omega
  have marks : frameMarks (bitEncode es) = List.replicate es.length true := by
    change frameMarks ((es.map bitEncode).map delimit).flatten = _
    rw [frameMarks_frames, List.length_map]
  have hy : bitEncode (n, es, k, q) = delimit (encodeNat n) ++ (delimit (bitEncode es) ++
      (delimit (encodeNat k) ++ encodeNat q)) := rfl
  rw [hy]
  simp only [readPlan, readNum, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, marks,
    List.length_replicate, min_eq_right hx.1, min_eq_right hx.2, min_eq_right hq, graphPlan]
  apply Plan.inst_congr
  intro j hj
  have he := hes _ (List.getElem_mem hj)
  rw [frameAt_list es j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]
  change (min _ (decodeNat (firstFrame (delimit (encodeNat es[j].1) ++ encodeNat es[j].2))),
    min _ (decodeNat (afterFrame (delimit (encodeNat es[j].1) ++ encodeNat es[j].2)))) = _
  rw [firstFrame_delimit, afterFrame_delimit, decode_encodeNat, decode_encodeNat,
    min_eq_right (by omega), min_eq_right (by omega)]

/-! ### The reduction -/

-- `x` is the CLIQUE word and `y` the corresponding DENSEST k-SUBGRAPH word, empty on failure.
private def convert (x y : Bits) : Bits :=
  let kq := afterFrame (afterFrame y)
  if y.isEmpty then [] else
  if decide (decodeNat (firstFrame y) < decodeNat (firstFrame kq)) then [] else
  if decide (decodeNat (encodeNat (frameMarks (firstFrame (afterFrame y))).length) <
    decodeNat (afterFrame kq)) then [] else
  bitEncode (readPlan x y).inst

private def reduce (x : Bits) : Bits := convert x (cliqueToDensest x)

private theorem polyReduce : IsPolyTime reduce := by
  have hy := isPolyTime_cliqueToDensest
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have hkq := (hy.comp polyAfterFrame).comp polyAfterFrame
  have hm : IsPolyTime fun x => frameMarks (firstFrame (afterFrame (cliqueToDensest x))) :=
    ((hy.comp polyAfterFrame).comp polyFirstFrame).comp (polyScan _ _ _)
  exact polyIte (hy.comp polyIsEmpty) (polyConst [])
    (polyIte (polyNatLt (hy.comp polyFirstFrame) (hkq.comp polyFirstFrame)) (polyConst [])
      (polyIte (polyNatLt (lenCount hm).bin (hkq.comp polyAfterFrame)) (polyConst [])
        (polyInst (efficient hid hy))))

private theorem convert_eq (k n q : ℕ) (bs : Bits) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    convert (encodeKG k n bs) (bitEncode (n, es, k, q)) =
      if n < k ∨ es.length < q then [] else bitEncode (graphPlan n k q es).inst := by
  have marks : frameMarks (bitEncode es) = List.replicate es.length true := by
    change frameMarks ((es.map bitEncode).map delimit).flatten = _
    rw [frameMarks_frames, List.length_map]
  have ne : (delimit (encodeNat n)).isEmpty = false := by cases encodeNat n <;> rfl
  have hy : bitEncode (n, es, k, q) = delimit (encodeNat n) ++ (delimit (bitEncode es) ++
      (delimit (encodeNat k) ++ encodeNat q)) := rfl
  unfold convert
  by_cases h1 : n < k
  · simp only [h1, true_or, ↓reduceIte, hy]
    simp [ne, h1]
  by_cases h2 : es.length < q
  · simp only [h1, h2, or_true, ↓reduceIte, hy]
    simp [ne, h1, h2, marks]
  simp only [h1, h2, or_false, ↓reduceIte]
  rw [← readPlan_eq k n q bs es hes (by omega), hy]
  simp [ne, h1, h2, marks]

private theorem reduce_correct (x : Bits) :
    cliqueDec x = twoProcessorPrecedenceSchedulingLengthsOneTwoDec (reduce x) := by
  have reject : twoProcessorPrecedenceSchedulingLengthsOneTwoDec [] = false := rfl
  have empty (x : Bits) : convert x [] = [] := rfl
  rw [cliqueDec_eq_densestKSubgraphDec]
  unfold reduce cliqueToDensest
  cases hx : decodeKG x with
  | none =>
    simp only [empty, reject]
    rfl
  | some data =>
    obtain ⟨k, n, bs⟩ := data
    rw [decodeKG_eq_some_iff] at hx
    subst x
    dsimp only
    split
    · rename_i hb
      have hes (e : ℕ × ℕ) (he : e ∈ edgesOfBits n bs) : e.1 < n ∧ e.2 < n := by
        have := edge_increasing he
        omega
      rw [convert_eq k n _ bs _ hes]
      simp only [DensestKSubgraph.densestKSubgraphDec, bitDecode_bitEncode]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, and_iff_right (wellFormed_edges n k bs)]
      split
      · rename_i hc
        rw [reject]
        simp only [Bool.false_eq_true, iff_false]
        rintro ⟨S, hS, cS, E, sub, hm, -⟩
        dsimp only at hS cS sub hm
        have : S.card ≤ n := by
          simpa using Finset.card_le_card (fun v hv => Finset.mem_range.mpr (hS v hv))
        have := sub.length_le
        omega
      · rename_i hc
        have hb' : (graphPlan n k (k.choose 2) (edgesOfBits n bs)).Bounded := by
          intro j hj
          have he := hes _ (List.getElem_mem hj)
          simp only [graphPlan, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
            Option.getD_some]
          exact he
        rw [twoProcessorPrecedenceSchedulingLengthsOneTwoDec, bitDecode_bitEncode]
        simp only [decide_eq_true_eq, and_iff_right (Plan.wf _ hb'), Plan.normal _ hb',
          ← indexed]
        exact ⟨Plan.schedule _ hb', Plan.recover _ hb' (by simp [graphPlan]; omega)
          (by simp [graphPlan]; omega)⟩
    · simp only [empty, reject]
      rfl

end Helpers

/-- **SAT reduces to TWO-PROCESSOR PRECEDENCE CONSTRAINED SCHEDULING (task lengths 1 and 2).** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS9]; Ullman (1975). -/
public theorem satDec_polyManyOneRed_twoProcessorPrecedenceSchedulingLengthsOneTwo :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorPrecedenceSchedulingLengthsOneTwoDec :=
  satDec_polyManyOneRed_cliqueDec.trans ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwo
