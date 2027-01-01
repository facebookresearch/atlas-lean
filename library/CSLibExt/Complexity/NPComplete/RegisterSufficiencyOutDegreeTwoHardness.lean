/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwoDefs
import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.ProdSigma
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to REGISTER SUFFICIENCY with at most two operands

A source value belongs to two rows, possibly the same row. Each row is a chain that
scans the sources twice, reading just its own values. At the end of its first scan,
every source spanning that row in the order of first-scan completions is still live.
Conversely, processing whole rows in order costs at most one extra register per row.

We start with complete layers of ordered pairs. In the layer for an input edge we
replace its shared value by two private values. This saves one register precisely
when the edge strictly straddles the current row. The middle row maximizes the
complete-layer cost, and isolated rows let us put any cut across the middle.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwo

open RegisterSufficiency (RegisterSufficiencyInstance RegisterSufficiencyFeasible Graph)
open MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

private abbrev Pair := ℕ × ℕ
private abbrev Pairs := List Pair

/-! ### Two scans per row -/

private def steps (n m : ℕ) : Pairs :=
  (List.range n).product (List.range (m + m))

private def addr (m : ℕ) (p : Pair) : ℕ := m + (p.2 + (m + m + 1) * p.1)

private def index (m k : ℕ) : ℕ := if decide (k < m) then k else k - m

private def touches (s : Pairs) (p : Pair) : Bool :=
  decide (0 < s.zipIdx.countP fun z => decide (z.2 = index s.length p.2) &&
    (decide (z.1.1 = p.1) || decide (z.1.2 = p.1)))

private def arcs (n : ℕ) (s : Pairs) : Pairs :=
  let m := s.length
  let ps := steps n m
  ps.map (fun p => (addr m p + 1, addr m p)) ++
    (ps.filter (touches s)).map (fun p => (addr m p + 1, index m p.2))

private abbrev size (n m : ℕ) := m + n * (m + m + 1)
private abbrev Slot (m : ℕ) := Fin (m + m + 1)
private abbrev Node (n m : ℕ) := Fin (size n m)

private abbrev machine (n : ℕ) (s : Pairs) (K : ℕ) : RegisterSufficiencyInstance :=
  (size n s.length, arcs n s, K)

variable {n m K : ℕ} {s : Pairs}

private def src (n : ℕ) (j : Fin m) : Node n m := Fin.castAdd _ j

private def row (x : Fin n) (k : Slot m) : Node n m :=
  Fin.natAdd m (finProdFinEquiv (x, k))

private theorem row_val (x : Fin n) (k : Slot m) :
    (row x k).val = addr m (x.val, k.val) := rfl

private theorem row_inj {x y : Fin n} {k l : Slot m} (h : row x k = row y l) :
    x = y ∧ k = l := by
  have h' : finProdFinEquiv (x, k) = finProdFinEquiv (y, l) := by
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val h)
  exact Prod.mk.inj (finProdFinEquiv.injective h')

private theorem src_lt_row (j : Fin m) (x : Fin n) (k : Slot m) : src n j < row x k :=
  Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)

private theorem mem_steps {p : Pair} : p ∈ steps n m ↔ p.1 < n ∧ p.2 < m + m := by
  rcases p with ⟨x, k⟩
  simp [steps]

private theorem addr_inj {p q : Pair} (hp : p ∈ steps n m) (hq : q ∈ steps n m)
    (h : addr m p = addr m q) : p = q := by
  obtain ⟨hx, hk⟩ := mem_steps.mp hp
  obtain ⟨hy, hl⟩ := mem_steps.mp hq
  have he : row (m := m) (⟨p.1, hx⟩ : Fin n) ⟨p.2, Nat.lt_succ_of_lt hk⟩ =
      row (m := m) (⟨q.1, hy⟩ : Fin n) ⟨q.2, Nat.lt_succ_of_lt hl⟩ := Fin.ext h
  exact Prod.ext (congrArg Fin.val (row_inj he).1) (congrArg Fin.val (row_inj he).2)

private def scan (k : Fin (m + m)) : Fin m :=
  ⟨index m k.val, by simp only [index, decide_eq_true_eq]; split <;> omega⟩

private theorem touches_iff (s : Pairs) (x : Fin n) (k : Fin (s.length + s.length)) :
    touches s (x.val, k.val) = true ↔
      (s.get (scan k)).1 = x.val ∨ (s.get (scan k)).2 = x.val := by
  simp only [touches, decide_eq_true_eq, List.countP_pos_iff, List.mem_zipIdx_iff_getElem?,
    Bool.and_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨e, j⟩, hj, rfl, h⟩
    have he : s.get (scan k) = e := Option.some.inj ((List.getElem?_eq_getElem
      (h := (scan k).isLt)).symm.trans hj)
    rwa [he]
  · exact fun h => ⟨(s.get (scan k), (scan k).val), List.getElem?_eq_getElem (scan k).isLt,
      rfl, h⟩

private theorem arc_iff {a : Pair} : a ∈ arcs n s ↔
    ∃ (x : Fin n) (k : Fin (s.length + s.length)), a.1 = (row x k.succ).val ∧
      (a.2 = (row x k.castSucc).val ∨
        (a.2 = (scan k).val ∧ ((s.get (scan k)).1 = x.val ∨ (s.get (scan k)).2 = x.val))) := by
  have step (x : Fin n) (k : Fin (s.length + s.length)) :
      (row x k.succ).val = addr s.length (x.val, k.val) + 1 := by
    rw [row_val]; simp only [addr, Fin.val_succ]; omega
  simp only [arcs, List.mem_append, List.mem_map, List.mem_filter]
  constructor
  · rintro (⟨⟨v, j⟩, hp, rfl⟩ | ⟨⟨v, j⟩, ⟨hp, ht⟩, rfl⟩)
    · obtain ⟨hv, hj⟩ := mem_steps.mp hp
      exact ⟨⟨v, hv⟩, ⟨j, hj⟩, (step ⟨v, hv⟩ ⟨j, hj⟩).symm, Or.inl rfl⟩
    · obtain ⟨hv, hj⟩ := mem_steps.mp hp
      exact ⟨⟨v, hv⟩, ⟨j, hj⟩, (step ⟨v, hv⟩ ⟨j, hj⟩).symm, Or.inr ⟨rfl,
        (touches_iff s (⟨v, hv⟩ : Fin n) ⟨j, hj⟩).mp ht⟩⟩
  · rintro ⟨x, k, h, h' | ⟨h', ht⟩⟩
    · exact Or.inl ⟨(x.val, k.val), mem_steps.mpr ⟨x.isLt, k.isLt⟩,
        Prod.ext ((step x k).symm.trans h.symm) h'.symm⟩
    · exact Or.inr ⟨(x.val, k.val), ⟨mem_steps.mpr ⟨x.isLt, k.isLt⟩,
        (touches_iff s x k).mpr ht⟩, Prod.ext ((step x k).symm.trans h.symm) h'.symm⟩

private theorem adj_iff {w u : Node n s.length} : (w.val, u.val) ∈ arcs n s ↔
    ∃ (x : Fin n) (k : Fin (s.length + s.length)), w = row x k.succ ∧
      (u = row x k.castSucc ∨ (u = src n (scan k) ∧
        ((s.get (scan k)).1 = x.val ∨ (s.get (scan k)).2 = x.val))) := by
  simp only [arc_iff, Fin.ext_iff, src, Fin.val_castAdd]

private theorem row_mono (x : Fin n) : StrictMono (row (m := m) x) := by
  intro k l h
  change (row x k).val < (row x l).val
  change k.val < l.val at h
  simp only [row_val, addr]; omega

private theorem machine_wf (n : ℕ) (s : Pairs) (hK : 0 < K) : WellFormed (machine n s K) := by
  let ps := steps n s.length
  let tail := fun p : Pair => addr s.length p + 1
  have hd : (ps.map tail).Nodup := by
    apply List.Nodup.map_on _ (List.nodup_range.product List.nodup_range)
    exact fun _ hp _ hq he => addr_inj (n := n) hp hq (Nat.add_right_cancel he)
  have hf : ((ps.filter (touches s)).map tail).Nodup :=
    hd.sublist (List.filter_sublist.map _)
  have lt (w u : Node n s.length) (h : (w.val, u.val) ∈ arcs n s) : u < w := by
    obtain ⟨x, k, rfl, rfl | ⟨rfl, _⟩⟩ := adj_iff.mp h
    · exact row_mono x Fin.castSucc_lt_succ
    · exact src_lt_row _ _ _
  refine ⟨⟨?_, ?_, ?_, hK⟩, ?_⟩
  · apply List.nodup_append.mpr
    refine ⟨List.Nodup.of_map Prod.fst (by rwa [List.map_map]),
      List.Nodup.of_map Prod.fst (by rwa [List.map_map]), ?_⟩
    intro a ha b hb he
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    have h := (Prod.mk.inj he).2
    have hlt := (mem_steps.mp (List.mem_filter.mp hq).1).2
    simp only [addr, index, decide_eq_true_eq] at h
    split at h <;> omega
  · intro a ha
    obtain ⟨x, k, he, hu | ⟨hu, _⟩⟩ := arc_iff.mp (show a ∈ arcs n s from ha)
    · exact ⟨he ▸ (row x k.succ).isLt, hu ▸ (row x k.castSucc).isLt⟩
    · exact ⟨he ▸ (row x k.succ).isLt, hu ▸ (src n (scan k)).isLt⟩
  · intro v h
    suffices ∀ w, Relation.TransGen (Graph (machine n s K)).Adj v w → w < v from
      lt_irrefl v (this v h)
    intro w hw
    induction hw with
    | single ha => exact lt _ _ ha
    | tail _ ha ih => exact (lt _ _ ha).trans ih
  · intro a _
    change (arcs n s).countP (fun b => decide (b.1 = a.1)) ≤ 2
    have one {l : Pairs} (h : (l.map tail).Nodup) :
        l.countP (fun p => decide (tail p = a.1)) ≤ 1 := by
      have hh := List.nodup_iff_count_le_one.mp h a.1
      simpa only [List.count_eq_countP, List.countP_map, Function.comp_def, beq_iff_eq,
        Bool.beq_eq_decide_eq] using hh
    rw [arcs, List.countP_append, List.countP_map, List.countP_map]
    exact Nat.add_le_add (one hd) (one hf)

/-! ### Every computation pays for all the sources spanning the pivot -/

private def spans (r : ℕ → ℕ) (t : ℕ) (e : Pair) : Bool :=
  decide (min (r e.1) (r e.2) ≤ t ∧ t ≤ max (r e.1) (r e.2))

private def Bounded (s : Pairs) (n : ℕ) : Prop := ∀ e ∈ s, e.1 < n ∧ e.2 < n

private def active (s : Pairs) (r : ℕ → ℕ) (t : ℕ) : Finset (Fin s.length) :=
  Finset.univ.filter fun j => spans r t (s.get j)

private theorem active_card (s : Pairs) (r : ℕ → ℕ) (t : ℕ) :
    (active s r t).card = s.countP (spans r t) :=
  (List.Vector.countP_toList (spans r t) (⟨s, rfl⟩ : List.Vector Pair s.length)).symm

private def rank (p : Equiv.Perm (Fin n)) (x : ℕ) : ℕ :=
  if h : x < n then (p ⟨x, h⟩).val else x

private theorem rank_val (p : Equiv.Perm (Fin n)) (x : Fin n) : rank p x.val = (p x).val := by
  simp [rank]

private theorem read_twice (x : Fin n) (j : Fin s.length)
    (h : (s.get j).1 = x.val ∨ (s.get j).2 = x.val) :
    ∃ a b : Slot s.length, a.val ≤ s.length ∧ s.length < b.val ∧
      ((row x a).val, (src n j).val) ∈ arcs n s ∧ ((row x b).val, (src n j).val) ∈ arcs n s := by
  let u : Fin (s.length + s.length) := ⟨j.val, by omega⟩
  let v : Fin (s.length + s.length) := ⟨s.length + j.val, by omega⟩
  have hu : scan u = j := by ext; simp [scan, index, u]
  have hv : scan v = j := by ext; simp [scan, index, v]
  refine ⟨u.succ, v.succ, j.isLt, by simp [v], ?_, ?_⟩
  · exact adj_iff.mpr ⟨x, u, rfl, Or.inr (by rw [hu]; exact ⟨rfl, h⟩)⟩
  · exact adj_iff.mpr ⟨x, v, rfl, Or.inr (by rw [hv]; exact ⟨rfl, h⟩)⟩

-- Adapt the retention argument from RegisterSufficiencyOutDegreeTwoMemNP: a value
-- cannot be reloaded after its unique computation.
private theorem retained (v : Equiv.Perm (Fin n)) (S : Fin (n + 1) → Finset (Fin n))
    (hzero : S 0 = ∅) (hstep : ∀ j : Fin n, S j.succ \ {v j} ⊆ S j.castSucc)
    (u : Fin n) (k : Fin (n + 1)) (hu : u ∈ S k) :
    (v.symm u).val < k.val ∧ ∀ j : Fin n, v.symm u ≤ j → j.val < k.val → u ∈ S j.succ := by
  induction k using Fin.induction with
  | zero => simp [hzero] at hu
  | succ k ih =>
    by_cases he : u = v k
    · subst u
      rw [v.symm_apply_apply]
      refine ⟨by simp, fun j hj hj' => ?_⟩
      rwa [show j = k from le_antisymm (Nat.le_of_lt_succ hj') hj]
    have h := ih (hstep k (Finset.mem_sdiff.mpr ⟨hu, by simpa using he⟩))
    simp only [Fin.val_castSucc] at h
    simp only [Fin.val_succ]
    refine ⟨by omega, fun j hj hj' => ?_⟩
    rcases eq_or_ne j k with rfl | hn
    · exact hu
    · exact h.2 j hj (by omega)

private theorem lower (hs : Bounded s n) (hf : RegisterSufficiencyFeasible (machine n s K)) :
    ∃ p : Equiv.Perm (Fin n), ∀ t : Fin n, s.countP (spans (rank p) t.val) ≤ K := by
  obtain ⟨v, S, hcap, hz, _, hstep⟩ := hf
  have need (w u : Node n s.length) (h : (w.val, u.val) ∈ arcs n s) :
      v.symm u < v.symm w ∧ ∀ j, v.symm u ≤ j → j < v.symm w → u ∈ S j.succ := by
    have hu := (hstep (v.symm w)).2.2 u (by rw [v.apply_symm_apply w]; exact h)
    exact retained v S hz (fun i => (hstep i).2.1) u _ hu
  have mono (x : Fin n) : StrictMono fun k : Slot s.length => v.symm (row x k) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro k
    exact (need _ _ (adj_iff.mpr ⟨x, k, rfl, Or.inl rfl⟩)).1
  let mid : Slot s.length := ⟨s.length, by omega⟩
  let q (x : Fin n) := v.symm (row x mid)
  let o := Tuple.sort q
  have ord : Monotone (q ∘ o) := Tuple.monotone_sort q
  refine ⟨o.symm, fun t => ?_⟩
  rw [← active_card]
  refine (Finset.card_le_card_of_injOn (src n) (t := S (q (o t)).succ) ?_
    (fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val (size n s.length)) h))).trans (hcap _)
  intro j hj
  have hj' := (Finset.mem_filter.mp hj).2
  obtain ⟨hu, hw⟩ := hs _ (List.get_mem s j)
  let x : Fin n := ⟨(s.get j).1, hu⟩
  let y : Fin n := ⟨(s.get j).2, hw⟩
  change spans (rank o.symm) t.val (x.val, y.val) = true at hj'
  simp only [spans, rank_val, decide_eq_true_eq, min_le_iff, le_max_iff] at hj'
  have uses (z : Fin n) (h : (s.get j).1 = z.val ∨ (s.get j).2 = z.val) :
      v.symm (src n j) < q z ∧
        ∀ i, v.symm (src n j) ≤ i → i ≤ q z → src n j ∈ S i.succ := by
    obtain ⟨a, b, ha, hb, h₁, h₂⟩ := read_twice z j h
    exact ⟨(need _ _ h₁).1.trans_le ((mono z).monotone (show a ≤ mid from ha)),
      fun i hi hi' => (need _ _ h₂).2 i hi (hi'.trans_lt (mono z (show mid < b from hb)))⟩
  have hx := uses x (Or.inl rfl)
  have hy := uses y (Or.inr rfl)
  have first : v.symm (src n j) ≤ q (o t) := by
    rcases hj'.1 with h | h
    · exact hx.1.le.trans (by simpa using ord (show o.symm x ≤ t from h))
    · exact hy.1.le.trans (by simpa using ord (show o.symm y ≤ t from h))
  rcases hj'.2 with h | h
  · exact hx.2 _ first (by simpa using ord (show t ≤ o.symm x from h))
  · exact hy.2 _ first (by simpa using ord (show t ≤ o.symm y from h))

/-! ### Processing one row at a time attains the bound up to one register per row -/

open Classical in
private noncomputable def live (E : Pairs) (q : Equiv.Perm (Fin n)) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u => (q u).val < i ∧
    ((∀ w : Fin n, (w.val, u.val) ∉ E) ∨ ∃ w : Fin n, (w.val, u.val) ∈ E ∧ i ≤ (q w).val)

private theorem schedule (E : Pairs) (q : Equiv.Perm (Fin n))
    (ht : ∀ w u, (w.val, u.val) ∈ E → q u < q w)
    (hb : ∀ v, (live E q ((q v).val + 1)).card ≤ K) :
    RegisterSufficiencyFeasible (n, E, K) := by
  classical
  let S := fun i : Fin (n + 1) => live E q i.val
  have hz : S 0 = ∅ := by simp [S, live]
  refine ⟨q.symm, S, ?_, hz, ?_, ?_⟩
  · refine Fin.cases (by simp [hz]) fun i => ?_
    simpa only [S, Fin.val_succ, q.apply_symm_apply] using hb (q.symm i)
  · exact fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (q u).isLt, Or.inl hu⟩
  · intro i
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_⟩, ?_, ?_⟩
    · by_cases h : ∀ w : Fin n, (w.val, (q.symm i).val) ∉ E
      · exact Or.inl h
      push Not at h
      obtain ⟨w, hw⟩ := h
      have hh := ht w _ hw
      rw [q.apply_symm_apply] at hh
      exact Or.inr ⟨w, hw, hh⟩
    · intro u hu
      obtain ⟨hu, hne⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨_, hlo, hr⟩ := Finset.mem_filter.mp hu
      have hn : q u ≠ i := fun h => hne (Finset.mem_singleton.mpr (q.eq_symm_apply.mpr h))
      simp only [Fin.val_succ] at hlo hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.val_castSucc]; omega,
        hr.imp_right ?_⟩
      rintro ⟨w, hw, h⟩
      exact ⟨w, hw, Nat.le_of_succ_le h⟩
    · intro u hu
      have hh := ht (q.symm i) u hu
      rw [q.apply_symm_apply] at hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh, Or.inr ⟨q.symm i, hu, by simp⟩⟩

private def block (s : Pairs) (r : ℕ → ℕ) (u : Node n s.length) : ℕ :=
  Sum.elim (fun j : Fin s.length => min (r (s.get j).1) (r (s.get j).2))
    (fun a : Fin (n * (s.length + s.length + 1)) => r (finProdFinEquiv.symm a :
      Fin n × Slot s.length).1.val) (finSumFinEquiv.symm u)

private theorem block_row (s : Pairs) (r : ℕ → ℕ) (x : Fin n) (k : Slot s.length) :
    block s r (row x k) = r x.val := by
  simp only [block, row, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, Equiv.symm_apply_apply]

private theorem block_src (s : Pairs) (r : ℕ → ℕ) (j : Fin s.length) :
    block s r (src n j) = min (r (s.get j).1) (r (s.get j).2) := by simp [block, src]

private theorem node_cases (u : Node n m) :
    (∃ j, u = src n j) ∨ ∃ x k, u = row x k := by
  obtain ⟨j | a, rfl⟩ := finSumFinEquiv.surjective u
  · exact Or.inl ⟨j, rfl⟩
  · obtain ⟨⟨x, k⟩, rfl⟩ := (finProdFinEquiv (m := n) (n := m + m + 1)).surjective a
    exact Or.inr ⟨x, k, rfl⟩

private theorem order_blocks (b : Fin n → ℕ) :
    ∃ q : Equiv.Perm (Fin n), ∀ u v, q u < q v ↔ b u < b v ∨ (b u = b v ∧ u < v) := by
  let key (u : Fin n) := toLex (b u, u)
  let o := Tuple.sort key
  have hi : Function.Injective key := fun u v h => congrArg (fun p => (ofLex p).2) h
  have hm : StrictMono (key ∘ o) := (Tuple.monotone_sort key).strictMono_of_injective
    (hi.comp o.injective)
  refine ⟨o.symm, fun u v => ?_⟩
  rw [← hm.lt_iff_lt]
  simp only [Function.comp_apply, o.apply_symm_apply, key, Prod.Lex.toLex_lt_toLex]

private theorem row_count (q : Equiv.Perm (Node n s.length))
    (hm : ∀ x : Fin n, StrictMono fun k : Slot s.length => q (row x k)) (i : ℕ) :
    (Finset.univ.filter fun p : Fin n × Slot s.length => row p.1 p.2 ∈ live (arcs n s) q i).card
      ≤ n := by
  have last (x : Fin n) (k l : Slot s.length) (h : row x k ∈ live (arcs n s) q i)
      (h' : row x l ∈ live (arcs n s) q i) : l ≤ k := by
    by_contra! hkl
    let a : Fin (s.length + s.length) := ⟨k.val, Nat.lt_of_lt_of_le hkl (Nat.le_of_lt_succ l.isLt)⟩
    have he : ((row x a.succ).val, (row x k).val) ∈ arcs n s :=
      adj_iff.mpr ⟨x, a, rfl, Or.inl rfl⟩
    rcases (Finset.mem_filter.mp h).2.2 with hno | ⟨w, hw, hi⟩
    · exact hno _ he
    obtain ⟨y, j, rfl, heq | ⟨heq, _⟩⟩ := adj_iff.mp hw
    · obtain ⟨rfl, rfl⟩ := row_inj heq
      have hl := (Finset.mem_filter.mp h').2.1
      exact (not_lt_of_ge ((hm x).monotone (show j.succ ≤ l from hkl)))
        (show q (row x l) < q (row x j.succ) from hl.trans_le hi)
    · exact (src_lt_row _ _ _).ne heq.symm
  apply le_trans _ (show (Finset.univ : Finset (Fin n)).card ≤ n by simp)
  apply Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _)
  rintro ⟨x, k⟩ hk ⟨y, l⟩ hl (hxy : x = y)
  subst y
  have a := (Finset.mem_filter.mp hk).2
  have b := (Finset.mem_filter.mp hl).2
  exact Prod.ext rfl (le_antisymm (last x l k b a) (last x k l a b))

private theorem upper (hs : Bounded s n) (p : Equiv.Perm (Fin n))
    (hb : ∀ t < n, s.countP (spans (rank p) t) + n ≤ K) :
    RegisterSufficiencyFeasible (machine n s K) := by
  let r := rank p
  let b := block (n := n) s r
  obtain ⟨q, ord⟩ := order_blocks b
  have mono (x : Fin n) : StrictMono fun k : Slot s.length => q (row x k) := by
    intro k l h
    exact (ord _ _).mpr (Or.inr ⟨by simp only [b, block_row], row_mono x h⟩)
  have weak {u v} (h : q u ≤ q v) : b u ≤ b v := by
    rcases h.eq_or_lt with he | hl
    · exact le_of_eq (congrArg b (q.injective he))
    · exact ((ord _ _).mp hl).elim le_of_lt (fun he => he.1.le)
  have hlt {x : ℕ} (hx : x < n) : r x < n := by
    simpa only [r, rank, dite_eq_left hx] using (p ⟨x, hx⟩).isLt
  have small (v : Node n s.length) : b v < n := by
    rcases node_cases v with ⟨j, rfl⟩ | ⟨x, k, rfl⟩
    · rw [show b (src n j) = _ from block_src s r j]
      exact lt_of_le_of_lt (min_le_left _ _) (hlt (hs _ (List.get_mem s j)).1)
    · exact (block_row s r x k).trans_lt (hlt x.isLt)
  refine schedule (arcs n s) q ?_ ?_
  · intro w u hadj
    obtain ⟨x, k, rfl, rfl | ⟨rfl, h⟩⟩ := adj_iff.mp hadj
    · exact mono x Fin.castSucc_lt_succ
    · have le : b (src n (scan k)) ≤ b (row x k.succ) := by
        simp only [b, block_src, block_row]
        rcases h with h | h <;> rw [h] <;> simp
      exact (ord _ _).mpr (le.lt_or_eq.imp_right fun h => ⟨h, src_lt_row _ _ _⟩)
  intro v
  let i := (q v).val + 1
  let L := live (arcs n s) q i
  let A := active s r (b v)
  let B := Finset.univ.filter fun z : Fin n × Slot s.length => row z.1 z.2 ∈ L
  have sub : L ⊆ A.image (src n) ∪ B.image (fun z => row z.1 z.2) := by
    intro u hu
    rcases node_cases u with ⟨j, rfl⟩ | ⟨x, k, rfl⟩
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, ?_, rfl⟩)
      obtain ⟨_, hlo, hr⟩ := Finset.mem_filter.mp hu
      have hmin := weak (show q (src n j) ≤ q v from Nat.le_of_lt_succ hlo)
      simp only [b, block_src] at hmin
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ?_⟩
      refine ⟨hmin, ?_⟩
      rcases hr with ho | ⟨w, he, hi⟩
      · obtain ⟨a, _, _, _, ha, _⟩ := read_twice (n := n)
          (⟨(s.get j).1, (hs _ (List.get_mem s j)).1⟩ : Fin n) j (Or.inl rfl)
        exact (ho _ ha).elim
      obtain ⟨x, k, rfl, heq | ⟨heq, h⟩⟩ := adj_iff.mp he
      · exact ((src_lt_row _ _ _).ne heq).elim
      have hj : j = scan k := Fin.ext (congrArg (@Fin.val (size n s.length)) heq)
      subst j
      apply (weak (show q v < q (row x k.succ) from hi).le).trans
      simp only [b, block_row]
      rcases h with h | h <;> rw [h] <;> simp
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(x, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
  have ha : A.card = s.countP (spans r (b v)) := active_card _ _ _
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add (Finset.card_image_le.trans ha.le)
      (Finset.card_image_le.trans (row_count q mono i))).trans (hb _ (small v))))

/-! ### The complete layers and the cut discount -/

private def square (n : ℕ) : Pairs := List.range n ×ˢ List.range n

private def same (a b : Pair) : Bool := decide (a.1 = b.1) && decide (a.2 = b.2)

private def layer (n : ℕ) (e : Pair) : Pairs :=
  (e.1, e.1) :: (e.2, e.2) :: (square n).filter fun a => !same a e

private def sources (n : ℕ) (es : Pairs) : Pairs :=
  let all := square n ++ es.flatMap (layer n)
  (List.range (n + 1)).flatMap fun _ => all

private def splitAt (r : ℕ → ℕ) (t : ℕ) (e : Pair) : Bool :=
  decide ((r e.1 < t ∧ t < r e.2) ∨ (r e.2 < t ∧ t < r e.1))

private theorem bounded_sources (hes : Bounded s n) : Bounded (sources n s) n := by
  have sq : Bounded (square n) n := by rintro ⟨x, y⟩; simp [square]
  intro a ha
  obtain ⟨_, _, ha⟩ := List.mem_flatMap.mp ha
  rcases List.mem_append.mp ha with h | h
  · exact sq _ h
  obtain ⟨e, he, ha⟩ := List.mem_flatMap.mp h
  obtain ⟨hu, hv⟩ := hes _ he
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨hu, hu⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨hv, hv⟩
  exact sq _ (List.mem_filter.mp ha).1

private theorem layer_count (r : ℕ → ℕ) (t : ℕ) (e : Pair) (he : e.1 < n ∧ e.2 < n)
    (hne : r e.1 ≠ r e.2) :
    (layer n e).countP (spans r t) + (if splitAt r t e then 1 else 0) =
      (square n).countP (spans r t) := by
  let rest := (square n).filter fun a => !same a e
  have hd : (square n).Nodup := List.nodup_range.product List.nodup_range
  have eq (a : Pair) : same a e = true ↔ a = e := by simp [same, Prod.ext_iff]
  have hm : e ∈ square n := List.mem_product.mpr ⟨List.mem_range.mpr he.1, List.mem_range.mpr he.2⟩
  have hp : (e :: rest).Perm (square n) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr
      ⟨by simp [same], hd.filter _⟩) hd).mpr
    intro a
    by_cases h : a = e
    · simp [h, hm]
    · have ha : same a e = false := Bool.eq_false_iff.mpr (mt (eq a).mp h)
      simp [h, ha]
  rw [← hp.countP_eq (spans r t)]
  change ((e.1, e.1) :: (e.2, e.2) :: rest).countP _ + _ = _
  simp only [List.countP_cons, spans, splitAt, decide_eq_true_eq, min_self, max_self]
  split_ifs <;> omega

private theorem sources_count (hes : Bounded s n) (r : ℕ → ℕ) (t : ℕ)
    (hne : ∀ e ∈ s, r e.1 ≠ r e.2) :
    (sources n s).countP (spans r t) + (n + 1) * s.countP (splitAt r t) =
      (n + 1) * ((s.length + 1) * (square n).countP (spans r t)) := by
  have times (l : List ℕ) (a : Pairs) :
      (l.flatMap fun _ => a).countP (spans r t) = l.length * a.countP (spans r t) := by
    induction l with
    | nil => simp
    | cons x l ih => rw [List.flatMap_cons, List.length_cons, List.countP_append, ih,
        Nat.succ_mul, Nat.add_comm]
  have total : (s.flatMap (layer n)).countP (spans r t) + s.countP (splitAt r t) =
      s.length * (square n).countP (spans r t) := by
    induction s with
    | nil => simp
    | cons e es ih =>
      have h := layer_count r t e (hes e (by simp)) (hne e (by simp))
      have hi := ih (fun a ha => hes a (List.mem_cons_of_mem _ ha))
        (fun a ha => hne a (List.mem_cons_of_mem _ ha))
      rw [List.flatMap_cons, List.countP_append, List.countP_cons, List.length_cons, Nat.succ_mul]
      omega
  rw [sources, times, List.length_range, ← Nat.mul_add, List.countP_append, Nat.add_assoc,
    total, Nat.succ_mul s.length, Nat.add_comm ((square n).countP _)]

private theorem product_count (f : ℕ → Bool) (l k : List ℕ) :
    (l ×ˢ k).countP (fun a => f a.1 && f a.2) = l.countP f * k.countP f := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.product_cons, List.countP_append, List.countP_map, ih, List.countP_cons, Nat.add_mul]
    cases h : f x <;> simp [Function.comp_def, h, Nat.add_comm]

private theorem rank_count (p : Equiv.Perm (Fin n)) (t : ℕ) (ht : t ≤ n) :
    (List.range n).countP (fun x => decide (rank p x < t)) = t := by
  have hp : ((List.range n).map (rank p)).Perm (List.range n) := by
    apply (List.perm_ext_iff_of_nodup _ List.nodup_range).mpr
    · intro x
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa only [rank, dite_eq_left hy] using (p ⟨y, hy⟩).isLt
      · intro hx
        exact ⟨(p.symm ⟨x, hx⟩).val, (p.symm ⟨x, hx⟩).isLt, by rw [rank_val, p.apply_symm_apply]⟩
    · apply List.Nodup.map_on _ List.nodup_range
      intro x hx y hy h
      have he : p ⟨x, List.mem_range.mp hx⟩ = p ⟨y, List.mem_range.mp hy⟩ := by
        apply Fin.ext
        simpa only [rank, dite_eq_left (List.mem_range.mp hx), dite_eq_left (List.mem_range.mp hy)]
          using h
      exact congrArg Fin.val (p.injective he)
  have he := hp.countP_eq (fun x => decide (x < t))
  rw [List.countP_map] at he
  refine he.trans ?_
  rw [← List.nodup_range.card_eq_countP (P := fun x => x < t)]
  have h : ((List.range n).toFinset.filter fun x => x < t) = Finset.range t := by
    ext; simp; omega
  rw [h, Finset.card_range]

private theorem square_count (p : Equiv.Perm (Fin n)) (t : ℕ) (ht : t < n) :
    (square n).countP (spans (rank p) t) + t * t + (n - (t + 1)) * (n - (t + 1)) = n * n := by
  let lo := fun x => decide (rank p x < t)
  let hi := fun x => !decide (rank p x < t + 1)
  have hl : (List.range n).countP lo = t := rank_count p t ht.le
  have hh : (List.range n).countP hi = n - (t + 1) := by
    have he := (List.range n).length_eq_countP_add_countP (fun x => decide (rank p x < t + 1))
    rw [List.length_range, rank_count p _ ht] at he
    exact Nat.eq_sub_of_add_eq' he.symm
  have part (l : Pairs) : l.countP (spans (rank p) t) + l.countP (fun a => lo a.1 && lo a.2) +
      l.countP (fun a => hi a.1 && hi a.2) = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.countP_cons, List.length_cons, Bool.and_eq_true, Bool.not_eq_true',
        spans, lo, hi, decide_eq_true_eq, decide_eq_false_iff_not] at *
      split_ifs <;> omega
  have he := part (square n)
  rw [square, product_count, product_count, hl, hh, List.length_product, List.length_range] at he
  exact he

private def peak (m : ℕ) : ℕ := 2 * m * m + 4 * m + 1

private theorem peak_eq (p : Equiv.Perm (Fin (m + m + 1))) :
    (square (m + m + 1)).countP (spans (rank p) m) = peak m := by
  have h := square_count p m (by omega)
  rw [show m + m + 1 - (m + 1) = m by omega] at h
  unfold peak
  nlinarith

private theorem off_peak (p : Equiv.Perm (Fin (m + m + 1))) {t : ℕ}
    (ht : t < m + m + 1) (hne : t ≠ m) :
    (square (m + m + 1)).countP (spans (rank p) t) + 1 ≤ peak m := by
  have h := square_count p t ht
  generalize hu : m + m + 1 - (t + 1) = u at h
  have hsum : u + t = m + m := by omega
  have sep (a b : ℕ) (hab : a + 2 ≤ b) : 2 * a * b + 4 ≤ a * a + b * b := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    linarith only [Nat.zero_le d, Nat.zero_le (d * d)]
  have gap : 2 * t * u + 4 ≤ t * t + u * u := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact sep _ _ (by omega)
    · linarith only [sep u t (by omega)]
  have hsq : (u + t) * (u + t) = (m + m) * (m + m) := by rw [hsum]
  unfold peak
  linarith only [gap, hsq, h]

/-! ### Transferring cuts to the middle row -/

-- With one layer per edge and one intact layer, moving off center saves more than
-- the entire cut threshold. Repeating the layers n + 1 times makes a unit shortfall
-- at the center cost more than all n chain registers together.
private def budget (m l k : ℕ) : ℕ :=
  let n := m + m + 1
  (n + 1) * ((l + 1) * peak m - k) + n

private def build (m : ℕ) (s : Pairs) (k : ℕ) : RegisterSufficiencyInstance :=
  let n := m + m + 1
  machine n (sources n s) (budget m s.length k)

private theorem build_iff (hes : Bounded s m) (hne : ∀ e ∈ s, e.1 ≠ e.2)
    (hk : K ≤ s.length) :
    (WellFormed (build m s K) ∧ RegisterSufficiencyFeasible (build m s K)) ↔
      ∃ p : Equiv.Perm (Fin (m + m + 1)), K ≤ s.countP (splitAt (rank p) m) := by
  let n := m + m + 1
  let cost := (s.length + 1) * peak m
  have hcost : K ≤ cost := hk.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _
    (show 0 < peak m by unfold peak; omega)))
  have hs : Bounded s n := fun e he => by
    obtain ⟨hx, hy⟩ := hes e he
    unfold n; omega
  have count (p : Equiv.Perm (Fin n)) (t : ℕ) := sources_count hs (rank p) t (by
    intro e he h
    obtain ⟨hx, hy⟩ := hs e he
    simp only [rank, dite_eq_left hx, dite_eq_left hy] at h
    exact hne e he (congrArg Fin.val (p.injective (Fin.ext h))))
  have center (p : Equiv.Perm (Fin n)) :
      (sources n s).countP (spans (rank p) m) + (n + 1) * s.countP (splitAt (rank p) m) =
        (n + 1) * cost := by
    have h := count p m
    rw [peak_eq] at h
    exact h
  constructor
  · rintro ⟨_, hf⟩
    obtain ⟨p, hp⟩ := lower (bounded_sources hs) (K := budget m s.length K) hf
    refine ⟨p, ?_⟩
    have h := hp ⟨m, by unfold n; omega⟩
    change (sources n s).countP (spans (rank p) m) ≤ (n + 1) * (cost - K) + n at h
    by_contra! hlt
    have hi := Nat.mul_le_mul_left (n + 1) (show s.countP (splitAt (rank p) m) + 1 ≤ K from hlt)
    rw [Nat.mul_add, Nat.mul_one] at hi
    have ht := congrArg ((n + 1) * ·) (Nat.sub_add_cancel hcost)
    simp only [Nat.mul_add] at ht
    have := center p
    omega
  · rintro ⟨p, hp⟩
    have hk' : 0 < budget m s.length K := by simp only [budget]; omega
    refine ⟨machine_wf _ _ hk', upper (bounded_sources hs) p ?_⟩
    intro t ht
    change (sources n s).countP (spans (rank p) t) + n ≤ (n + 1) * (cost - K) + n
    apply Nat.add_le_add_right
    have ht' : (sources n s).countP (spans (rank p) t) + (n + 1) * K ≤ (n + 1) * cost := by
      by_cases h : t = m
      · subst t
        exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hp) _).trans (center p).le
      have hgap := Nat.mul_le_mul_left (s.length + 1) (off_peak p ht h)
      rw [Nat.mul_add, Nat.mul_one] at hgap
      have hle : (s.length + 1) * (square n).countP (spans (rank p) t) + K ≤ cost :=
        (Nat.add_le_add_left (hk.trans (Nat.le_succ _)) _).trans hgap
      have ha := Nat.mul_le_mul_left (n + 1) hle
      rw [Nat.mul_add, ← count p t] at ha
      omega
    rw [Nat.mul_sub]
    omega

-- Exchanging each unselected slot with its private isolated partner puts all selected
-- vertices to the left of the middle and all other input vertices to the right.
private theorem place (m : ℕ) (A : Finset ℕ) : ∃ p : Equiv.Perm (Fin (m + m + 1)),
    ∀ x < m, (x ∈ A → rank p x < m) ∧ (x ∉ A → m < rank p x) := by
  let f (x : ℕ) := if x < m ∧ x ∉ A then x + (m + 1)
    else if m < x ∧ x - (m + 1) ∉ A then x - (m + 1) else x
  let g : Fin (m + m + 1) → Fin (m + m + 1) := fun x =>
    ⟨f x.val, by unfold f; split_ifs <;> omega⟩
  have hg : Function.Involutive g := by
    intro x
    apply Fin.ext
    change f (f x.val) = x.val
    by_cases h : x.val < m ∧ x.val ∉ A
    · rw [show f x.val = x.val + (m + 1) from ite_eq_left h]
      simp [f, h.2, show m < x.val + (m + 1) by omega, show ¬x.val + (m + 1) < m by omega]
    by_cases h' : m < x.val ∧ x.val - (m + 1) ∉ A
    · have he : f x.val = x.val - (m + 1) := by simp only [f, ite_eq_right h, ite_eq_left h']
      rw [he]
      have hl : x.val - (m + 1) < m := by omega
      simp only [f, ite_eq_left (And.intro hl h'.2), Nat.sub_add_cancel h'.1]
    · simp only [f, ite_eq_right h, ite_eq_right h']
  refine ⟨⟨g, g, hg, hg⟩, fun x hx => ?_⟩
  have hl : x < m + m + 1 := by omega
  simp only [rank, dite_eq_left hl]
  change (x ∈ A → f x < m) ∧ (x ∉ A → m < f x)
  simp [f, hx, show ¬m < x by omega]
  split <;> simp_all; omega

private def ends (es : Pairs) := es.map Prod.fst ++ es.map Prod.snd

-- A binary vertex count may be exponentially larger than the input. The number of
-- smaller endpoint occurrences gives distinct, polynomially bounded names.
private def code (l : List ℕ) (x : ℕ) : ℕ := l.countP fun y => decide (y < x)

private def compress (l : List ℕ) (es : Pairs) : Pairs :=
  es.map fun e => (code l e.1, code l e.2)

private theorem code_inj {l : List ℕ} {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l)
    (he : code l x = code l y) : x = y := by
  have inc (a b : ℕ) (hab : a < b) (u : List ℕ) (ha : a ∈ u) : code u a < code u b := by
    induction u with
    | nil => simp at ha
    | cons c u ih =>
      simp only [code, List.countP_cons, decide_eq_true_eq] at *
      rcases List.mem_cons.mp ha with rfl | ha
      · have hle := List.countP_mono_left (l := u) (p := fun z => decide (z < a))
          (q := fun z => decide (z < b)) (by simp only [decide_eq_true_eq]; intros; omega)
        split_ifs <;> omega
      · have := ih ha
        split_ifs <;> omega
  rcases lt_trichotomy x y with h | h | h
  · exact ((inc _ _ h l hx).ne he).elim
  · exact h
  · exact ((inc _ _ h l hy).ne he.symm).elim

private theorem ends_mem {e : Pair} (he : e ∈ s) : e.1 ∈ ends s ∧ e.2 ∈ ends s :=
  ⟨List.mem_append_left _ (List.mem_map_of_mem he),
    List.mem_append_right _ (List.mem_map_of_mem he)⟩

private def reduction (i : MaxCutInstance) : RegisterSufficiencyInstance :=
  let l := ends i.2.1
  build l.length (compress l i.2.1) i.2.2

private theorem reduction_iff {i : MaxCutInstance} (hw : MaxCut.WellFormed i)
    (hk : i.2.2 ≤ i.2.1.length) :
    (WellFormed (reduction i) ∧ RegisterSufficiencyFeasible (reduction i)) ↔ MaxCutFeasible i := by
  let l := ends i.2.1
  let es := compress l i.2.1
  have hlt (x : ℕ) (hx : x ∈ l) : code l x < l.length :=
    List.countP_lt_length_iff.mpr ⟨x, hx, by simp⟩
  have hb : Bounded es l.length := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact ⟨hlt _ (ends_mem he).1, hlt _ (ends_mem he).2⟩
  have hn : ∀ a ∈ es, a.1 ≠ a.2 := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact fun h => (hw.2 e he).2.2.1 (code_inj (ends_mem he).1 (ends_mem he).2 h)
  refine (build_iff hb hn (K := i.2.2) (by simpa [es, compress] using hk)).trans ?_
  constructor
  · rintro ⟨p, hp⟩
    let S := (Finset.range i.1).filter fun x => rank p (code l x) < l.length
    let P := fun e : Pair => splitAt (rank p) l.length (code l e.1, code l e.2)
    refine ⟨S, fun _ h => Finset.mem_range.mp (Finset.mem_filter.mp h).1,
      i.2.1.filter P, List.filter_sublist, ?_, ?_⟩
    · rw [← List.countP_eq_length_filter]
      simp only [es, compress, List.countP_map] at hp
      exact hp
    · intro e he
      obtain ⟨he, hc⟩ := List.mem_filter.mp he
      obtain ⟨hu, hv, _⟩ := hw.2 e he
      simp only [P, splitAt, decide_eq_true_eq] at hc
      simp only [S, Finset.mem_filter, Finset.mem_range, hu, hv, true_and]
      omega
  · rintro ⟨S, _, cut, hsub, hl, hc⟩
    let A := (l.toFinset ∩ S).image (code l)
    have mem (x : ℕ) (hx : x ∈ l) : code l x ∈ A ↔ x ∈ S := by
      constructor
      · intro h
        obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
        obtain ⟨hy, hS⟩ := Finset.mem_inter.mp hy
        rwa [← code_inj (List.mem_toFinset.mp hy) hx he]
      · exact fun h => Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr
          ⟨List.mem_toFinset.mpr hx, h⟩, rfl⟩
    obtain ⟨p, hp⟩ := place l.length A
    refine ⟨p, ?_⟩
    simp only [es, compress, List.countP_map]
    rw [List.countP_eq_length_filter]
    let P := fun e : Pair => splitAt (rank p) l.length (code l e.1, code l e.2)
    have hs : cut.filter P = cut := by
      apply List.filter_eq_self.mpr
      intro e he
      obtain ⟨hu, hv⟩ := ends_mem (hsub.subset he)
      have hx := hp _ (hlt _ hu)
      have hy := hp _ (hlt _ hv)
      rw [mem _ hu] at hx
      rw [mem _ hv] at hy
      simp only [P, splitAt, decide_eq_true_eq]
      rcases hc e he with h | h
      · exact Or.inl ⟨hx.1 h.1, hy.2 h.2⟩
      · exact Or.inr ⟨hy.1 h.2, hx.2 h.1⟩
    have hf := hsub.filter P
    rw [hs] at hf
    exact hl.trans hf.length_le

/-! ### Checking the input, including vertices absent from the edge list -/

private def validEdge (i : MaxCutInstance) (e : Pair) : Bool :=
  decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
    decide (i.2.1.countP (fun a => same a e) = 1) &&
    decide (i.2.1.countP (fun a => same a (e.2, e.1)) = 0)

private def valid (i : MaxCutInstance) : Bool :=
  decide (i.2.1.countP (fun e => !validEdge i e) = 0) &&
    decide ((ends i.2.1).countP (fun x =>
      !decide ((ends i.2.1).countP (fun y => decide (y = x)) < 4)) = 0) &&
    decide (0 < i.2.2) && !decide (i.2.1.length < i.2.2)

private theorem edges_iff (i : MaxCutInstance) :
    i.2.1.countP (fun e => !validEdge i e) = 0 ↔ MaxCut.WellFormed i := by
  have cnt (e : Pair) : i.2.1.countP (fun a => same a e) = i.2.1.count e := by
    rw [List.count_eq_countP]
    exact List.countP_congr fun a _ => by simp [same, Prod.ext_iff]
  simp only [List.countP_eq_zero, Bool.not_eq_true', Bool.not_eq_false, validEdge,
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, cnt, List.count_eq_zero]
  constructor
  · intro h
    refine ⟨List.nodup_iff_count_le_one.mpr (fun a => ?_), fun e he => ?_⟩
    · by_cases ha : a ∈ i.2.1
      · exact (h _ ha).1.2.le
      · rw [List.count_eq_zero.mpr ha]; omega
    · obtain ⟨⟨⟨⟨hx, hy⟩, hn⟩, _⟩, hr⟩ := h _ he
      exact ⟨hx, hy, hn, hr⟩
  · rintro ⟨hd, h⟩ e he
    obtain ⟨hx, hy, hn, hr⟩ := h _ he
    exact ⟨⟨⟨⟨hx, hy⟩, hn⟩, List.count_eq_one_of_mem hd he⟩, hr⟩

-- As in DominatingSetBipartiteMaxDegreeThreeMemNP, symmetrizing the edge list
-- gives a bijection between neighbors and occurrences of a vertex as a first endpoint.
open Classical in
private theorem degree_count {i : MaxCutInstance} (hw : MaxCut.WellFormed i) (v : Fin i.1) :
    (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1).degree v =
      (ends i.2.1).countP (fun y => decide (y = v.val)) := by
  let E := i.2.1 ++ i.2.1.map Prod.swap
  have hd : E.Nodup := by
    refine List.nodup_append.mpr ⟨hw.1, hw.1.map Prod.swap_injective, ?_⟩
    intro a ha b hb he
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hb
    subst a
    exact (hw.2 e he').2.2.2 ha
  have mem (a b : ℕ) : (a, b) ∈ E ↔ (a, b) ∈ i.2.1 ∨ (b, a) ∈ i.2.1 := by simp [E]
  have he : ends i.2.1 = E.map Prod.fst := by simp [ends, E, Function.comp_def]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, List.countP_map,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hd.filter _)]
  refine Finset.card_bij (fun u _ => (v.val, u.val)) ?_ ?_ ?_
  · intro u hu
    have ha := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(mem _ _).mpr ha.2, by simp⟩)
  · exact fun _ _ _ _ h => Fin.ext (Prod.mk.inj h).2
  · rintro ⟨a, b⟩ hab
    obtain ⟨he, ha⟩ := List.mem_filter.mp (List.mem_toFinset.mp hab)
    have eq : a = v.val := of_decide_eq_true ha
    subst a
    have hh := (mem _ _).mp he
    have hb : b < i.1 ∧ v.val ≠ b := by
      rcases hh with h | h
      · exact ⟨(hw.2 _ h).2.1, (hw.2 _ h).2.2.1⟩
      · exact ⟨(hw.2 _ h).1, Ne.symm (hw.2 _ h).2.2.1⟩
    exact ⟨⟨b, hb.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ⟨fun h => hb.2 (congrArg Fin.val h), hh⟩, rfl⟩

open Classical in
private theorem valid_iff (i : MaxCutInstance) : valid i = true ↔
    SimpleMaxCutDegreeThree.WellFormed i ∧ i.2.2 ≤ i.2.1.length := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, edges_iff,
    SimpleMaxCutDegreeThree.WellFormed]
  rw [List.countP_eq_zero]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, not_le]
  constructor
  · rintro ⟨⟨⟨hw, h⟩, hk⟩, hl⟩
    refine ⟨⟨hw, fun v => ?_, hk⟩, hl⟩
    rw [degree_count hw]
    by_cases hv : v.val ∈ ends i.2.1
    · exact Nat.le_of_lt_succ (h v.val hv)
    · rw [List.countP_eq_zero.mpr (by
        simp only [decide_eq_true_eq]; exact fun y hy he => hv (he ▸ hy))]
      exact Nat.zero_le _
  · rintro ⟨⟨hw, hd, hk⟩, hl⟩
    refine ⟨⟨⟨hw, fun x hx => ?_⟩, hk⟩, hl⟩
    have hx' : x < i.1 := by
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact (hw.2 _ he).1
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact (hw.2 _ he).2.1
    exact Nat.lt_succ_of_le ((degree_count hw ⟨x, hx'⟩) ▸ hd ⟨x, hx'⟩)

private def reject : RegisterSufficiencyInstance := (0, [], 0)

private def convertInput (i : MaxCutInstance) : RegisterSufficiencyInstance :=
  if valid i then reduction i else reject

private theorem correct (i : MaxCutInstance) :
    (SimpleMaxCutDegreeThree.WellFormed i ∧
      SimpleMaxCutDegreeThree.SimpleMaxCutDegreeThreeFeasible i) ↔
      WellFormed (convertInput i) ∧ RegisterSufficiencyFeasible (convertInput i) := by
  unfold convertInput
  split
  next h =>
    obtain ⟨hw, hk⟩ := (valid_iff i).mp h
    exact (and_iff_right hw).trans (reduction_iff hw.1 hk).symm
  next h =>
    constructor
    · rintro ⟨hw, _, _, cut, hs, hl, _⟩
      exact (h ((valid_iff i).mpr ⟨hw, hl.trans hs.length_le⟩)).elim
    · exact fun he => (Nat.lt_irrefl 0 he.1.1.2.2.2).elim

/-! ### Polynomial time on the actual encoding -/

section Encoding

open PolyRaw (pair fst snd const natAdd natMul natSub boolOp listMap listFlatMap)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun x => decide (f x = g x) := (pair hf hg).comp PolyRaw.natEq

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun x => decide (f x < g x) := (pair hf hg).comp PolyRaw.natLt

private theorem rawNot {f : α → Bool} (hf : PolyRaw f) : PolyRaw fun x => !f x :=
  boolOp (fun a _ => !a) hf hf

private theorem rawSame {f g : α → Pair} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun x => same (f x) (g x) :=
  boolOp (· && ·) (rawEq (hf.comp fst) (hg.comp fst)) (rawEq (hf.comp snd) (hg.comp snd))

private theorem rawFilter {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun z : α × β => p z.1 z.2) : PolyRaw fun x => (l x).filter (p x) := by
  refine (listFlatMap (f := fun x y => if p x y then [y] else []) hl
    (PolyRaw.ite hp (PolyRaw.singleton snd) PolyRaw.nil)).congr fun x => ?_
  generalize l x = a
  induction a with
  | nil => rfl
  | cons y a ih => cases h : p x y <;> simp [h, ih]

private theorem rawCount {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun z : α × β => p z.1 z.2) : PolyRaw fun x => (l x).countP (p x) :=
  ((rawFilter (p := p) hl hp).comp PolyRaw.length).congr fun _ => List.countP_eq_length_filter.symm

private theorem rawProduct {l k : α → List ℕ} (hl : PolyRaw l) (hk : PolyRaw k) :
    PolyRaw fun x => (l x).product (k x) :=
  listFlatMap (f := fun x i => (k x).map (Prod.mk i)) hl
    (listMap (f := fun z j => (z.2, j)) (fst.comp hk) (pair (fst.comp snd) snd))

private theorem rawEnds : PolyRaw ends :=
  PolyRaw.append (listMap (h := fun es : Pairs => es) (f := fun _ e => e.1)
    PolyRaw.id (snd.comp fst)) (listMap (h := fun es : Pairs => es) (f := fun _ e => e.2)
    PolyRaw.id (snd.comp snd))

private theorem rawCompress {l : α → List ℕ} {es : α → Pairs} (hl : PolyRaw l) (he : PolyRaw es) :
    PolyRaw fun x => compress (l x) (es x) := by
  have hcode {v : α × Pair → ℕ} (hv : PolyRaw v) :
      PolyRaw fun q => code (l q.1) (v q) :=
    rawCount (p := fun q y => decide (y < v q)) (fst.comp hl) (rawLt snd (fst.comp hv))
  exact listMap (f := fun x e => (code (l x) e.1, code (l x) e.2)) he
    (pair (hcode (snd.comp fst)) (hcode (snd.comp snd)))

private theorem rawValid : PolyRaw valid := by
  have he : PolyRaw fun i : MaxCutInstance => i.2.1 := snd.comp fst
  have hk : PolyRaw fun i : MaxCutInstance => i.2.2 := snd.comp snd
  have hv : PolyRaw fun q : MaxCutInstance × Pair => validEdge q.1 q.2 := by
    have hcnt {a : MaxCutInstance × Pair → Pair} (ha : PolyRaw a) :
        PolyRaw fun q : MaxCutInstance × Pair => q.1.2.1.countP (fun b => same b (a q)) :=
      rawCount (p := fun q b => same b (a q)) (fst.comp he) (rawSame snd (fst.comp ha))
    have hx : PolyRaw fun q : MaxCutInstance × Pair => q.2.1 := snd.comp fst
    have hy : PolyRaw fun q : MaxCutInstance × Pair => q.2.2 := snd.comp snd
    have hn : PolyRaw fun q : MaxCutInstance × Pair => q.1.1 := fst.comp fst
    exact boolOp (· && ·) (boolOp (· && ·) (boolOp (· && ·)
      (boolOp (· && ·) (rawLt hx hn) (rawLt hy hn)) (rawNot (rawEq hx hy)))
      (rawEq (hcnt snd) (const 1))) (rawEq (hcnt (pair hy hx)) (const 0))
  have hl := he.comp rawEnds
  have hc : PolyRaw fun q : MaxCutInstance × ℕ =>
      (ends q.1.2.1).countP fun y => decide (y = q.2) :=
    rawCount (p := fun q y => decide (y = q.2)) (fst.comp hl) (rawEq snd (fst.comp snd))
  have hdeg := rawCount (p := fun i x => !decide ((ends i.2.1).countP
    (fun y => decide (y = x)) < 4)) hl (rawNot (rawLt hc (const 4)))
  have hbad := rawCount (p := fun i e => !validEdge i e) he (rawNot hv)
  exact boolOp (· && ·) (boolOp (· && ·) (boolOp (· && ·) (rawEq hbad (const 0))
    (rawEq hdeg (const 0))) (rawLt (const 0) hk)) (rawNot (rawLt (he.comp PolyRaw.length) hk))

private theorem rawSources {a : α → ℕ} {es : α → Pairs}
    (hr : PolyRaw fun x => List.range (a x)) (he : PolyRaw es) :
    PolyRaw fun x => sources (a x) (es x) := by
  have hs : PolyRaw fun x => square (a x) := rawProduct hr hr
  have hl : PolyRaw fun q : α × Pair => layer (a q.1) q.2 := by
    have hf := rawFilter (p := fun q : α × Pair => fun e => !same e q.2) (fst.comp hs)
      (rawNot (rawSame snd (fst.comp snd)))
    exact PolyRaw.cons (pair (snd.comp fst) (snd.comp fst))
      (PolyRaw.cons (pair (snd.comp snd) (snd.comp snd)) hf)
  have hall := PolyRaw.append hs (listFlatMap (f := fun x => layer (a x)) he hl)
  have hr' : PolyRaw fun x => List.range (a x + 1) :=
    ((PolyRaw.cons (const 0) hr).comp PolyRaw.rangeLength).congr fun x => by simp
  exact listFlatMap (f := fun x _ => square (a x) ++ (es x).flatMap (layer (a x))) hr'
    (fst.comp hall)

private theorem rawIndex {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw fun x => index (a x) (b x) := PolyRaw.ite (rawLt hb ha) hb (natSub hb ha)

private theorem rawTouches {s : α → Pairs} (hs : PolyRaw s) :
    PolyRaw fun q : α × Pair => touches (s q.1) q.2 := by
  have hi : PolyRaw fun q : α × Pair => index (s q.1).length q.2.2 :=
    rawIndex (fst.comp (hs.comp PolyRaw.length)) (snd.comp snd)
  have hx : PolyRaw fun q : α × Pair => q.2.1 := snd.comp fst
  have hz : PolyRaw fun q : α × Pair => (s q.1).zipIdx := fst.comp (hs.comp PolyRaw.zipIdx)
  exact rawLt (const 0) (rawCount (p := fun q z => decide (z.2 = index (s q.1).length q.2.2) &&
    (decide (z.1.1 = q.2.1) || decide (z.1.2 = q.2.1))) hz
    (boolOp (· && ·) (rawEq (snd.comp snd) (fst.comp hi))
      (boolOp (· || ·) (rawEq (snd.comp (fst.comp fst)) (fst.comp hx))
        (rawEq (snd.comp (fst.comp snd)) (fst.comp hx)))))

private theorem rawArcs {a : α → ℕ} {s : α → Pairs} (hr : PolyRaw fun x => List.range (a x))
    (hs : PolyRaw s) : PolyRaw fun x => arcs (a x) (s x) := by
  have hk : PolyRaw fun x => List.range ((s x).length + (s x).length) :=
    ((PolyRaw.append hs hs).comp PolyRaw.rangeLength).congr fun x => by simp
  have hps : PolyRaw fun x => steps (a x) (s x).length := rawProduct hr hk
  have hlen : PolyRaw fun q : α × Pair => (s q.1).length := fst.comp (hs.comp PolyRaw.length)
  have haddr : PolyRaw fun q : α × Pair => addr (s q.1).length q.2 :=
    natAdd hlen (natAdd (snd.comp snd) (natMul (natAdd (natAdd hlen hlen) (const 1))
      (snd.comp fst)))
  have ht := natAdd haddr (const 1)
  have hf := rawFilter (p := fun x => touches (s x)) hps (rawTouches hs)
  exact PolyRaw.append (listMap (f := fun x p => (addr (s x).length p + 1,
    addr (s x).length p)) hps (pair ht haddr)) (listMap (f := fun x p =>
      (addr (s x).length p + 1, index (s x).length p.2)) hf
        (pair ht (rawIndex hlen (snd.comp snd))))

private theorem rawReduction : PolyRaw reduction := by
  have he : PolyRaw fun i : MaxCutInstance => i.2.1 := snd.comp fst
  have hl := he.comp rawEnds
  have hm := hl.comp PolyRaw.length
  have hn := natAdd (natAdd hm hm) (const 1)
  have hr : PolyRaw fun i : MaxCutInstance =>
      List.range ((ends i.2.1).length + (ends i.2.1).length + 1) :=
    ((PolyRaw.cons (const 0) (PolyRaw.append hl hl)).comp PolyRaw.rangeLength).congr fun i =>
      by simp
  have hc := rawCompress hl he
  have hs := rawSources hr hc
  have hd := hs.comp PolyRaw.length
  have hsize := natAdd hd (natMul hn (natAdd (natAdd hd hd) (const 1)))
  have hp := natAdd (natAdd (natMul (natMul (const 2) hm) hm) (natMul (const 4) hm)) (const 1)
  have hb := natAdd (natMul (natAdd hn (const 1)) (natSub
    (natMul (natAdd (hc.comp PolyRaw.length) (const 1)) hp) (snd.comp snd))) hn
  exact pair hsize (pair (rawArcs hr hs) hb)

end Encoding

/-- **SAT reduces to REGISTER SUFFICIENCY (out-degree at most 2).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [PO1]; Sethi (1975). -/
public theorem satDec_polyManyOneRed_registerSufficiencyOutDegreeTwo :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec registerSufficiencyOutDegreeTwoDec := by
  have h : PolyRaw convertInput := PolyRaw.ite rawValid rawReduction (PolyRaw.const reject)
  refine Cslib.Complexity.PolyManyOneRed.trans
    SimpleMaxCutDegreeThree.satDec_polyManyOneRed_simpleMaxCutDegreeThree
    ⟨fun x => bitEncode ((bitDecode (α := MaxCutInstance) x).elim reject convertInput),
      (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
        (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
        polyCanonical_nat)) (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
          (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list
            (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
            FrameLoop.polyDecodable_nat)) h reject).comp
              MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := MaxCutInstance) x with
  | none =>
    simp [SimpleMaxCutDegreeThree.simpleMaxCutDegreeThreeDec, registerSufficiencyOutDegreeTwoDec,
      hx, bitDecode_bitEncode, WellFormed, RegisterSufficiency.WellFormed, reject]
  | some i =>
    simp only [SimpleMaxCutDegreeThree.simpleMaxCutDegreeThreeDec,
      registerSufficiencyOutDegreeTwoDec, hx, Option.elim_some, bitDecode_bitEncode]
    exact decide_eq_decide.mpr (correct i)

end MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwo
