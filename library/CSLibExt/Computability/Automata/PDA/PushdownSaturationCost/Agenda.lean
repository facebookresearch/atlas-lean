/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.PDA.PushdownSaturation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod

/-!
# An agenda for pushdown predecessor saturation

A ticket records a rule number, a position in its push word and an endpoint. A nonterminal
position probes the allowed destinations and registers for future insertions. Only a new edge
visits the corresponding bucket. A terminal position proposes one edge, including at position
zero for a pop. The queue contains each discovered but unprocessed ticket once.

This is a table machine, not a time bound for Lean's implementation of `Finset`. A finite set
models an indexed table with a count and a linked enumeration. `toList` fixes an arbitrary
enumeration order. Only new records are enumerated when updating a table. The input edges are
already indexed; a union with them denotes a shared view. Rule and symbol subscripts read the
packed array of rule headers and symbol cells with end markers. The reverse index is a sparse
map with empty default. Set images and differences on offers denote streaming inserts: visit
each probe or waiter, test the seen mark, and link only fresh records into the queue. No
prefix, history of tables or product of states is stored.
-/

noncomputable section

namespace Cslib.Automata.PushdownSaturation.Cost

variable {P Q Γ : Type} {rs : List (Rule P Γ)}

/-- Number of symbol cells across all push words, counting occurrences. -/
@[expose] public def letters (rs : List (Rule P Γ)) : ℕ := (rs.map (·.push.length)).sum

/-- The sparse edge overlay, number of removals plus probes and waiter visits, and maximum
number of allocated ticket and overlay records during the run. -/
public structure Ledger (P Q Γ : Type) where
  /-- New edges, excluding input edges. -/
  added : Finset (Edge P Q Γ)
  /-- One unit per removal, destination probe or waiter visit. -/
  events : ℕ
  /-- High-water mark for ticket and added-edge records. -/
  high : ℕ

private structure Ticket (rs : List (Rule P Γ)) (Q : Type) where
  i : Fin rs.length
  j : ℕ
  dst : P ⊕ Q

private instance instDecidableEqTicket [DecidableEq P] [DecidableEq Q] :
    DecidableEq (Ticket rs Q) :=
  fun ⟨i, j, u⟩ ⟨i', j', u'⟩ ↦ decidable_of_iff (i = i' ∧ j = j' ∧ u = u') (by simp)

-- Construct one indexed header table with one array per push. An out-of-bounds read
-- returns `none`, so the end marker needs only the stored size of each array.
private abbrev Code (rs : List (Rule P Γ)) := Fin rs.length → Rule P Γ × Array Γ

private def pack (rs : List (Rule P Γ)) : Code rs :=
  let rows := (rs.map fun r ↦ (r, r.push.toArray)).toArray
  fun i ↦ rows[i.val]'(by simp [rows])

private def seed (rs : List (Rule P Γ)) (i : Fin rs.length) : Ticket rs Q :=
  ⟨i, 0, .inl (rs.get i).target⟩

private def Ticket.sym (t : Ticket rs Q) : Option Γ := (rs.get t.i).push[t.j]?

private def Ticket.advance (t : Ticket rs Q) (v : P ⊕ Q) : Ticket rs Q := ⟨t.i, t.j + 1, v⟩

private def Ticket.edge (t : Ticket rs Q) : Edge P Q Γ :=
  (.inl (rs.get t.i).source, (rs.get t.i).pop, t.dst)

private abbrev Index (rs : List (Rule P Γ)) (Q : Type) := P ⊕ Q → Γ → Finset (Ticket rs Q)

private structure Machine (rs : List (Rule P Γ)) (Q : Type) where
  seen : Finset (Ticket rs Q)
  todo : List (Ticket rs Q)
  wait : Index rs Q
  log : Ledger P Q Γ

variable [DecidableEq P] [DecidableEq Q] [DecidableEq Γ]

private def seeds (rs : List (Rule P Γ)) (Q : Type) [DecidableEq Q] : Finset (Ticket rs Q) :=
  Finset.univ.image (seed rs)

private def start (rs : List (Rule P Γ)) (Q : Type) [DecidableEq Q] (code : Code rs) :
    Machine rs Q :=
  let b : Finset (Ticket rs Q) := Finset.univ.image fun i ↦ ⟨i, 0, .inl (code i).1.target⟩
  ⟨b, b.toList, fun _ _ ↦ ∅, ⟨∅, 0, b.card⟩⟩

private def issue (s : Machine rs Q) (tail : List (Ticket rs Q)) (w : Index rs Q)
    (e : Finset (Edge P Q Γ)) (b : Finset (Ticket rs Q)) (visits : ℕ) : Machine rs Q :=
  let seen := b ∪ s.seen
  ⟨seen, (b \ s.seen).toList ++ tail, w,
    ⟨e, s.log.events + 1 + visits, max s.log.high (seen.card + e.card)⟩⟩

private def register (w : Index rs Q) (t : Ticket rs Q) (a : Γ) : Index rs Q :=
  fun u b ↦ if u = t.dst ∧ b = a then insert t (w u b) else w u b

private def step (A : StackAutomaton P Q Γ) (U : Finset (P ⊕ Q)) (code : Code rs)
    (s : Machine rs Q) (t : Ticket rs Q) (tail : List (Ticket rs Q)) : Machine rs Q :=
  let row := code t.i
  match row.2[t.j]? with
  | some a =>
    let hits := U.filter fun v ↦ (t.dst, a, v) ∈ A.edges ∨ (t.dst, a, v) ∈ s.log.added
    issue s tail (register s.wait t a) s.log.added (hits.image t.advance) U.card
  | none =>
    let edge : Edge P Q Γ := (.inl row.1.source, row.1.pop, t.dst)
    if edge ∈ A.edges ∨ edge ∈ s.log.added then
      issue s tail s.wait s.log.added ∅ 0
    else
      let bucket := s.wait edge.1 edge.2.1
      issue s tail s.wait (insert edge s.log.added)
        (bucket.image fun x ↦ x.advance t.dst) bucket.card

private def drain (A : StackAutomaton P Q Γ) (U : Finset (P ⊕ Q)) (code : Code rs) :
    ℕ → Machine rs Q → Machine rs Q
  | 0, s => s
  | k + 1, s => match s.todo with
    | [] => s
    | t :: tail => drain A U code k (step A U code s t tail)

/-- Process the prefix agenda with destinations `U`. The fuel allows one seed per rule and
one ticket per symbol cell and destination. The result records only the added table and costs. -/
public def execute (rs : List (Rule P Γ)) (A : StackAutomaton P Q Γ) (U : Finset (P ⊕ Q)) :
    Ledger P Q Γ :=
  let code := pack rs
  (drain A U code (rs.length + letters rs * U.card) (start rs Q code)).log

private def Sound (B : StackAutomaton P Q Γ) (t : Ticket rs Q) : Prop :=
  t.j ≤ (rs.get t.i).push.length ∧
    t.dst ∈ (asNFA B.edges B.final).evalFrom {.inl (rs.get t.i).target}
      ((rs.get t.i).push.take t.j)

private def Indexed (D : Finset (Ticket rs Q)) (w : Index rs Q) : Prop :=
  ∀ u a x, x ∈ w u a ↔ x ∈ D ∧ x.dst = u ∧ x.sym = some a

private def Covered (A : StackAutomaton P Q Γ) (E : Finset (Edge P Q Γ))
    (S : Finset (Ticket rs Q)) (t : Ticket rs Q) : Prop :=
  (t.sym = none → t.edge ∈ A.edges ∪ E) ∧
  ∀ a, t.sym = some a → ∀ v, (t.dst, a, v) ∈ A.edges ∪ E → t.advance v ∈ S

-- A ghost table: the processed ticket/destination pairs already matched by new edges.
private def paid (U : Finset (P ⊕ Q)) (D : Finset (Ticket rs Q)) (E : Finset (Edge P Q Γ)) :
    Finset (Ticket rs Q × (P ⊕ Q)) :=
  (D ×ˢ U).filter fun p ↦ (p.1.sym.map fun a ↦ (p.1.dst, a, p.2)) ∈ E.image some

private structure Valid (A B : StackAutomaton P Q Γ) (U : Finset (P ⊕ Q))
    (s : Machine rs Q) (D : Finset (Ticket rs Q)) : Prop where
  unique : s.todo.Nodup
  apart : ∀ x ∈ s.todo, x ∉ D
  partition : ∀ x, x ∈ s.seen ↔ x ∈ D ∨ x ∈ s.todo
  initial : seeds rs Q ⊆ s.seen
  sound : ∀ x ∈ s.seen, Sound B x
  subset : s.log.added ⊆ B.edges
  index : Indexed D s.wait
  covered : ∀ x ∈ D, Covered A s.log.added s.seen x
  size : s.log.added.card ≤ D.card
  events : s.log.events ≤ D.card * (1 + U.card) + (paid U D s.log.added).card
  high : s.log.high ≤ 2 * (rs.length + letters rs * U.card)

variable {A B : StackAutomaton P Q Γ} {U : Finset (P ⊕ Q)} {s : Machine rs Q}
  {D : Finset (Ticket rs Q)} {t : Ticket rs Q} {tail : List (Ticket rs Q)}

private def Targets (B : StackAutomaton P Q Γ) (U : Finset (P ⊕ Q)) : Prop :=
  ∀ ⦃u a v⦄, (u, a, v) ∈ B.edges → v ∈ U

private lemma paid_wake (hw : Indexed D s.wait) (hv : t.dst ∈ U)
    (he : t.edge ∉ s.log.added) :
    (paid U D s.log.added).card + (s.wait t.edge.1 t.edge.2.1).card ≤
      (paid U (insert t D) (insert t.edge s.log.added)).card := by
  let bucket := s.wait t.edge.1 t.edge.2.1
  let batch := bucket ×ˢ ({t.dst} : Finset (P ⊕ Q))
  have hbatch : batch.card = bucket.card := by simp [batch]
  have matchEdge (x : Ticket rs Q) (hx : x ∈ bucket) :
      (x.sym.map fun a ↦ (x.dst, a, t.dst)) = some t.edge := by
    obtain ⟨_, hu, ha⟩ := (hw _ _ x).mp hx
    rw [ha, Option.map_some, hu]
    rfl
  have hd : Disjoint (paid U D s.log.added) batch := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x, v⟩ hx hb
    obtain ⟨hxw, rfl⟩ : x ∈ bucket ∧ v = t.dst := by
      simpa only [batch, Finset.mem_product, Finset.mem_singleton] using hb
    have hm := (Finset.mem_filter.mp hx).2
    change (x.sym.map fun a ↦ (x.dst, a, t.dst)) ∈ s.log.added.image some at hm
    rw [matchEdge x hxw] at hm
    exact he (by simpa using hm)
  change (paid U D s.log.added).card + bucket.card ≤ _
  rw [← hbatch, ← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  apply Finset.union_subset
  · intro p hp
    obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.product_subset_product (Finset.subset_insert _ _)
      (Finset.Subset.refl U) hp, Finset.image_mono some (Finset.subset_insert _ _) hm⟩
  · rintro ⟨x, v⟩ hb
    obtain ⟨hx, rfl⟩ : x ∈ bucket ∧ v = t.dst := by
      simpa only [batch, Finset.mem_product, Finset.mem_singleton] using hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_insert_of_mem ((hw _ _ x).mp hx).1, hv⟩, ?_⟩
    change (x.sym.map fun a ↦ (x.dst, a, t.dst)) ∈ (insert t.edge s.log.added).image some
    rw [matchEdge x hx]
    exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)

private lemma paid_mono (U : Finset (P ⊕ Q)) (D : Finset (Ticket rs Q))
    (E : Finset (Edge P Q Γ)) (t : Ticket rs Q) :
    (paid U D E).card ≤ (paid U (insert t D) E).card := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.product_subset_product (Finset.subset_insert _ _)
    (Finset.Subset.refl U) hp, hm⟩

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ] in
/-- `NFA.evalFrom_append` with a single final letter, using `NFA.mem_stepSet`. -/
private lemma snoc (B : StackAutomaton P Q Γ) (u v : P ⊕ Q) (w : List Γ) (a : Γ) :
    v ∈ (asNFA B.edges B.final).evalFrom {u} (w ++ [a]) ↔
      ∃ x ∈ (asNFA B.edges B.final).evalFrom {u} w, (x, a, v) ∈ B.edges := by
  rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
  simp only [mem_asNFA_step]

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ] in
private lemma Sound.advance {a : Γ} {v : P ⊕ Q} (h : Sound B t) (ha : t.sym = some a)
    (he : (t.dst, a, v) ∈ B.edges) : Sound B (t.advance v) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  refine ⟨hj, ?_⟩
  simp only [Ticket.advance, List.take_succ_eq_append_getElem hj, snoc]
  exact ⟨_, h.2, he⟩

omit [DecidableEq Q] in
private lemma Sound.terminal (h : Sound B t) (hn : t.sym = none)
    (hc : B.SaturationClosed rs.toFinset) : t.edge ∈ B.edges := by
  apply hc (rs.get t.i) (List.mem_toFinset.mpr (rs.get_mem _)) t.dst
  simpa only [List.take_of_length_le (List.getElem?_eq_none_iff.mp hn)] using h.2

omit [DecidableEq P] [DecidableEq Q] [DecidableEq Γ] in
private lemma capacity (hr : rs.Nodup) (hu : Targets B U) {S : Finset (Ticket rs Q)}
    (hs : ∀ x ∈ S, Sound B x) : S.card ≤ rs.length + letters rs * U.card := by
  classical
  let block (i : Fin rs.length) : Finset (Ticket rs Q) :=
    ((Finset.range (rs.get i).push.length) ×ˢ U).image fun p ↦ ⟨i, p.1 + 1, p.2⟩
  have sub : S ⊆ seeds rs Q ∪ Finset.univ.biUnion block := by
    rintro ⟨i, j, v⟩ hx
    obtain ⟨hj, hv⟩ := hs _ hx
    change j ≤ (rs.get i).push.length at hj
    change v ∈ (asNFA B.edges B.final).evalFrom _ ((rs.get i).push.take j) at hv
    cases j with
    | zero =>
      simp only [List.take_zero, NFA.evalFrom_nil, Set.mem_singleton_iff] at hv
      subst v
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem (seed rs) (Finset.mem_univ i))
    | succ j =>
      rw [List.take_succ_eq_append_getElem hj, snoc] at hv
      obtain ⟨_, _, he⟩ := hv
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩)
      exact Finset.mem_image.mpr ⟨(j, v), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hj, hu he⟩, rfl⟩
  have count : (∑ i : Fin rs.length, (rs.get i).push.length) = letters rs := by
    unfold letters
    rw [← List.sum_toFinset (fun r ↦ r.push.length) hr]
    apply Finset.sum_bij (fun i _ ↦ rs.get i)
    · exact fun i _ ↦ List.mem_toFinset.mpr (rs.get_mem i)
    · exact fun _ _ _ _ h ↦ List.nodup_iff_injective_get.mp hr h
    · intro r h
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp h)
      exact ⟨i, Finset.mem_univ _, hi⟩
    · exact fun _ _ ↦ rfl
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ?_ (Finset.card_biUnion_le.trans ?_)))
  · exact Finset.card_image_le.trans (by simp)
  · rw [← count, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range])

private lemma start_valid (hr : rs.Nodup) (A B : StackAutomaton P Q Γ) (hu : Targets B U) :
    Valid A B U (start rs Q (pack rs)) ∅ := by
  have eq : (fun i ↦ (⟨i, 0, .inl (pack rs i).1.target⟩ : Ticket rs Q)) = seed rs := by
    funext i
    simp [pack, seed]
  simp only [start, eq]
  have hs : ∀ x ∈ seeds rs Q, Sound B x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    simp [Sound, seed]
  refine ⟨Finset.nodup_toList _, by simp, ?_, Finset.Subset.refl _, hs,
    Finset.empty_subset _, ?_, by simp, le_rfl, Nat.zero_le _, ?_⟩
  · simp
  · simp [Indexed]
  · exact (capacity hr hu hs).trans (by omega)

private lemma Valid.issue (h : Valid A B U s D) (hr : rs.Nodup) (hu : Targets B U)
    (hp : s.todo = t :: tail) {w : Index rs Q} {E : Finset (Edge P Q Γ)}
    {b : Finset (Ticket rs Q)} {visits : ℕ} (hw : Indexed (insert t D) w)
    (he : E ⊆ B.edges) (hc : E.card ≤ s.log.added.card + 1)
    (hb : ∀ x ∈ b, Sound B x) (hf : ∀ x ∈ insert t D, Covered A E (b ∪ s.seen) x)
    (hv : (paid U D s.log.added).card + visits ≤ (paid U (insert t D) E).card + U.card) :
    Valid A B U (issue s tail w E b visits) (insert t D) := by
  have ht : t ∈ s.todo := hp.symm ▸ List.mem_cons_self ..
  have notDone := h.apart t ht
  have card := Finset.card_insert_of_notMem notDone
  have done : insert t D ⊆ s.seen := by
    apply Finset.insert_subset ((h.partition _).mpr (.inr ht))
    exact fun x hx ↦ (h.partition x).mpr (.inl hx)
  have fromTail (x) (hx : x ∈ tail) : x ∈ s.todo := by
    rw [hp]
    exact List.mem_cons_of_mem _ hx
  obtain ⟨notTail, nodup⟩ := List.nodup_cons.mp (hp ▸ h.unique : (t :: tail).Nodup)
  have sound : ∀ x ∈ b ∪ s.seen, Sound B x := by
    intro x hx
    exact (Finset.mem_union.mp hx).elim (hb x) (h.sound x)
  have size : E.card ≤ (insert t D).card := by rw [card]; exact hc.trans (Nat.succ_le_succ h.size)
  refine ⟨?_, ?_, ?_, fun _ hx ↦ Finset.mem_union_right _ (h.initial hx), sound, he,
    hw, hf, size, ?_, max_le h.high ?_⟩
  · refine List.nodup_append.mpr ⟨Finset.nodup_toList _, nodup, ?_⟩
    rintro x hx y hy rfl
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2
      ((h.partition x).mpr (.inr (fromTail x hy)))
  · intro x hx hd
    rcases List.mem_append.mp hx with hx | hx
    · exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2 (done hd)
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact notTail hx
      · exact h.apart x (fromTail x hx) hd
  · intro x
    simp only [Cost.issue, Finset.mem_union, Finset.mem_insert, List.mem_append,
      Finset.mem_toList, Finset.mem_sdiff, h.partition, hp, List.mem_cons]
    tauto
  · change s.log.events + 1 + visits ≤ (insert t D).card * (1 + U.card) +
      (paid U (insert t D) E).card
    rw [card, Nat.add_mul, Nat.one_mul]
    have := h.events
    omega
  · have bound := capacity hr hu sound
    have sub : insert t D ⊆ b ∪ s.seen := fun _ hx ↦ Finset.mem_union_right _ (done hx)
    have ec := size.trans (Finset.card_le_card sub)
    omega

private lemma Valid.step (h : Valid A B U s D) (hr : rs.Nodup) (hu : Targets B U)
    (ha : A.edges ⊆ B.edges) (hc : B.SaturationClosed rs.toFinset) (hp : s.todo = t :: tail) :
    Valid A B U (step A U (pack rs) s t tail) (insert t D) := by
  have row : pack rs t.i = (rs.get t.i, (rs.get t.i).push.toArray) := by simp [pack]
  have ht : Sound B t := h.sound t ((h.partition t).mpr (.inr (by simp [hp])))
  have live : A.edges ∪ s.log.added ⊆ B.edges := Finset.union_subset ha h.subset
  have paid' := paid_mono U D s.log.added t
  cases hn : t.sym with
  | some a =>
    simp only [Cost.step, row, List.getElem?_toArray, ← Ticket.sym.eq_def, hn]
    refine h.issue hr hu hp ?_ h.subset (Nat.le_succ _) ?_ ?_ (Nat.add_le_add_right paid' _)
    · intro u b x
      unfold register
      split
      · rw [Finset.mem_insert, h.index, Finset.mem_insert]
        grind
      · rw [h.index, Finset.mem_insert]
        grind
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact ht.advance hn (live (Finset.mem_union.mpr (Finset.mem_filter.mp hv).2))
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hd
      · refine ⟨by simp [hn], ?_⟩
        intro b hb v he
        have eq := Option.some.inj (hn.symm.trans hb)
        subst b
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨hu (live he), Finset.mem_union.mp he⟩))
      · obtain ⟨endEdge, next⟩ := h.covered _ hd
        exact ⟨endEdge, fun b hb v he ↦ Finset.mem_union_right _ (next b hb v he)⟩
  | none =>
    have index : Indexed (insert t D) s.wait := by
      intro u a x
      rw [h.index, Finset.mem_insert]
      grind
    simp only [Cost.step, row, List.getElem?_toArray, ← Ticket.sym.eq_def, hn]
    split
    · rename_i he
      refine h.issue hr hu hp index h.subset (Nat.le_succ _) (by simp) ?_
        (paid'.trans (Nat.le_add_right _ _))
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hd
      · exact ⟨fun _ ↦ Finset.mem_union.mpr he, by simp [hn]⟩
      · simpa only [Finset.empty_union] using h.covered x hd
    · rename_i he
      have et := ht.terminal hn hc
      have wake := paid_wake h.index (hu et) (fun hm ↦ he (.inr hm))
      refine h.issue hr hu hp index (Finset.insert_subset et h.subset) (Finset.card_insert_le _ _)
        ?_ ?_ (wake.trans (Nat.le_add_right _ _))
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hd, hu', hb⟩ := (h.index _ _ x).mp hx
        have sound := h.sound x ((h.partition x).mpr (.inl hd))
        exact sound.advance hb (by rw [hu']; exact et)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hd
        · exact ⟨fun _ ↦ Finset.mem_union_right _ (Finset.mem_insert_self _ _), by simp [hn]⟩
        obtain ⟨endEdge, next⟩ := h.covered x hd
        constructor
        · intro hn'
          exact Finset.union_subset_union (Finset.Subset.refl _) (Finset.subset_insert _ _)
            (endEdge hn')
        · intro b hb v hv
          rcases Finset.mem_union.mp hv with base | extra
          · exact Finset.mem_union_right _ (next b hb v (Finset.mem_union_left _ base))
          rcases Finset.mem_insert.mp extra with new | old
          · have key := congrArg Prod.fst new
            have label := congrArg (fun e : Edge P Q Γ ↦ e.2.1) new
            have dst : v = t.dst := congrArg (fun e : Edge P Q Γ ↦ e.2.2) new
            subst v
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
              ((h.index _ _ x).mpr ⟨hd, key, hb.trans (congrArg some label)⟩))
          · exact Finset.mem_union_right _ (next b hb v (Finset.mem_union_right _ old))

private lemma Valid.drain (h : Valid A B U s D) (hr : rs.Nodup) (hu : Targets B U)
    (ha : A.edges ⊆ B.edges) (hc : B.SaturationClosed rs.toFinset) {k : ℕ}
    (hk : rs.length + letters rs * U.card ≤ D.card + k) :
    ∃ D', Valid A B U (drain A U (pack rs) k s) D' ∧ (drain A U (pack rs) k s).todo = [] := by
  induction k generalizing s D with
  | zero =>
    refine ⟨D, h, ?_⟩
    change s.todo = []
    cases hp : s.todo with
    | nil => rfl
    | cons t tail =>
      have ht : t ∈ s.todo := by simp [hp]
      have sub : D ⊆ s.seen := fun x hx ↦ (h.partition x).mpr (.inl hx)
      have lt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr
        ⟨t, (h.partition t).mpr (.inr ht), h.apart t ht⟩)
      have := capacity hr hu h.sound
      omega
  | succ k ih =>
    rw [Cost.drain]
    cases hp : s.todo with
    | nil => exact ⟨D, h, hp⟩
    | cons t tail =>
      apply ih (h.step hr hu ha hc hp)
      rw [Finset.card_insert_of_notMem (h.apart t (by simp [hp]))]
      omega

private lemma Valid.closed (h : Valid A B U s D) (hempty : s.todo = []) :
    (StackAutomaton.mk (A.edges ∪ s.log.added) A.final).SaturationClosed rs.toFinset := by
  let C := StackAutomaton.mk (A.edges ∪ s.log.added) A.final
  have done (x) (hx : x ∈ s.seen) : x ∈ D := by
    simpa only [hempty, List.not_mem_nil, or_false] using (h.partition x).mp hx
  intro r hr v hv
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hr)
  have reach (j : ℕ) (hj : j ≤ (rs.get i).push.length) (u : P ⊕ Q)
      (hu : u ∈ (asNFA C.edges C.final).evalFrom {.inl (rs.get i).target}
        ((rs.get i).push.take j)) : (⟨i, j, u⟩ : Ticket rs Q) ∈ D := by
    apply done
    induction j generalizing u with
    | zero =>
      simp only [List.take_zero, NFA.evalFrom_nil, Set.mem_singleton_iff] at hu
      subst u
      exact h.initial (Finset.mem_image_of_mem (seed rs) (Finset.mem_univ i))
    | succ j ih =>
      rw [List.take_succ_eq_append_getElem hj, snoc] at hu
      obtain ⟨w, hw, he⟩ := hu
      have hd := done _ (ih (Nat.le_of_succ_le hj) w hw)
      exact (h.covered _ hd).2 _ (List.getElem?_eq_getElem hj) u he
  have hd := reach _ le_rfl v (by rw [List.take_length]; exact hv)
  exact (h.covered _ hd).1 (List.getElem?_eq_none_iff.mpr le_rfl)

/-- For distinct rules, if `U` contains the targets of the least saturation, the agenda
computes that saturation. Its events are bounded by one removal and at most two destination
passes per possible ticket in aggregate. Overlay size and peak records are linear in tickets. -/
public theorem execute_spec [Fintype P] [Fintype Q] [Fintype Γ] (hr : rs.Nodup)
    (A : StackAutomaton P Q Γ) (U : Finset (P ⊕ Q))
    (hu : ∀ ⦃u a v⦄, (u, a, v) ∈ (saturate rs.toFinset A).edges → v ∈ U) :
    let l := execute rs A U
    let k := rs.length + letters rs * U.card
    StackAutomaton.mk (A.edges ∪ l.added) A.final = saturate rs.toFinset A ∧
      l.events ≤ k * (1 + 2 * U.card) ∧ l.added.card ≤ k ∧ l.high ≤ 2 * k := by
  let B := saturate rs.toFinset A
  let k := rs.length + letters rs * U.card
  let s := drain A U (pack rs) k (start rs Q (pack rs))
  obtain ⟨final, ha, hc, least⟩ := saturate_isLeast rs.toFinset A
  obtain ⟨D, h, hempty⟩ : ∃ D, Valid A B U s D ∧ s.todo = [] :=
    (start_valid hr A B hu).drain hr hu ha hc (k := k) (by simp [k])
  have sub : D ⊆ s.seen := fun x hx ↦ (h.partition x).mpr (.inl hx)
  have bound := (Finset.card_le_card sub).trans (capacity hr hu h.sound)
  refine ⟨?_, ?_, h.size.trans bound, h.high⟩
  · have edges := Finset.Subset.antisymm (Finset.union_subset ha h.subset)
      (least _ (fun _ hx ↦ Finset.mem_union_left _ hx) (h.closed hempty))
    exact congrArg₂ StackAutomaton.mk edges final.symm
  · have pc : (paid U D s.log.added).card ≤ D.card * U.card := by
      rw [← Finset.card_product]
      exact Finset.card_filter_le _ _
    refine h.events.trans ((Nat.add_le_add_left pc _).trans ?_)
    rw [← Nat.mul_add, Nat.add_assoc, ← two_mul]
    exact Nat.mul_le_mul_right _ bound

end Cslib.Automata.PushdownSaturation.Cost
