/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DosunFuwariDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

/-!
# DOSUN-FUWARI belongs to NP

A certificate gives the dimensions and a list of cells with two occupancy bits and a rank.
The list covers the rectangle because it contains the origin and is closed under steps down
and right within the board. All comparisons of room labels look into the input itself. From
any non-black cell not containing a balloon one must be able to step to a lower rank in the
same room. Thus every cell of the room reaches its unique balloon. Conversely, distances to
the balloons give ranks bounded by the number of cells.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DosunFuwari

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Cell (i : DosunFuwariInstance) := Fin (rows i) × Fin (cols i)

-- The projections are total: even noncanonical certificates must obey the same local rules.
private def r (e : Bits) := decodeNat (firstFrame e)
private def c (e : Bits) := decodeNat (firstFrame (afterFrame e))
private def rank (e : Bits) := decodeNat (firstFrame (afterFrame (afterFrame e)))
private def flags (e : Bits) := afterFrame (afterFrame (afterFrame e))
private def balloon (e : Bits) := (flags e).headD false
private def iron (e : Bits) := (flags e).tail.headD false
private def room (x e : Bits) :=
  decodeNat (frameAt (firstFrame (afterFrame e)) (frameAt (firstFrame e) x))

private def impB (a b : Bool) : Bool := !a || b

private theorem impB_iff (a b : Bool) : impB a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

private def down (e f : Bits) := decide (r e + 1 = r f) && decide (c e = c f)
private def rightward (e f : Bits) := decide (c e + 1 = c f) && decide (r e = r f)
private def same (e f : Bits) := decide (r e = r f) && decide (c e = c f)

private def parent (x e f : Bits) :=
  decide (room x e = room x f) && decide (rank f < rank e) &&
    (down e f || down f e || rightward e f || rightward f e)

private def compatible (x e f : Bits) :=
  impB (balloon e && iron f) (!same e f) &&
    impB (decide (room x e = room x f) && ((balloon e && balloon f) || (iron e && iron f)))
      (same e f)

-- A second loop carries the input and the first entry as a single context.
private def withEntry (P : Bits → Bits → Bits → Bool) (z f : Bits) :=
  P (firstFrame z) (afterFrame z) f

private def localCheck (x h k es e : Bits) : Bool :=
  let z := delimit x ++ e
  decide (r e < decodeNat h) && decide (c e < decodeNat k) &&
  (decide (r e + 1 = decodeNat h) || anyF down e es) &&
  (decide (c e + 1 = decodeNat k) || anyF rightward e es) &&
  impB (balloon e || iron e) (!(decide (room x e = 0))) &&
  impB (balloon e) (decide (r e = 0) || anyF (withEntry fun y a f =>
    down f a && (decide (room y f = 0) || balloon f)) z es) &&
  impB (iron e) (decide (r e + 1 = decodeNat h) || anyF (withEntry fun y a f =>
    down a f && (decide (room y f = 0) || iron f)) z es) &&
  impB (!(decide (room x e = 0))) (balloon e || anyF (withEntry parent) z es) &&
  impB (!(decide (room x e = 0))) (anyF (withEntry fun y a f =>
    decide (room y a = room y f) && iron f) z es) &&
  allF (withEntry compatible) z es

private def scanCell (z e : Bits) : Bool :=
  let w := afterFrame z
  localCheck (firstFrame z) (firstFrame w) (firstFrame (afterFrame w))
    (afterFrame (afterFrame w)) e

private def check (x w : Bits) : Bool :=
  let es := afterFrame (afterFrame w)
  frameCountEq (firstFrame w) x && allF frameCountEq (firstFrame (afterFrame w)) x &&
    anyF (fun _ e => decide (r e = 0) && decide (c e = 0)) [] es &&
    allF scanCell (delimit x ++ w) es

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := DosunFuwariInstance) q.1).isSome && check q.1 q.2

/-! ### Reading the local rules -/

private structure Rules (x : Bits) (h k : ℕ) (E : List Bits) (e : Bits) : Prop where
  row : r e < h
  col : c e < k
  south : r e + 1 = h ∨ ∃ f ∈ E, down e f = true
  east : c e + 1 = k ∨ ∃ f ∈ E, rightward e f = true
  white : balloon e = true ∨ iron e = true → room x e ≠ 0
  up : balloon e = true → r e = 0 ∨
    ∃ f ∈ E, down f e = true ∧ (room x f = 0 ∨ balloon f = true)
  low : iron e = true → r e + 1 = h ∨
    ∃ f ∈ E, down e f = true ∧ (room x f = 0 ∨ iron f = true)
  step : room x e ≠ 0 → balloon e = true ∨ ∃ f ∈ E, parent x e f = true
  heavy : room x e ≠ 0 → ∃ f ∈ E, room x e = room x f ∧ iron f = true
  pair : ∀ f ∈ E, compatible x e f = true

private theorem local_iff {es : Bits} {E : List Bits} (he : undelimitBlocks es = some E)
    (x h k e : Bits) : localCheck x h k es e = true ↔ Rules x (decodeNat h) (decodeNat k) E e := by
  simp only [localCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, impB_iff,
    Bool.not_eq_true', decide_eq_false_iff_not, anyF, allF, he, List.any_eq_true, List.all_eq_true,
    withEntry, firstFrame_delimit, afterFrame_delimit]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, d⟩, g⟩, j⟩, l⟩, m⟩, n⟩, o⟩, p⟩
    exact ⟨a, b, d, g, j, l, m, n, o, p⟩
  · rintro ⟨a, b, d, g, j, l, m, n, o, p⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, d⟩, g⟩, j⟩, l⟩, m⟩, n⟩, o⟩, p⟩

private theorem check_iff {x w : Bits} {i : DosunFuwariInstance} {E : List Bits}
    (hx : bitDecode x = some i) (he : undelimitBlocks (afterFrame (afterFrame w)) = some E) :
    check x w = true ↔ i.length = decodeNat (firstFrame w) ∧
      (∀ a ∈ i, a.length = decodeNat (firstFrame (afterFrame w))) ∧
      (∃ e ∈ E, r e = 0 ∧ c e = 0) ∧
      ∀ e ∈ E, Rules x (decodeNat (firstFrame w)) (decodeNat (firstFrame (afterFrame w))) E e := by
  rw [check, frameCountEq_decode hx, allF_decode hx (Q := fun a =>
    decide (a.length = decodeNat (firstFrame (afterFrame w))))
    (fun _ _ ha => frameCountEq_decode ha _)]
  simp only [anyF, allF, he, List.any_eq_true, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, scanCell, firstFrame_delimit, afterFrame_delimit, local_iff he, and_assoc]

private def At {i : DosunFuwariInstance} (e : Bits) (p : Cell i) : Prop :=
  r e = p.1.val ∧ c e = p.2.val

private theorem room_eq {x e : Bits} {i : DosunFuwariInstance} {p : Cell i}
    (hx : bitDecode x = some i) (hw : ∀ a ∈ i, a.length = cols i) (hp : At e p) :
    room x e = label i p := by
  have hr : r e < i.length := hp.1.symm ▸ p.1.isLt
  have hc : c e < i[r e].length := by rw [hw _ (List.getElem_mem _), hp.2]; exact p.2.isLt
  have h := frameAt_decode (frameAt_decode hx hr) hc
  have he : room x e = i[r e][c e] := Option.some.inj h
  rw [he, label, ← hp.1, ← hp.2, List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hc]

private theorem down_iff {e f : Bits} : down e f = true ↔ r e + 1 = r f ∧ c e = c f := by
  simp [down]

private theorem right_iff {e f : Bits} : rightward e f = true ↔ c e + 1 = c f ∧ r e = r f := by
  simp [rightward]

private theorem same_iff {i : DosunFuwariInstance} {e f : Bits} {p q : Cell i}
    (hp : At e p) (hq : At f q) : same e f = true ↔ p = q := by
  simp [same, hp.1, hp.2, hq.1, hq.2, Prod.ext_iff, Fin.ext_iff]

private theorem parent_iff {x e f : Bits} {i : DosunFuwariInstance} {p q : Cell i}
    (hp : At e p) (hq : At f q) (he : room x e = label i p) (hf : room x f = label i q) :
    parent x e f = true ↔ (roomGraph i).Adj p q ∧ rank f < rank e := by
  have hg : (roomGraph i).Adj p q ↔ label i p = label i q ∧ (grid (rows i) (cols i)).Adj p q := by
    change _ ∧ (SimpleGraph.fromRel _).Adj p q ↔ _
    rw [SimpleGraph.fromRel_adj]
    exact ⟨fun ⟨a, _, b⟩ => ⟨b.elim id Eq.symm, a⟩, fun ⟨b, a⟩ => ⟨a, a.ne, .inl b⟩⟩
  simp only [parent, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, down_iff, right_iff,
    he, hf, hp.1, hp.2, hq.1, hq.2, hg, grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj,
    Fin.ext_iff]
  grind

private theorem compatible_iff {x e f : Bits} {i : DosunFuwariInstance} {p q : Cell i}
    (hp : At e p) (hq : At f q) (he : room x e = label i p) (hf : room x f = label i q) :
    compatible x e f = true ↔ (balloon e = true ∧ iron f = true → p ≠ q) ∧
      (label i p = label i q ∧ ((balloon e = true ∧ balloon f = true) ∨
        (iron e = true ∧ iron f = true)) → p = q) := by
  simp only [compatible, Bool.and_eq_true, impB_iff, Bool.or_eq_true, decide_eq_true_eq,
    he, hf, Bool.not_eq_true', ← Bool.not_eq_true, same_iff hp hq]

private structure Board (x : Bits) (i : DosunFuwariInstance) (E : List Bits) : Prop where
  input : bitDecode x = some i
  height : 0 < rows i
  width : 0 < cols i
  rect : ∀ a ∈ i, a.length = cols i
  origin : ∃ e ∈ E, r e = 0 ∧ c e = 0
  rules : ∀ e ∈ E, Rules x (rows i) (cols i) E e

private theorem board_of_check {x w : Bits} {i : DosunFuwariInstance}
    (hx : bitDecode x = some i) (hc : check x w = true) : ∃ E, Board x i E := by
  cases he : undelimitBlocks (afterFrame (afterFrame w)) with
  | none => simp [check, anyF, he] at hc
  | some E =>
    obtain ⟨hh, hk, ho, hr⟩ := (check_iff hx he).mp hc
    obtain ⟨e, he', he₁, he₂⟩ := ho
    have ht : 0 < i.length := hh.symm ▸ Nat.zero_lt_of_lt (hr e he').row
    have hw : cols i = decodeNat (firstFrame (afterFrame w)) := by
      apply hk
      cases i with
      | nil => simp at ht
      | cons a l => simp
    refine ⟨E, hx, ht, hw.symm ▸ Nat.zero_lt_of_lt (hr e he').col,
      fun a ha => (hk a ha).trans hw.symm, ⟨e, he', he₁, he₂⟩, ?_⟩
    rw [hw, rows, hh]
    exact hr

section Soundness

variable {x : Bits} {i : DosunFuwariInstance} {E : List Bits} (b : Board x i E)

include b

private theorem locate {e : Bits} (he : e ∈ E) : ∃ p : Cell i, At e p :=
  ⟨(⟨r e, (b.rules e he).row⟩, ⟨c e, (b.rules e he).col⟩), rfl, rfl⟩

private theorem cover (p : Cell i) : ∃ e ∈ E, At e p := by
  have first : ∀ a < rows i, ∃ e ∈ E, r e = a ∧ c e = 0 := by
    intro a
    induction a with
    | zero => exact fun _ => b.origin
    | succ a ih =>
      intro ha
      obtain ⟨e, he, h₁, h₂⟩ := ih (by omega)
      rcases (b.rules e he).south with h | ⟨f, hf, h⟩
      · omega
      obtain ⟨h₃, h₄⟩ := down_iff.mp h
      exact ⟨f, hf, by omega, by omega⟩
  have line : ∀ a < cols i, ∃ e ∈ E, r e = p.1.val ∧ c e = a := by
    intro a
    induction a with
    | zero => exact fun _ => first _ p.1.isLt
    | succ a ih =>
      intro ha
      obtain ⟨e, he, h₁, h₂⟩ := ih (by omega)
      rcases (b.rules e he).east with h | ⟨f, hf, h⟩
      · omega
      obtain ⟨h₃, h₄⟩ := right_iff.mp h
      exact ⟨f, hf, by omega, by omega⟩
  exact line _ p.2.isLt

private theorem descend (p : Cell i) (hp : label i p ≠ 0) :
    ∃ q : Cell i, (∃ f ∈ E, At f q ∧ balloon f = true) ∧ label i q = label i p ∧
      (roomGraph i).Reachable p q := by
  obtain ⟨e, he, hpe⟩ := cover b p
  induction n : rank e using Nat.strong_induction_on generalizing e p with
  | ind n ih =>
    have hl := room_eq b.input b.rect hpe
    rcases (b.rules e he).step (hl.symm ▸ hp) with h | ⟨f, hf, h⟩
    · exact ⟨p, ⟨e, he, hpe, h⟩, rfl, .refl _⟩
    obtain ⟨q, hq⟩ := locate b hf
    obtain ⟨ha, hd⟩ := (parent_iff hpe hq hl (room_eq b.input b.rect hq)).mp h
    have hlq : label i q = label i p := by
      have heq := ha.2
      rw [SimpleGraph.fromRel_adj] at heq
      exact heq.2.elim Eq.symm id
    obtain ⟨s, hs, hsl, hqs⟩ := ih (rank f) (by omega) q (hlq ▸ hp) f hf hq rfl
    exact ⟨s, hs, hsl.trans hlq, ha.reachable.trans hqs⟩

omit b in
private noncomputable def occupied (i : DosunFuwariInstance) (E : List Bits) (flag : Bits → Bool) :
    Finset (Cell i) := by
  classical
  exact Finset.univ.filter fun p => ∃ e ∈ E, At e p ∧ flag e = true

omit b in
private theorem mem_occupied {p : Cell i} {flag : Bits → Bool} :
    p ∈ occupied i E flag ↔ ∃ e ∈ E, At e p ∧ flag e = true := by
  classical
  simp [occupied]

private theorem unique_mark {p q : Cell i} {flag : Bits → Bool}
    (ht : flag = balloon ∨ flag = iron) (hp : p ∈ occupied i E flag) (hq : q ∈ occupied i E flag)
    (hl : label i p = label i q) : p = q := by
  obtain ⟨e, he, hpe, hbe⟩ := mem_occupied.mp hp
  obtain ⟨f, hf, hqf, hbf⟩ := mem_occupied.mp hq
  have h := (compatible_iff hpe hqf (room_eq b.input b.rect hpe)
    (room_eq b.input b.rect hqf)).mp ((b.rules e he).pair f hf)
  apply h.2
  rcases ht with rfl | rfl
  · exact ⟨hl, .inl ⟨hbe, hbf⟩⟩
  · exact ⟨hl, .inr ⟨hbe, hbf⟩⟩

private theorem sound : WellFormed i ∧ DosunFuwariFeasible i := by
  refine ⟨⟨b.height, b.width, b.rect, ?_⟩, occupied i E balloon, occupied i E iron,
    Finset.disjoint_left.mpr ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hp hl
    obtain ⟨a, ha, hal, hpa⟩ := descend b p hp
    obtain ⟨s, hs, hsl, hqs⟩ := descend b q (hl ▸ hp)
    have he := unique_mark b (.inl rfl) (mem_occupied.mpr ha) (mem_occupied.mpr hs)
      (hal.trans (hl.trans hsl.symm))
    subst s
    exact hpa.trans hqs.symm
  · intro p hp hq
    obtain ⟨e, he, hpe, hbe⟩ := mem_occupied.mp hp
    obtain ⟨f, hf, hpf, hif⟩ := mem_occupied.mp hq
    have h := (compatible_iff hpe hpf (room_eq b.input b.rect hpe)
      (room_eq b.input b.rect hpf)).mp ((b.rules e he).pair f hf)
    exact h.1 ⟨hbe, hif⟩ rfl
  · intro p hp
    obtain ⟨e, he, hpe, hb⟩ := mem_occupied.mp hp
    rw [← room_eq b.input b.rect hpe]
    exact (b.rules e he).white (.inl hb)
  · intro p hp
    obtain ⟨e, he, hpe, hi⟩ := mem_occupied.mp hp
    rw [← room_eq b.input b.rect hpe]
    exact (b.rules e he).white (.inr hi)
  · intro p hp
    obtain ⟨a, ha, hal, -⟩ := descend b p hp
    obtain ⟨e, he, hpe⟩ := cover b p
    have hl := room_eq b.input b.rect hpe
    obtain ⟨f, hf, hef, hi⟩ := (b.rules e he).heavy (hl.symm ▸ hp)
    obtain ⟨q, hq⟩ := locate b hf
    have hql := (room_eq b.input b.rect hq).symm.trans (hef.symm.trans hl)
    have hb := mem_occupied.mpr ha
    have ht : q ∈ occupied i E iron := mem_occupied.mpr ⟨f, hf, hq, hi⟩
    simp only [Finset.card_eq_one_iff_existsUnique, Finset.mem_filter]
    exact ⟨⟨a, ⟨hb, hal⟩, fun _ h => unique_mark b (.inl rfl) h.1 hb (h.2.trans hal.symm)⟩,
      ⟨q, ⟨ht, hql⟩, fun _ h => unique_mark b (.inr rfl) h.1 ht (h.2.trans hql.symm)⟩⟩
  · intro p hp
    obtain ⟨e, he, hpe, hb⟩ := mem_occupied.mp hp
    rcases (b.rules e he).up hb with h | ⟨f, hf, hd, h⟩
    · exact .inl (hpe.1.symm.trans h)
    obtain ⟨q, hq⟩ := locate b hf
    rw [down_iff, hq.1, hpe.1, hq.2, hpe.2] at hd
    rw [room_eq b.input b.rect hq] at h
    exact .inr ⟨q, hd.1, Fin.ext hd.2, h.imp_right fun t => mem_occupied.mpr ⟨f, hf, hq, t⟩⟩
  · intro p hp
    obtain ⟨e, he, hpe, hi⟩ := mem_occupied.mp hp
    rcases (b.rules e he).low hi with h | ⟨f, hf, hd, h⟩
    · exact .inl (by rwa [← hpe.1])
    obtain ⟨q, hq⟩ := locate b hf
    rw [down_iff, hq.1, hpe.1, hq.2, hpe.2] at hd
    rw [room_eq b.input b.rect hq] at h
    exact .inr ⟨q, hd.1, Fin.ext hd.2.symm, h.imp_right fun t => mem_occupied.mpr ⟨f, hf, hq, t⟩⟩

end Soundness

/-! ### Building a certificate -/

private theorem ranks {i : DosunFuwariInstance} (hw : WellFormed i) (B : Finset (Cell i))
    (hb : ∀ p, label i p ≠ 0 → ∃! q, q ∈ B ∧ label i q = label i p) :
    ∃ d : Cell i → ℕ, (∀ p, d p ≤ rows i * cols i) ∧
      ∀ p, label i p ≠ 0 → p ∉ B → ∃ q, (roomGraph i).Adj p q ∧ d q < d p := by
  have root : ∀ p : Cell i, ∃ q, label i q = label i p ∧ (label i p ≠ 0 → q ∈ B) := by
    intro p
    by_cases h : label i p = 0
    · exact ⟨p, rfl, fun hn => (hn h).elim⟩
    obtain ⟨q, hq, -⟩ := hb p h
    exact ⟨q, hq.2, fun _ => hq.1⟩
  choose a ha using root
  let d := fun p => (roomGraph i).dist p (a p)
  refine ⟨d, ?_, ?_⟩
  · intro p
    by_cases h : (roomGraph i).Reachable p (a p)
    · obtain ⟨w, hp, hl⟩ := h.exists_path_of_dist
      have hl' := hp.length_lt
      rw [hl] at hl'
      simpa [Cell, d] using hl'.le
    · exact (SimpleGraph.dist_eq_zero_of_not_reachable h).le.trans (Nat.zero_le _)
  · intro p h hn
    have hr := hw.2.2.2 p (a p) h (ha p).1.symm
    obtain ⟨w, hl⟩ := hr.exists_walk_length_eq_dist
    have hne : ¬w.Nil := fun he => hn (he.eq.symm ▸ (ha p).2 h)
    have hadj := w.adj_snd hne
    have hq : label i w.snd = label i p := by
      have he := hadj.2
      rw [SimpleGraph.fromRel_adj] at he
      exact he.2.elim Eq.symm id
    have heq : a w.snd = a p := (hb p h).unique
      ⟨(ha _).2 (hq.symm ▸ h), (ha _).1.trans hq⟩ ⟨(ha _).2 h, (ha _).1⟩
    refine ⟨w.snd, hadj, ?_⟩
    simp only [d, heq, ← hl]
    exact lt_of_le_of_lt (SimpleGraph.dist_le w.tail)
      (by rw [← SimpleGraph.Walk.length_tail_add_one hne]; exact Nat.lt_succ_self _)

private def entry {i : DosunFuwariInstance} (B I : Finset (Cell i)) (d : Cell i → ℕ)
    (p : Cell i) : Bits :=
  delimit (encodeNat p.1) ++ (delimit (encodeNat p.2) ++
    (delimit (encodeNat (d p)) ++ [decide (p ∈ B), decide (p ∈ I)]))

private def certificate (h k : ℕ) (E : List Bits) : Bits :=
  delimit (encodeNat h) ++ (delimit (encodeNat k) ++ (E.map delimit).flatten)

private theorem certify {x : Bits} {i : DosunFuwariInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : DosunFuwariFeasible i) :
    ∃ (B I : Finset (Cell i)) (d : Cell i → ℕ), (∀ p, d p ≤ rows i * cols i) ∧
      check x (certificate (rows i) (cols i) (Finset.univ.toList.map (entry B I d))) = true := by
  obtain ⟨B, I, hdis, hb, hi, hc, hu, hl⟩ := hf
  simp only [Finset.card_eq_one_iff_existsUnique, Finset.mem_filter] at hc
  obtain ⟨d, hd, hs⟩ := ranks hw B (fun p h => (hc p h).1)
  let enc := entry B I d
  let E := Finset.univ.toList.map enc
  have mem (p : Cell i) : enc p ∈ E := List.mem_map.mpr ⟨p, by simp, rfl⟩
  have pos (p : Cell i) : At (enc p) p := by simp [At, enc, entry, r, c, decode_encodeNat]
  have lab (p : Cell i) := room_eq hx hw.2.2.1 (pos p)
  have bal (p : Cell i) : balloon (enc p) = true ↔ p ∈ B := by simp [enc, balloon, flags, entry]
  have ir (p : Cell i) : iron (enc p) = true ↔ p ∈ I := by simp [enc, iron, flags, entry]
  have dep (p : Cell i) : rank (enc p) = d p := by simp [enc, rank, entry, decode_encodeNat]
  refine ⟨B, I, d, hd, ?_⟩
  have he : undelimitBlocks (afterFrame (afterFrame (certificate (rows i) (cols i) E))) =
      some E := by simp [certificate, undelimitBlocks_flatten_delimit]
  rw [check_iff hx he]
  simp only [certificate, firstFrame_delimit, afterFrame_delimit, decode_encodeNat]
  let o : Cell i := (⟨0, hw.1⟩, ⟨0, hw.2.1⟩)
  refine ⟨trivial, hw.2.2.1, ⟨enc o, mem o, (pos o).1, (pos o).2⟩, ?_⟩
  intro e h
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp h
  refine ⟨by rw [(pos p).1]; exact p.1.isLt, by rw [(pos p).2]; exact p.2.isLt,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(pos p).1]
    by_cases h : p.1.val + 1 = rows i
    · exact .inl h
    let q : Cell i := (⟨p.1.val + 1, by omega⟩, p.2)
    refine .inr ⟨enc q, mem q, down_iff.mpr ?_⟩
    rw [(pos p).1, (pos q).1, (pos p).2, (pos q).2]
    exact ⟨rfl, rfl⟩
  · rw [(pos p).2]
    by_cases h : p.2.val + 1 = cols i
    · exact .inl h
    let q : Cell i := (p.1, ⟨p.2.val + 1, by omega⟩)
    refine .inr ⟨enc q, mem q, right_iff.mpr ?_⟩
    rw [(pos p).2, (pos q).2, (pos p).1, (pos q).1]
    exact ⟨rfl, rfl⟩
  · rw [lab, bal, ir]
    exact fun h => h.elim (hb p) (hi p)
  · rw [bal, (pos p).1]
    intro h
    rcases hu p h with h | ⟨q, h₁, h₂, hq⟩
    · exact .inl h
    refine .inr ⟨enc q, mem q, down_iff.mpr ?_, ?_⟩
    · rw [(pos q).1, (pos p).1, (pos q).2, (pos p).2]
      exact ⟨h₁, congrArg Fin.val h₂⟩
    · rwa [lab, bal]
  · rw [ir, (pos p).1]
    intro h
    rcases hl p h with h | ⟨q, h₁, h₂, hq⟩
    · exact .inl h
    refine .inr ⟨enc q, mem q, down_iff.mpr ?_, ?_⟩
    · rw [(pos p).1, (pos q).1, (pos p).2, (pos q).2]
      exact ⟨h₁, congrArg Fin.val h₂.symm⟩
    · rwa [lab, ir]
  · rw [lab, bal]
    intro h
    by_cases h' : p ∈ B
    · exact .inl h'
    obtain ⟨q, ha, hd'⟩ := hs p h h'
    refine .inr ⟨enc q, mem q, (parent_iff (pos p) (pos q) (lab p) (lab q)).mpr ⟨ha, ?_⟩⟩
    rwa [dep, dep]
  · rw [lab]
    intro h
    obtain ⟨q, hq, -⟩ := (hc p h).2
    exact ⟨enc q, mem q, hq.2.symm.trans (lab q).symm, (ir q).mpr hq.1⟩
  · intro f hf
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hf
    rw [compatible_iff (pos p) (pos q) (lab p) (lab q), bal, ir, bal, ir]
    constructor
    · rintro ⟨h, h'⟩ rfl
      exact Finset.disjoint_left.mp hdis h h'
    · rintro ⟨h, ⟨hp, hq⟩ | ⟨hp, hq⟩⟩
      · exact (hc p (hb p hp)).1.unique ⟨hp, rfl⟩ ⟨hq, h.symm⟩
      · exact (hc p (hi p hp)).2.unique ⟨hp, rfl⟩ ⟨hq, h.symm⟩

/-! ### Certificate size -/

private theorem short {x : Bits} {i : DosunFuwariInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (B I : Finset (Cell i)) (d : Cell i → ℕ)
    (hd : ∀ p, d p ≤ rows i * cols i) :
    (certificate (rows i) (cols i) (Finset.univ.toList.map (entry B I d))).length ≤
      16 * (x.length + 1) ^ 2 := by
  have area : rows i * cols i ≤ x.length := by
    have hs := sum_le_of_decode List.length
      (fun _ (_ : List ℕ) h => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le h) hx
    have hm : i.map List.length = i.map (fun _ => cols i) := List.map_congr_left hw.2.2.1
    rw [hm] at hs
    simpa [List.map_const, rows] using hs
  have h : rows i ≤ x.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hx
  have k : cols i ≤ x.length := (Nat.le_mul_of_pos_left _ hw.1).trans area
  have size (n : ℕ) (hn : n ≤ x.length) : n.size ≤ x.length :=
    Nat.size_le.mpr (lt_of_le_of_lt hn x.length.lt_two_pow_self)
  let E := Finset.univ.toList.map (entry B I d)
  have hl : E.length = rows i * cols i := by simp [E, Cell]
  have he : ∀ e ∈ E, (delimit e).length ≤ 12 * x.length + 11 := by
    intro e he
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
    have hr := size _ (p.1.isLt.le.trans h)
    have hc := size _ (p.2.isLt.le.trans k)
    have ht := size _ ((hd p).trans area)
    simp only [entry, length_delimit, List.length_append, BinaryNatEncoding.length_encodeNat,
      List.length_cons, List.length_nil]
    omega
  have ht : (E.map delimit).flatten.length ≤ x.length * (12 * x.length + 11) := by
    rw [List.length_flatten]
    have hb := List.sum_le_length_nsmul ((E.map delimit).map List.length) (12 * x.length + 11)
    refine (hb ?_).trans ?_
    · intro n hn
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp hq
      exact he e he'
    · simpa only [List.length_map, hl, smul_eq_mul] using
        Nat.mul_le_mul_right (12 * x.length + 11) area
  change (certificate _ _ E).length ≤ _
  simp only [certificate, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  nlinarith [size _ h, size _ k]

/-! ### Polynomial time on raw bit strings -/

private theorem polyNext {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) + 1 = decodeNat (b s)) :=
  MaximumWeightConnectedSubgraph.polyNatAdd ha (polyConst [true]) hb

private theorem polyDown {e f : Bits → Bits} (he : IsPolyTime e) (hf : IsPolyTime f) :
    IsPolyTime fun s => down (e s) (f s) :=
  combine Bool.and (polyNext (he.comp polyFirstFrame) (hf.comp polyFirstFrame))
    (polyNatEq ((he.comp polyAfterFrame).comp polyFirstFrame)
      ((hf.comp polyAfterFrame).comp polyFirstFrame))

private theorem polyRight {e f : Bits → Bits} (he : IsPolyTime e) (hf : IsPolyTime f) :
    IsPolyTime fun s => rightward (e s) (f s) :=
  combine Bool.and (polyNext ((he.comp polyAfterFrame).comp polyFirstFrame)
    ((hf.comp polyAfterFrame).comp polyFirstFrame))
    (polyNatEq (he.comp polyFirstFrame) (hf.comp polyFirstFrame))

private theorem polyBalloon {e : Bits → Bits} (he : IsPolyTime e) :
    IsPolyTime fun s => balloon (e s) :=
  polyHead (((he.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame)

private theorem polyIron {e : Bits → Bits} (he : IsPolyTime e) :
    IsPolyTime fun s => iron (e s) :=
  polyHead ((((he.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp polyTail)

private theorem polyLabel {x e : Bits → Bits} (hx : IsPolyTime x) (he : IsPolyTime e) :
    IsPolyTime fun s => frameAt (firstFrame (afterFrame (e s)))
      (frameAt (firstFrame (e s)) (x s)) :=
  polyFrameAt ((he.comp polyAfterFrame).comp polyFirstFrame)
    (polyFrameAt (he.comp polyFirstFrame) hx)

private theorem polyScanCell : IsPolyTime fun s => scanCell (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- Inside the second loop the projections are the input, the first cell, and the second cell.
  have hx := hF.comp hF
  have he := hF.comp hA
  have hf := hA
  have hlabel := polyNatEq (polyLabel hx he) (polyLabel hx hf)
  have hblack := polyNatEq (polyLabel hx hf) (polyConst [])
  have hup : IsPolyTime fun s => withEntry (fun y a f =>
      down f a && (decide (room y f = 0) || balloon f)) (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyDown hf he) (combine Bool.or hblack (polyBalloon hf))
  have hlow : IsPolyTime fun s => withEntry (fun y a f =>
      down a f && (decide (room y f = 0) || iron f)) (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyDown he hf) (combine Bool.or hblack (polyIron hf))
  have hheavy : IsPolyTime fun s => withEntry (fun y a f =>
      decide (room y a = room y f) && iron f) (firstFrame s) (afterFrame s) :=
    combine Bool.and hlabel (polyIron hf)
  have hparent : IsPolyTime fun s => withEntry parent (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and hlabel
      (polyNatLt (((hf.comp hA).comp hA).comp hF) (((he.comp hA).comp hA).comp hF)))
      (combine Bool.or (combine Bool.or (combine Bool.or (polyDown he hf) (polyDown hf he))
        (polyRight he hf)) (polyRight hf he))
  have hsame := combine Bool.and (polyNatEq (he.comp hF) (hf.comp hF))
    (polyNatEq ((he.comp hA).comp hF) ((hf.comp hA).comp hF))
  have hpair : IsPolyTime fun s => withEntry compatible (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine impB (combine Bool.and (polyBalloon he) (polyIron hf)) (polyNotB hsame))
      (combine impB (combine Bool.and hlabel (combine Bool.or
        (combine Bool.and (polyBalloon he) (polyBalloon hf))
        (combine Bool.and (polyIron he) (polyIron hf)))) hsame)
  -- The outer loop carries the original input and the entire certificate.
  have hz := polyPack hx hA
  have hh := he.comp hF
  have hk := (he.comp hA).comp hF
  have hes := (he.comp hA).comp hA
  have hr := hA.comp hF
  have hc := (hA.comp hA).comp hF
  have hbounds := combine Bool.and (polyNatLt hr hh) (polyNatLt hc hk)
  have hsouth := combine Bool.or (polyNext hr hh) (polyAnyF (P := down) (polyDown hF hA) hA hes)
  have heast := combine Bool.or (polyNext hc hk)
    (polyAnyF (P := rightward) (polyRight hF hA) hA hes)
  have hw := polyNotB (polyNatEq (polyLabel hx hA) (polyConst []))
  have hwhite := combine impB (combine Bool.or (polyBalloon hA) (polyIron hA)) hw
  have hb := combine impB (polyBalloon hA)
    (combine Bool.or (polyNatEq hr (polyConst [])) (polyAnyF hup hz hes))
  have hi := combine impB (polyIron hA) (combine Bool.or (polyNext hr hh) (polyAnyF hlow hz hes))
  have hd := combine impB hw (combine Bool.or (polyBalloon hA) (polyAnyF hparent hz hes))
  have ht := combine impB hw (polyAnyF hheavy hz hes)
  have hcover := combine Bool.and (combine Bool.and hbounds hsouth) heast
  have hobjects := combine Bool.and (combine Bool.and (combine Bool.and hcover hwhite) hb) hi
  exact combine Bool.and (combine Bool.and (combine Bool.and hobjects hd) ht)
    (polyAllF hpair hz hes)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have he := (hw.comp polyAfterFrame).comp polyAfterFrame
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_nat) _ hx
  have hh := polyFrameCountEq (hw.comp polyFirstFrame) hx
  have hk := polyAllF (P := frameCountEq) (polyFrameCountEq polyFirstFrame polyAfterFrame)
    ((hw.comp polyAfterFrame).comp polyFirstFrame) hx
  have ho := polyAnyF (P := fun _ e => decide (r e = 0) && decide (c e = 0))
    (combine Bool.and (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyConst []))
      (polyNatEq ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame) (polyConst [])))
    (polyConst []) he
  have h := combine Bool.and hd (combine Bool.and (combine Bool.and (combine Bool.and hh hk) ho)
    (polyAllF polyScanCell (polyPack hx hw) he))
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have hp : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hp, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify, check]

/-- **DOSUN-FUWARI belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem dosunFuwari_mem_NP : dosunFuwariDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DosunFuwariInstance) x with
  | none => simp [dosunFuwariDec, hx, verify]
  | some i =>
    simp only [dosunFuwariDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨B, I, d, hd, hv⟩ := certify hx hw hf
      refine ⟨certificate (rows i) (cols i) (Finset.univ.toList.map (entry B I d)), ?_, ?_⟩
      · simpa using short hx hw B I d hd
      · simpa [verify, hx] using hv
    · rintro ⟨w, -, hv⟩
      obtain ⟨E, b⟩ := board_of_check hx (Bool.and_eq_true_iff.mp hv).2
      exact sound b

end MetaMathlibExt.Complexity.NPComplete.DosunFuwari
