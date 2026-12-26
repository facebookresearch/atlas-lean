/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
import CSLibExt.Computability.Complexity.TimeHierarchy.BlockInterpreter
import CSLibExt.Computability.Complexity.TimeHierarchy.Clock
import CSLibExt.Computability.Machines.Turing.MultiTape.CodeCompleteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic time hierarchy

On the finite-state binary multi-tape model, some language is decidable in quadratic time but
not in linear time.

## References

- [J. Hartmanis and R. E. Stearns, *On the computational complexity of algorithms*
  (§I, pp. 285–286)][hartmanisStearns1965complexity] (historical background).
-/

open MetaMathlibExt.BitstringEncoding
  (delimit length_delimit undelimitBlocks undelimitBlocks_flatten_delimit)
open Cslib.Turing.Universal.Clocked (cell)

namespace MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy

open Cslib.Turing.MultiTapeTM Code

private instance instEngineRegDecidableEq : DecidableEq Host.engine.Reg := Host.engine.decReg
private instance instEngineRegFinite : Finite Host.engine.Reg := Host.engine.finiteReg
private instance instEngineLabelFinite : Finite Host.engine.Label := Host.engine.finiteLabel

-- Only the active prefixes are touched during a batch; the suffixes can remain on the backing tape.
private def joinTape (hot cold : Code.Tape) : Code.Tape :=
  (hot.1 ++ cold.1, hot.2 ++ cold.2)

private def Safe (n : ℕ) (hot cold : List (Option Bool)) : Prop :=
  cold = [] ∨ n ≤ hot.length

private def SafeTape (n : ℕ) (hot cold : Code.Tape) : Prop :=
  Safe n hot.1 cold.1 ∧ Safe n hot.2 cold.2

private theorem safe_mono {m n : ℕ} {h c : List (Option Bool)} (s : Safe n h c) (le : m ≤ n) :
    Safe m h c := s.imp_right le.trans

private theorem safe_split (n : ℕ) (l : List (Option Bool)) : Safe n (l.take n) (l.drop n) := by
  by_cases h : n ≤ l.length
  · exact Or.inr (by simp [List.length_take, h])
  · exact Or.inl (List.drop_eq_nil_of_le (by omega))

private theorem safe_heads {n : ℕ} {h c : List (Option Bool)} (s : Safe (n + 1) h c) :
    (h ++ c).headI = h.headI ∧ (h ++ c).tail = h.tail ++ c := by
  rcases s with rfl | hn
  · simp
  · cases h with
    | nil => simp at hn
    | cons _ _ => exact ⟨rfl, rfl⟩

private theorem safe_write {n : ℕ} {h c : Code.Tape} (s : SafeTape (n + 1) h c)
    (w : Option (Option Bool)) :
    Tape.write w (joinTape h c) = joinTape (Tape.write w h) c ∧
      SafeTape (n + 1) (Tape.write w h) c := by
  cases w with
  | none => exact ⟨rfl, s⟩
  | some b =>
    refine ⟨?_, s.1, ?_⟩
    · simp [Tape.write, joinTape, (safe_heads s.2).2]
    · exact s.2.imp_right (by simp [Tape.write]; omega)

private theorem safe_move {n : ℕ} {h c : Code.Tape} (s : SafeTape (n + 1) h c) (m : ℕ) :
    Tape.move m (joinTape h c) = joinTape (Tape.move m h) c ∧ SafeTape n (Tape.move m h) c := by
  have h₁ := safe_heads s.1
  have h₂ := safe_heads s.2
  by_cases hl : m = 0
  · refine ⟨by simp [Tape.move, joinTape, hl, h₁], ?_, ?_⟩
    · exact s.1.imp_right (by simp [Tape.move, hl]; omega)
    · exact s.2.imp_right (by simp [Tape.move, hl]; omega)
  by_cases hs : m = 1
  · subst m
    exact ⟨rfl, safe_mono s.1 (Nat.le_succ _), safe_mono s.2 (Nat.le_succ _)⟩
  · refine ⟨by simp [Tape.move, joinTape, hl, hs, h₂], ?_, ?_⟩
    · exact s.1.imp_right (by simp [Tape.move, hl, hs]; omega)
    · exact s.2.imp_right (by simp [Tape.move, hl, hs]; omega)

private def cells (t : Code.Tape) : ℕ := t.1.length + t.2.length

private theorem cells_write (w : Option (Option Bool)) (t : Code.Tape) :
    cells (Tape.write w t) ≤ cells t + 1 := by
  cases w <;> simp [Tape.write, cells]
  omega

private theorem cells_move (m : ℕ) (t : Code.Tape) :
    cells (Tape.move m t) ≤ cells t + 1 := by
  unfold Tape.move
  split_ifs <;> simp [cells] <;> omega

private theorem cells_step {k : ℕ} (code : Code k) (x : List Bool) (f : Config k) (i : Fin k) :
    cells ((Config.step code x f).tapes i) ≤ cells (f.tapes i) + 2 := by
  unfold Config.step
  split
  · omega
  · apply (cells_move ..).trans
    exact Nat.add_le_add_right (cells_write ..) 1

private theorem cells_iterate {k : ℕ} (code : Code k) (x : List Bool) (f : Config k)
    (i : Fin k) (j : ℕ) : cells (((Config.step code x)^[j] f).tapes i) ≤
      cells (f.tapes i) + 2 * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (cells_step ..).trans (by omega)

private def cellBits : Option Bool → List Bool
  | none => [false, false]
  | some b => [true, b]

private theorem takeCells (s : List (Option Bool)) (b : ℕ) :
    (s.flatMap cellBits).take (2 * b) = (s.take b).flatMap cellBits := by
  induction b generalizing s with
  | zero => simp
  | succ b ih =>
    cases s with
    | nil => simp
    | cons x xs => cases x <;> simp [cellBits, Nat.mul_succ, ih]

private theorem dropCells (s : List (Option Bool)) (b : ℕ) :
    (s.flatMap cellBits).drop (2 * b) = (s.drop b).flatMap cellBits := by
  induction b generalizing s with
  | zero => simp
  | succ b ih =>
    cases s with
    | nil => simp
    | cons x xs => cases x <;> simp [cellBits, Nat.mul_succ, ih]

private def halves {k : ℕ} (t : Fin k → Code.Tape) :=
  (List.finRange k).flatMap fun i => [(t i).1, (t i).2]

private def packed {k : ℕ} (t : Fin k → Code.Tape) :=
  (halves t).flatMap fun s => delimit (s.flatMap cellBits)

private def pairedFields {k : ℕ} (t u : Fin k → Code.Tape) :=
  (List.finRange k).flatMap fun i =>
    [((t i).1.flatMap cellBits, (u i).1.flatMap cellBits), ((t i).2.flatMap cellBits,
      (u i).2.flatMap cellBits)]

end MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy

namespace MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy.Sim
open Cslib.Turing.MultiTapeTM Code Function

private structure Input where
  past : List Bool
  future : List Bool
  leftEnd : Bool

private def Input.word (z : Input) := z.past.reverse ++ z.future
private def Input.pos (z : Input) := if z.leftEnd then 0 else z.past.length + 1
private def Input.valid (z : Input) := z.leftEnd = true → z.past = []
private def Input.sym (z : Input) := if z.leftEnd then none else z.future.head?
private def Input.left (z : Input) : Input := match z.past with
  | [] => {z with leftEnd := true}
  | b :: bs => ⟨bs, b :: z.future, false⟩
private def Input.right (z : Input) : Input :=
  if z.leftEnd then {z with leftEnd := false} else match z.future with
  | [] => z
  | b :: bs => ⟨b :: z.past, bs, false⟩
private def Input.move (z : Input) (m : ℕ) := if m = 0 then z.left else if m = 1 then z else z.right

private theorem input_sym (z : Input) : Config.inputSym z.word z.pos = z.sym := by
  obtain ⟨l, r, b⟩ := z; cases b with
  | true => rfl
  | false =>
    simp only [Input.word, Input.pos, Input.sym, Config.inputSym, Bool.false_eq_true, ↓reduceIte,
      Nat.add_one_ne_zero, Nat.add_sub_cancel]
    rw [List.getElem?_append_right (by simp)]
    cases r <;> simp

private theorem input_move (z : Input) (m : ℕ) (v : z.valid) :
    (z.move m).valid ∧ (z.move m).word = z.word ∧
      (z.move m).pos = Config.moveInput z.word.length z.pos m := by
  obtain ⟨l, r, b⟩ := z
  cases b <;> cases l <;> cases r <;>
    simp_all [Input.move, Input.right, Input.left, Input.valid, Input.word,
      Input.pos, Config.moveInput] <;>
    split_ifs <;> simp_all [List.append_assoc]

private structure V (k : ℕ) where
  q : Option ℕ
  inp : Input
  work : Fin k → Code.Tape
  out : List Bool
private def init (k : ℕ) (x : List Bool) : V k := ⟨some 0, ⟨[], x, false⟩, fun _ => ([], []), []⟩
private def applyAct {k : ℕ} (a : CodeAction k) (v : V k) : V k :=
  ⟨a.next, v.inp.move a.inputMove,
    fun i => Tape.move (a.work i).2 (Tape.write (a.work i).1 (v.work i)),
      (v.out ++ a.out.toList).take 2⟩
private def step {k : ℕ} (c : Code k) (v : V k) := match v.q with
  | none => v
  | some q => applyAct (c.act q v.inp.sym (fun i => (v.work i).read)) v
private structure Rep {k : ℕ} (x : List Bool) (v : V k) (e : Config k) : Prop where
  q : v.q = e.state
  word : v.inp.word = x
  pos : v.inp.pos = e.inputPos
  valid : v.inp.valid
  work : v.work = e.tapes
  out : v.out = e.output.take 2

private theorem take_two_append (s t : List Bool) : ((s.take 2) ++ t).take 2 = (s ++ t).take 2 := by
  cases s with | nil => rfl | cons a s => cases s with | nil => rfl | cons b s => rfl

private theorem repStep {k : ℕ} (c : Code k) {x : List Bool} {v : V k} {e : Config k}
    (h : Rep x v e) :
    Rep x (step c v) (Config.step c x e) := by
  have hread := input_sym v.inp
  rw [h.word, h.pos] at hread
  unfold step Config.step
  rw [← h.q, ← h.work, hread]
  cases v.q with
  | none => exact h
  | some q =>
    simp only
    generalize c.act q v.inp.sym (fun i => (v.work i).read) = a
    have hi := input_move v.inp a.inputMove h.valid
    refine ⟨rfl, hi.2.1.trans h.word, ?_, hi.1, ?_, ?_⟩
    · simpa only [applyAct, Config.apply, ← h.word, ← h.pos] using hi.2.2
    · simp [applyAct, Config.apply, h.work]
    · simp [applyAct, Config.apply, h.out, take_two_append]

private def run {k : ℕ} (c : Code k) (x : List Bool) (t : ℕ) := (step c)^[t] (init k x)
private theorem repRun {k : ℕ} (c : Code k) (x : List Bool) (t : ℕ) :
    Rep x (run c x t) ((Config.step c x)^[t] Config.init) := by
  unfold run
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, by simp [init, Input.valid], rfl, rfl⟩
  | succ t ih => rw [iterate_succ_apply', iterate_succ_apply']; exact repStep c ih

private structure Cold (k : ℕ) where
  past : List Bool
  future : List Bool
  work : Fin k → Code.Tape

-- The input zipper keeps the two clamped end positions distinct.
private def joinI (z : Input) (p f : List Bool) : Input := ⟨z.past ++ p, z.future ++ f, z.leftEnd⟩
private def glue {k : ℕ} (z : V k) (cold : Cold k) : V k :=
  {z with inp := joinI z.inp cold.past cold.future, work :=
    fun i => joinTape (z.work i) (cold.work i)}
private def guard (n : ℕ) (l c : List Bool) := c = [] ∨ n ≤ l.length
private def guardI (n : ℕ) (z : Input) (p f : List Bool) := guard n z.past p ∧ guard n z.future f
private def guarded {k : ℕ} (n : ℕ) (z : V k) (c : Cold k) :=
  guardI n z.inp c.past c.future ∧ ∀ i, SafeTape n (z.work i) (c.work i)

private theorem localInput (n : ℕ) (z : Input) (p f : List Bool) (m : ℕ)
    (h : guardI (n + 1) z p f) :
    (joinI z p f).sym = z.sym ∧ (joinI z p f).move m = joinI (z.move m) p f ∧
      guardI n (z.move m) p f := by
  rcases h with ⟨hp, hf⟩
  obtain ⟨l, r, e⟩ := z
  rcases hp with rfl | hp <;> rcases hf with rfl | hf <;> cases l <;> cases r <;> cases e <;>
    simp_all [guardI, guard, joinI, Input.sym, Input.move, Input.left, Input.right] <;>
    split_ifs <;> simp_all <;> omega

private theorem local_step {k n : ℕ} (c : Code k) (z : V k) (u : Cold k) (h : guarded (n + 1) z u) :
    step c (glue z u) = glue (step c z) u ∧ guarded n (step c z) u := by
  have hi := localInput n z.inp u.past u.future
  have hread : (glue z u).inp.sym = z.inp.sym := (hi 1 h.1).1
  have ht : (fun i => ((glue z u).work i).read) = (fun i => (z.work i).read) :=
    funext fun i => (safe_heads (h.2 i).2).1
  unfold step
  change (match z.q with | none => _ | some _ => _) = _ ∧ _
  cases z.q with
  | none =>
    have down {s t} (v : guard (n + 1) s t) : guard n s t := v.imp_right (Nat.le_succ n).trans
    exact ⟨rfl, ⟨down h.1.1, down h.1.2⟩, fun i => ⟨safe_mono (h.2 i).1 (Nat.le_succ n),
      safe_mono (h.2 i).2 (Nat.le_succ n)⟩⟩
  | some q =>
    simp only [ht, hread]
    generalize c.act q z.inp.sym (fun i => (z.work i).read) = a
    have hw (i : Fin k) := safe_write (h.2 i) (a.work i).1
    have hm (i : Fin k) := safe_move (hw i).2 (a.work i).2
    refine ⟨?_, (hi a.inputMove h.1).2.2, fun i => (hm i).2⟩
    unfold glue applyAct
    congr 1
    · exact (hi a.inputMove h.1).2.1
    · funext i; rw [(hw i).1, (hm i).1]

private def hot {k : ℕ} (b : ℕ) (z : V k) : V k := {z with
  inp := ⟨z.inp.past.take b, z.inp.future.take b, z.inp.leftEnd⟩
  work := fun i => ((z.work i).1.take b, (z.work i).2.take b)}
private def cold {k : ℕ} (b : ℕ) (z : V k) : Cold k :=
  ⟨z.inp.past.drop b, z.inp.future.drop b, fun i => ((z.work i).1.drop b, (z.work i).2.drop b)⟩

private theorem whole_epoch {k : ℕ} (c : Code k) (b : ℕ) (z : V k) :
    glue ((step c)^[b] (hot b z)) (cold b z) = (step c)^[b] z := by
  have iter (n : ℕ) (h : V k) (u : Cold k) (g : guarded n h u) :
      glue ((step c)^[n] h) u = (step c)^[n] (glue h u) := by
    induction n generalizing h with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply, iterate_succ_apply, (local_step c h u g).1,
        ih _ (local_step c h u g).2]
  have g (l : List Bool) : guard b (l.take b) (l.drop b) := by
    by_cases h : b ≤ l.length
    · exact Or.inr (by simp [h])
    · exact Or.inl (List.drop_eq_nil_of_le (by omega))
  rw [iter b _ _ ⟨⟨g _, g _⟩, fun i => ⟨safe_split b _, safe_split b _⟩⟩]
  simp [glue, hot, cold, joinI, joinTape]

open Cslib.Turing.MultiTapeTM Code Function
private abbrev Word := List Bool
private def qbits : Option ℕ → Word
  | none => [] | some q => List.replicate (q + 1) true
private def ctrl {k : ℕ} (v : V k) : List Word := [[v.inp.leftEnd], qbits v.q, v.out]
private def words {k : ℕ} (v : V k) : List Word :=
  v.inp.future :: v.inp.past :: ctrl v ++ (halves v.work).map (List.flatMap cellBits)
private def pack {k : ℕ} (v : V k) : Word := (words v).flatMap delimit
private def fields {k : ℕ} (b : ℕ) (c : Code k) (v : V k) : List (ℕ × Word) :=
  [(b, v.inp.future), (b, v.inp.past), (1, [v.inp.leftEnd]), (c.stateBound,
    qbits v.q), (2, v.out)] ++
    (halves v.work).map (fun l => (2 * b, l.flatMap cellBits))
private def pairs {k : ℕ} (z : V k) (u : Cold k) : List (Word × Word) :=
  [(z.inp.future, u.future), (z.inp.past, u.past), ([z.inp.leftEnd], []),
    (qbits z.q, []), (z.out, [])] ++
    pairedFields z.work u.work

private def decodeCells : Word → List (Option Bool)
  | b :: x :: xs => (if b then some x else none) :: decodeCells xs | _ => []
private theorem decode_cells (l : List (Option Bool)) : decodeCells (l.flatMap cellBits) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [cellBits, decodeCells, ih]
private theorem qbits_inj : Injective qbits := by
  intro a b h
  have hl := congrArg List.length h
  cases a <;> cases b <;> simp_all [qbits]

private theorem tapes_inj {k : ℕ} (u v : Fin k → Code.Tape)
    (e : (halves u).map (List.flatMap cellBits) = (halves v).map
      (List.flatMap cellBits)) : u = v := by
  have aux (is : List (Fin k)) (he : is.flatMap (fun i => [(u i).1.flatMap cellBits,
    (u i).2.flatMap cellBits]) =
      is.flatMap (fun i => [(v i).1.flatMap cellBits, (v i).2.flatMap cellBits])) : ∀ i ∈ is,
        u i = v i := by
    induction is with
    | nil => simp
    | cons j js ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨h₁, h₂, h⟩ := he
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Prod.ext (by simpa [decode_cells] using congrArg decodeCells h₁)
          (by simpa [decode_cells] using congrArg decodeCells h₂)
      · exact ih h i hi
  apply funext; intro i
  exact aux (List.finRange k) (by simpa [halves, List.map_flatMap] using e) i (by simp)

private theorem pack_inj {k : ℕ} : Injective (pack (k := k)) := by
  intro v z h
  have hw := congrArg undelimitBlocks h
  simp only [pack, List.flatMap_def, undelimitBlocks_flatten_delimit, Option.some.injEq] at hw
  simp only [words, ctrl, List.cons_append, List.nil_append, List.cons.injEq, and_true] at hw
  obtain ⟨r, f, e, q, o, t⟩ := hw
  have he := tapes_inj _ _ t
  have hq := qbits_inj q
  cases v with | mk vQ vint vw vo =>
    cases z with | mk zQ zint zw zo =>
      cases vint; cases zint; simp_all

private theorem fields_pack {k : ℕ} (b : ℕ) (c : Code k) (v : V k) : Host.inputs
    (fields b c v) = pack v := by
  simp [Host.inputs, fields, pack, words, ctrl, List.flatMap_map]
private theorem hot_pack {k : ℕ} (b : ℕ) (c : Code k) (v : V k) (hq :
    (qbits v.q).length ≤ c.stateBound)
    (ho : v.out.length ≤ 2) : Host.heads (fields b c v) = pack (hot b v) := by
  simp [Host.heads, fields, pack, words, ctrl, hot, halves, List.flatMap_map, List.flatMap_assoc,
    List.take_of_length_le hq, List.take_of_length_le ho, takeCells]
private theorem pairs_heads {k : ℕ} (v : V k) (u : Cold k) : Host.joinH (pairs v u) = pack v := by
  simp [Host.joinH, pairs, pairedFields, pack, words, ctrl, halves, List.flatMap_assoc,
    List.flatMap_map]
private theorem pairs_tails {k : ℕ} (b : ℕ) (c : Code k) (v z : V k)
    (hq : (qbits v.q).length ≤ c.stateBound) (ho : v.out.length ≤ 2) :
    Host.joinC (pairs z (cold b v)) = Host.tails (fields b c v) := by
  simp [Host.joinC, Host.tails, fields, pairs, pairedFields, cold, halves,
    List.flatMap_map, List.flatMap_assoc,
    List.drop_eq_nil_of_le hq, List.drop_eq_nil_of_le ho, dropCells]
private theorem pairs_join {k : ℕ} (v : V k) (u : Cold k) : Host.joined
    (pairs v u) = pack (glue v u) := by
  simp [Host.joined, pairs, pairedFields, pack, words, ctrl, glue, joinTape,
    joinI, halves, List.flatMap_assoc, List.flatMap_map]

open Cslib.Turing.MultiTapeTM Code Function Host

private theorem qbound {k : ℕ} (c : Code k) (w : Word) (t : ℕ) :
    (qbits (run c w t).q).length ≤ c.stateBound := by
  cases hq : (run c w t).q with
  | none => exact Nat.zero_le _
  | some j =>
    have e := ((repRun c w t).q.trans (Code.represents_iterate c w t).state).symm.trans hq
    have s := Finset.le_sup (f := id) (c.state_runFrom_mem_states w t e)
    simpa [Code.stateBound, qbits] using s
private theorem obound {k : ℕ} (c : Code k) (w : Word) (t : ℕ) : (run c w t).out.length ≤ 2 := by
  rw [(repRun c w t).out]; simp

private def lims {k : ℕ} (b : ℕ) (c : Code k) := limits (fields b c (init k []))
private theorem field_limits {k : ℕ} (b : ℕ) (c : Code k) (v : V k) : limits
    (fields b c v) = lims b c := by
  simp [lims, Host.limits, fields, halves, List.flatMap_map, List.flatMap_assoc]

private theorem key_bound (fs : List (ℕ × Word)) : (heads fs).length ≤ 2 * (limits fs).length := by
  induction fs with
  | nil => simp [heads]
  | cons f fs ih =>
    change (delimit (f.2.take f.1) ++ heads fs).length ≤ 2 * (cell f.1 ++ limits fs).length
    simp only [cell, List.length_append, length_delimit, List.length_take,
      List.length_replicate, List.length_cons, List.length_nil]
    omega

private def reply {k : ℕ} (d : V k) := match d.q with
  | none => [decide (d.out ≠ [true]), true]
  | some _ => (pack d).reverse ++ [false]
-- This function fills a finite table on the diagonal input. The interpreter only reads its bits.
private noncomputable def transition {k : ℕ} (b : ℕ) (c : Code k) (key : Word) : Word := by
  classical
  exact if h : ∃ z : V k, pack z = key then reply ((step c)^[b] h.choose) else []
private theorem transition_ok {k : ℕ} (b : ℕ) (c : Code k) (z : V k) :
    transition b c (pack z) = reply ((step c)^[b] z) := by
  classical
  have h : ∃ y, pack y = pack z := ⟨z, rfl⟩
  simp only [transition, dite_eq_left h, pack_inj h.choose_spec]
private noncomputable def table {k : ℕ} (b : ℕ) (c : Code k) :=
  engine.compileTable (2 * (lims b c).length) (transition b c)
private theorem epoch_eq {k : ℕ} (b : ℕ) (c : Code k) (w : Word) (t : ℕ) :
    glue ((step c)^[b] (hot b (run c w t))) (cold b (run c w t)) = run c w (t + b) := by
  rw [whole_epoch, run, run, Nat.add_comm t b, iterate_add_apply]

private theorem tail_init {k : ℕ} (w : Word) : pack (init k w) = delimit w ++
    (pack (init k [])).drop 1 := by
  rfl

private theorem eval_answer {k : ℕ} (c : Code k) (w : Word) (t T : ℕ)
    (halt : (run c w t).q = none) (ht : c.toTM.RunsInTime w T) :
    decide ((run c w t).out ≠ [true]) = true ↔ c.evalSteps w T ≠ some [true] := by
  let e := (Config.step c w)^[t] Config.init
  have hv := repRun c w t
  have q : e.state = none := hv.q.symm.trans halt
  have h₁ : c.evalSteps w t = some e.output := by
    change (match e.state with | none => some e.output | some _ => none) = _
    rw [q]
  obtain ⟨y, h₂⟩ := Option.isSome_iff_exists.mp ((c.isSome_evalSteps_iff_runsInTime w T).mpr ht)
  have x₁ := c.evalSteps_mono h₁ (Nat.le_max_left t T)
  have x₂ := c.evalSteps_mono h₂ (Nat.le_max_right t T)
  have eout : y = e.output := Option.some.inj (x₂.symm.trans x₁)
  rw [h₂, eout, hv.out]
  change decide (e.output.take 2 ≠ [true]) = true ↔ some e.output ≠ some [true]
  generalize e.output = o
  cases o with
  | nil => decide
  | cons a l => cases l <;> simp

open Cslib.Turing.MultiTapeTM Code Function Host MetaMathlibExt.TM2Program

private theorem tail_size (fs : List (ℕ × Word)) : (tails fs).length ≤ (inputs fs).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change (delimit (f.2.drop f.1) ++ tails fs).length ≤ (delimit f.2 ++ inputs fs).length
    simp only [List.length_append, length_delimit, List.length_drop]; omega
private theorem scan_size (fs : List (ℕ × Word)) : Scan.bound fs ≤
    (limits fs).length + 2 * (inputs fs).length + 1 := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
    change _ ≤ (cell f.1 ++ limits fs).length + 2 * (delimit f.2 ++ inputs fs).length + 1
    simp only [Scan.bound, List.map_cons, List.sum_cons] at *
    simp only [cell, List.length_append, List.length_replicate,
      List.length_singleton, length_delimit]
    omega
private theorem join_size (ps : List (Word × Word)) : joinTime ps ≤ 3 * (joined ps).length + 1 := by
  induction ps with
  | nil => decide
  | cons f ps ih =>
    change _ ≤ 3 * (delimit (f.1 ++ f.2) ++ joined ps).length + 1
    simp only [joinTime, List.map_cons, List.sum_cons] at *
    simp only [List.length_append, length_delimit]; omega
private theorem fetch_size (tree : Word) (fs : List (ℕ × Word)) :
    readCost tree fs ≤ 3 * (inputs fs).length + 5 * (tree.length + (limits fs).length) + 12 := by
  unfold readCost; have := key_bound fs; have := scan_size fs; have := tail_size fs; omega

private theorem cellBits_len (l : List (Option Bool)) : (l.flatMap cellBits).length =
    2 * l.length := by
  induction l with | nil => rfl | cons a l ih => cases a <;> simp [cellBits, ih]; all_goals omega
private theorem storage_bytes {k : ℕ} (t : Fin k → Code.Tape) (m : ℕ) (h : ∀ i, cells (t i) ≤ m) :
    (packed t).length ≤ k * (4 * m + 2) := by
  have aux (js : List (Fin k)) : (js.flatMap fun i => delimit ((t i).1.flatMap cellBits) ++
      delimit ((t i).2.flatMap cellBits)).length ≤ js.length * (4 * m + 2) := by
    induction js with
    | nil => simp
    | cons j js ih =>
      have hj := h j
      unfold cells at hj
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        length_delimit, cellBits_len]
      rw [Nat.add_mul, one_mul]
      omega
  simpa [packed, halves, List.flatMap_assoc] using aux (List.finRange k)

private def fixedSpace {k : ℕ} (c : Code k) := 2 * k + 2 * c.stateBound + 11
private theorem pack_size {k : ℕ} (c : Code k) (x : Word) (t : ℕ) :
    (pack (run c x t)).length ≤ 2 * x.length + 8 * k * t + fixedSpace c := by
  let v := run c x t
  have hr := repRun c x t
  have hi : v.inp.past.length + v.inp.future.length = x.length := by
    simpa [Input.word] using congrArg List.length hr.word
  have hq := qbound c x t
  have ho := obound c x t
  have hc (i : Fin k) : cells (v.work i) ≤ 2 * t := by
    rw [show v.work = _ from hr.work]
    simpa [Config.init, cells] using cells_iterate c x (Config.init (k := k)) i t
  have hs := storage_bytes v.work (2 * t) hc
  have eq : pack v = delimit v.inp.future ++ (delimit v.inp.past ++
    (delimit [v.inp.leftEnd] ++
      (delimit (qbits v.q) ++ (delimit v.out ++ packed v.work)))) := by
    simp [pack, words, ctrl, packed, List.flatMap_map]
  change (pack v).length ≤ _
  rw [eq]
  simp only [List.length_append, length_delimit, List.length_singleton, fixedSpace]
  change (qbits v.q).length ≤ _ at hq
  change v.out.length ≤ _ at ho
  nlinarith

private def rate (k m : ℕ) := 7 * (2 + 8 * k * m)
private noncomputable def overhead {k : ℕ} (b : ℕ) (c : Code k) :=
  7 * fixedSpace c + 5 * ((table b c).length + (lims b c).length) + 16
private theorem phase_cost {k : ℕ} (c : Code k) (x : Word) (t b m : ℕ) (ht : t + b ≤ m * x.length) :
    let v := run c x t
    let z := (step c)^[b] (hot b v)
    let ps := pairs z (cold b v)
    readCost (table b c) (fields b c v) + joinTime ps + (joined ps).length + 3 ≤
      rate k m * x.length + overhead b c := by
  intro v z ps
  have hj : joined ps = pack (run c x (t + b)) :=
    (pairs_join ..).trans (congrArg pack (epoch_eq ..))
  have h₁ := fetch_size (table b c) (fields b c v)
  rw [fields_pack, field_limits] at h₁
  have h₂ := join_size ps
  rw [hj] at h₂ ⊢
  have h₃ := pack_size c x t
  have h₄ := pack_size c x (t + b)
  change (pack v).length ≤ _ at h₃
  have h₅ := Nat.mul_le_mul_left (8 * k) ht
  have h₆ := Nat.mul_le_mul_left (8 * k) (show t ≤ m * x.length by omega)
  unfold rate overhead
  nlinarith

open Cslib.Turing.MultiTapeTM Code Function Host MetaMathlibExt.TM2Program

private noncomputable def startAt {k : ℕ} (b : ℕ) (c : Code k) (x pad rest : Word) (t : ℕ) :=
  engine.loop (table b c) (lims b c) (pack (run c x t)) pad rest

-- Count completed batches up to a time by which the simulated code must have halted.
private theorem blocks {k : ℕ} (c : Code k) (b m : ℕ) (w pad : Word) (T : ℕ)
    (timely : c.toTM.RunsInTime w T) (j t : ℕ) (rest : Word)
    (live : (run c w t).q ≠ none) (last : (run c w (t + j * b)).q = none)
    (finish : t + j * b ≤ m * w.length) : ∃ d : _root_.Turing.TM2.Cfg
      (fun _ : engine.Reg => Bool) engine.Label Bool,
    RunLe engine.code (j * (rate k m * w.length + overhead b c)) (startAt b c w pad rest t) d ∧
      d.l = none ∧
      (d.var = true ↔ c.evalSteps w T ≠ some [true]) := by
  induction j generalizing t rest with
  | zero => exact False.elim (live (by simpa using last))
  | succ j ih =>
    let v := run c w t
    let z := (step c)^[b] (hot b v)
    let fs := fields b c v
    let ps := pairs z (cold b v)
    have next := epoch_eq b c w t
    have q : z.q = (run c w (t + b)).q := by rw [← next]; rfl
    have out : z.out = (run c w (t + b)).out := by rw [← next]; rfl
    have cost := phase_cost c w t b m (show t + b ≤
      m * w.length by rw [Nat.succ_mul] at finish; omega)
    change readCost _ fs + joinTime ps + (joined ps).length + 3 ≤ _ at cost
    have hk : (heads fs).length ≤ 2 * (lims b c).length := by
      simpa only [fs, field_limits] using key_bound fs
    have qt : transition b c (heads fs) = reply z := by
      rw [hot_pack b c v (qbound c w t) (obound c w t), transition_ok]
    have es : inputs fs = pack v := fields_pack ..
    have el : limits fs = lims b c := field_limits ..
    cases hq : z.q with
    | none =>
      simp only [reply, hq] at qt
      obtain ⟨d, r, hd, ha⟩ := engine.stop _ _ fs _ pad rest hk qt
      change RunLe engine.code (readCost (table b c) fs + 1) _ _ at r
      rw [es, el] at r
      refine ⟨d, r.mono ?_, hd, ?_⟩
      · rw [Nat.succ_mul]; omega
      · rw [ha, out]; exact eval_answer c w (t + b) T (q.symm.trans hq) timely
    | some s =>
      have hh : joinH ps = pack z := pairs_heads ..
      have hc : joinC ps = tails fs := pairs_tails b c v z (qbound c w t) (obound c w t)
      have en : joined ps = pack (run c w (t + b)) := (pairs_join ..).trans (congrArg pack next)
      simp only [reply, hq, ← hh] at qt
      obtain ⟨tail, r⟩ := engine.again _ _ fs ps pad rest hk hc qt
      change RunLe engine.code (readCost (table b c) fs + joinTime ps +
        (joined ps).length + 3) _ _ at r
      rw [es, el, en] at r
      have hn : (run c w (t + b)).q ≠ none := by rw [← q, hq]; simp
      have et : t + b + j * b = t + (j + 1) * b := by rw [Nat.succ_mul]; omega
      obtain ⟨d, rr, hd, ha⟩ := ih (t + b) tail hn (et ▸ last) (et ▸ finish)
      rw [en] at cost
      exact ⟨d, ((r.mono cost).trans rr).mono (by rw [Nat.succ_mul]; omega), hd, ha⟩

private theorem run_halts {k : ℕ} (c : Code k) (w : Word) (T : ℕ) (ht : c.toTM.RunsInTime w T) :
    (run c w T).q = none :=
  ((repRun c w T).q.trans (Code.represents_iterate c w T).state).trans
    (halted_runFrom_of_runsInTime ht)

end MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy.Sim

namespace MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy

open Cslib.Turing.MultiTapeTM Code Function Host Sim MetaMathlibExt.TM2Program

private theorem separates_of_engine (good : ∀ (a b k : ℕ) (c : Code k),
    TimeBoundedBy c.toTM (fun n => a * n + b) → ∃ w : List Bool, ∃ d,
      RunLe engine.code (w.length ^ 2) ⟨some engine.entry, false,
        update (fun _ => []) engine.port w⟩ d ∧
      d.l = none ∧ (d.var = true ↔ c.evalSteps w (a * w.length + b) ≠ some [true])) :
    ∃ L : Set (List Bool), L ∈ DTIME (fun n => n ^ 2) ∧ L ∉ DTIME (fun n => n) := by
  let D := Clock.compileClock engine.code engine.entry false engine.port
  refine ⟨D.language, D.quadratic, ?_⟩
  intro h
  obtain ⟨a, b, k, c, hd, ht, -⟩ := mem_DTIME_iff_exists_code.mp h
  obtain ⟨w, d, run, e, answer⟩ := good a b k c ht
  have hw := (D.on_halt w d run e).trans answer
  have hb := ht w
  have he := (c.evalSteps_eq_some_iff w (a * w.length + b) _).mpr
    ⟨halted_runFrom_of_runsInTime hb, (computes_iff_output_of_runsInTime hb).mp (hd w)⟩
  by_cases hm : w ∈ D.language
  · have hi : _root_.Turing.MultiTapeTM.indicator D.language w = true := ite_eq_left hm
    rw [hi] at he
    exact (hw.mp hm) he
  · have hi : _root_.Turing.MultiTapeTM.indicator D.language w = false := ite_eq_right hm
    rw [hi] at he
    exact hm (hw.mpr (he ▸ (by decide)))

/-- **Deterministic time hierarchy: quadratic versus linear time.** There is a language $L$ of
bitstrings that lies in the multi-tape deterministic time class $\mathrm{DTIME}(n^2)$ but not in
$\mathrm{DTIME}(n)$.

Source: J. Hartmanis and R. E. Stearns, "On the
computational complexity of algorithms", Transactions of the American Mathematical Society
117 (1965), 285-306. -/
public theorem time_hierarchy :
    ∃ L : Set (List Bool), L ∈ Cslib.Turing.MultiTapeTM.DTIME (fun n => n ^ 2) ∧
      L ∉ Cslib.Turing.MultiTapeTM.DTIME (fun n => n) := by
  apply separates_of_engine
  intro a d k c ht
  let m := a + d + 1
  -- First choose the width to amortize full-tape scans, then pad past the fixed table cost.
  let rho := rate k m
  let b := m * (rho + 1) + 9
  let tab := table b c
  let lim := lims b c
  let ini := (pack (init k [])).drop 1
  let base := (input tab lim ini []).length
  let u := base + overhead b c + 6
  let n := b * u
  let pad := List.replicate (n - base) false
  let w := input tab lim ini pad
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hub : base ≤ u := by dsimp [u]; omega
  have hun : u ≤ n := by
    change u ≤ b * u
    exact le_trans (by simp : u ≤ 1 * u) (Nat.mul_le_mul_right _ (show 1 ≤ b by dsimp [b]; omega))
  have hn : w.length = n := by
    have h₀ : w.length = base + pad.length := by simp [w, base, input, Nat.add_assoc]
    rw [h₀, List.length_replicate]; omega
  have e : (m * u) * b = m * n := by dsimp [n]; ring
  have hT : a * n + d ≤ m * n := by
    have hd : d ≤ d * n := by simpa using Nat.mul_le_mul_left d (show 1 ≤ n by omega)
    dsimp [m]; nlinarith
  have bound : c.toTM.RunsInTime w (a * n + d) := hn ▸ ht w
  have last : (run c w (0 + (m * u) * b)).q = none := by
    rw [Nat.zero_add, e]; exact run_halts _ _ _ (bound.mono hT)
  have total : 0 + (m * u) * b ≤ m * w.length := by rw [hn, Nat.zero_add, e]
  obtain ⟨D, r, hd, ha⟩ := blocks c b m w pad (a * n + d) bound (m * u) 0 [] (by simp [run,
    init]) last total
  have hload := engine.load tab lim ini pad
  change Run engine.code (3 * w.length + tab.length + lim.length + ini.length + 6) _ _ at hload
  have agree : delimit w ++ ini = pack (run c w 0) := (tail_init w).symm
  rw [agree] at hload
  have composed := (hload.le le_rfl).trans r
  refine ⟨w, D, composed.mono ?_, hd, by rwa [hn]⟩
  have hbase : tab.length + lim.length + ini.length ≤ base := by
    simp [base, input, length_delimit]; omega
  have hinit : 3 * n + tab.length + lim.length + ini.length + 6 ≤ 5 * n := by
    dsimp [u] at hun; omega
  have hcost : overhead b c ≤ n := by dsimp [u] at hun; omega
  rw [hn]
  change 3 * n + tab.length + lim.length + ini.length + 6 + m * u * (rho * n + overhead b c) ≤ n ^ 2
  calc
    _ ≤ 5 * n + m * u * ((rho + 1) * n) :=
      Nat.add_le_add hinit (Nat.mul_le_mul_left _ (by rw [Nat.add_mul, one_mul]; omega))
    _ ≤ 5 * u * n + m * u * ((rho + 1) * n) := by gcongr; omega
    _ = (5 + m * (rho + 1)) * u * n := by ring
    _ ≤ b * u * n := by gcongr; dsimp [b]; omega
    _ = n ^ 2 := by rw [← show n = b * u from rfl, pow_two]

end MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy
