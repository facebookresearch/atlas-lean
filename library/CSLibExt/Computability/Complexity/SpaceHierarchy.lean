/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
import CSLibExt.Computability.Languages.Finite
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Machines.Turing.MultiTape.CodeCompleteness
import CSLibExt.Computability.Machines.Turing.Universal.Clocked
import CSLibExt.Computability.Machines.Turing.Universal.DiagonalDecider
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.TM2MultiTapeFinite
import MathlibExt.Computability.TuringMachine.StackEmbedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.DeriveFintype
import MathlibExt.Computability.TuringMachine.BitOps
import MathlibExt.Computability.TuringMachine.Recursive.BitsVal
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.IndexedLookup
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.BoundedBinaryCursor
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-!
# Deterministic space hierarchy

For deterministic multitape machines with a Boolean work alphabet, some binary language is decidable
in quadratic space but not in linear space.

## References

* [R. E. Stearns, J. Hartmanis, and P. M. Lewis II, *Hierarchies of memory limited computations*
  (Theorem 6)][stearnsHartmanisLewis1965].
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.SpaceHierarchy

open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_lt)

-- A single transition-table query for an arbitrary number of simulated tapes.
namespace Lookup
open Cslib.Turing Cslib.Turing.Universal.Clocked MetaMathlibExt.TM2Program

private abbrev Heads (k : ℕ) :=
  Option Bool × (Fin k → Option Bool)

private def symBits (s : Option Bool) : List Bool :=
  [s.isSome, s.getD false]

private def keyBits {k : ℕ} (h : Heads k) :=
  ((h.1 :: List.ofFn h.2).flatMap symBits).reverse ++ [true]

private def rank {k : ℕ} (h : Heads k) :=
  Computability.decodeNat (keyBits h)

private theorem binary_rank {k : ℕ} (h : Heads k) :
    Computability.encodeNat (rank h) = keyBits h := by
  rw [rank, ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  simp [Cslib.Complexity.FramedCNF.normalizeNat, keyBits]

private theorem symList_injective :
    Function.Injective (fun xs : List (Option Bool) => xs.flatMap symBits) := by
  intro xs
  induction xs with
  | nil =>
    rintro (_ | ⟨y, ys⟩) he
    · rfl
    · simp [symBits] at he
  | cons x xs ih =>
    rintro (_ | ⟨y, ys⟩) he
    · simp [symBits] at he
    · simp only [List.flatMap_cons, symBits, List.cons_append, List.nil_append,
        List.cons.injEq] at he
      obtain ⟨h₁, h₂, ht⟩ := he
      have hxy : x = y := by cases x <;> cases y <;> simp_all
      exact congrArg₂ List.cons hxy (ih ht)

private theorem rank_injective {k : ℕ} : Function.Injective (@rank k) := by
  intro a b he
  have hk := congrArg Computability.encodeNat he
  rw [binary_rank, binary_rank] at hk
  simp only [keyBits, List.append_cancel_right_eq, List.reverse_inj] at hk
  have ha := symList_injective hk
  exact Prod.ext (List.cons.inj ha).1 (List.ofFn_inj.mp (List.cons.inj ha).2)

private def alphabetSize (k : ℕ) :=
  (Finset.univ : Finset (Heads k)).sup rank + 1
private theorem encode_lt_size {k : ℕ} (h : Heads k) : rank h < alphabetSize k :=
  Nat.lt_succ_of_le (Finset.le_sup (f := rank) (Finset.mem_univ h))

private noncomputable def recover (k n : ℕ) : Option (Heads k) := by
  classical exact if h : ∃ v : Heads k, rank v = n then some h.choose else none

private theorem recover_rank {k : ℕ} (h : Heads k) : recover k (rank h) = some h := by
  classical
  have hex : ∃ v : Heads k, rank v = rank h := ⟨h, rfl⟩
  simp only [recover, dite_eq_left hex, Option.some.injEq]
  exact rank_injective hex.choose_spec

-- A synthetic single-tape write lets the existing lookup routine return a whole multitape action.
private noncomputable def lookupCode {k : ℕ} (c : MultiTapeTM.Code k) : Universal.Code :=
  ⟨List.ofFn fun q : Fin c.stateBound =>
      List.ofFn fun j : Fin (alphabetSize k) =>
        (recover k j.val).map fun h => (0, Encodable.encode (c.act q.val h.1 h.2) + 2)⟩

private theorem lookupCode_entry {k : ℕ} (c : MultiTapeTM.Code k) (q : Fin c.stateBound)
    (h : Heads k) :
    (lookupCode c).lookup q.val (Lookup.rank h) =
      some (0, Encodable.encode (c.act q.val h.1 h.2) + 2) := by
  simp only [lookupCode, Universal.Code.lookup, List.getElem?_ofFn, q.isLt, encode_lt_size h,
    ↓reduceDIte, Option.bind_some, recover_rank, Option.map_some, Option.join_some]

private def query (q a : ℕ) : Universal.Code.Cfg :=
  ⟨q, [], a, []⟩

private noncomputable def tableBudget {k : ℕ} (c : MultiTapeTM.Code k) :=
  10 * (codeCells (lookupCode c)).length + c.stateBound + alphabetSize k + 10

-- No unary time fuel: this segment ends at `fin`, before the clock operation.
private theorem lookup_run {k : ℕ} (c : MultiTapeTM.Code k) (q : Fin c.stateBound)
    (h : Heads k) (v : Bool) :
    ∃ v',
      RunLe prog (tableBudget c)
        ⟨some .sc0, v, stk (lookupCode c) 0 (query q (Lookup.rank h)) 0 0⟩
        ⟨some .fin, v',
          stk (lookupCode c) 0 (query 0 (Encodable.encode (c.act q h.1 h.2))) 0 0⟩ := by
  have hs :
    (lookupCode c).step (query q (Lookup.rank h)) =
      some (query 0 (Encodable.encode (c.act q h.1 h.2))) :=
    by simp [Universal.Code.step, query, lookupCode_entry, Universal.Code.Cfg.act]
  obtain ⟨v', hr⟩ := step_run_of_step_eq_some hs 0 v
  refine ⟨v', hr.mono ?_⟩
  have := encode_lt_size h
  have := q.isLt
  simp [stepTime, tableBudget, query]
  omega
end Lookup

-- Reading and updating all work-tape records with finite control.
namespace UpdateRow
open Turing MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding Function

private abbrev Cell :=
  Bool × Option Bool
private abbrev Edit :=
  Option (Option Bool) × SignType
private def bits (c : Cell) :=
  [c.1, c.2.isSome, c.2.getD false]
private def framed (row : List Cell) :=
  delimit (row.flatMap bits)
private def wire (c : Cell) :=
  [true, c.1, true, c.2.isSome, true, c.2.getD false]
private theorem framed_cons (c : Cell) (cs : List Cell) :
    framed (c :: cs) = wire c ++ framed cs :=
  rfl
private theorem framed_size (cs : List Cell) : (framed cs).length = 6 * cs.length + 1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [framed_cons, wire, ih]; omega

private def row (left : List (Option Bool)) (atHead : Option Bool)
    (right : List (Option Bool)) :=
  left.map (false, ·) ++ (true, atHead) :: right.map (false, ·)

-- A single cell of delay is enough to move the marker to the left without random access.
private inductive Scan
  | before (prev : Option (Option Bool))
  | afterHead (markNext : Bool)
  | bad
  deriving DecidableEq, Fintype

private def visit (a : Edit) : Scan → Cell → Scan × List Cell
  | .bad, _ => (.bad, [])
  | .afterHead _, (true, _) => (.bad, [])
  | .afterHead flag, (false, s) => (.afterHead false, [(flag, s)])
  | .before p, (false, s) => (.before (some s), p.toList.map (false, ·))
  | .before p, (true, s) =>
    if p.isNone && a.2 == .neg then (.bad, [])
    else
      (.afterHead (a.2 == .pos),
        p.toList.map (a.2 == .neg, ·) ++ [(a.2 == .zero, a.1.getD s)])

private def finish : Scan → Bool
  | .afterHead false => true
  | _ => false

private def sweep (a : Edit) (q : Scan) : List Cell → Bool × List Cell
  | [] => (finish q, [])
  | c :: cs =>
    let (q', out) := visit a q c
    let (ok, tail) := sweep a q' cs
    (ok, out ++ tail)

private theorem sweep_suffix (a : Edit) (rs : List (Option Bool)) :
    sweep a (.afterHead false) (rs.map (false, ·)) = (true, rs.map (false, ·)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [sweep, visit, ih]

private theorem sweep_prefix (a : Edit) (p : Option (Option Bool)) (ls : List (Option Bool))
    (last : Option Bool) (rest : List Cell) :
    sweep a (.before p) ((ls ++ [last]).map (false, ·) ++ rest) =
      let r := sweep a (.before (some last)) rest
      (r.1, (p.toList ++ ls).map (false, ·) ++ r.2) := by
  induction ls generalizing p with
  | nil => simp [sweep, visit]
  | cons l ls ih =>
    simp only [List.cons_append, List.map_cons, sweep, visit]
    rw [ih]
    simp [List.append_assoc]

private theorem sweep_bad (a : Edit) (cs : List Cell) : sweep a .bad cs = (false, []) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [sweep, visit, ih]

private def updatedRow (a : Edit) (ls : List (Option Bool)) (s : Option Bool)
    (rs : List (Option Bool)) : Option (List Cell) :=
  match a.2 with
  | .zero => some (row ls (a.1.getD s) rs)
  | .pos =>
    match rs with
    | [] => none
    | h :: t => some (row (ls ++ [a.1.getD s]) h t)
  | .neg => ls.getLast?.map fun l => row ls.dropLast l (a.1.getD s :: rs)

private def accepted (v : Bool × List Cell) :=
  if v.1 then some v.2 else none

private theorem sweep_row (a : Edit) (ls : List (Option Bool)) (s : Option Bool)
    (rs : List (Option Bool)) :
    accepted (sweep a (.before none) (row ls s rs)) = updatedRow a ls s rs := by
  rcases a with ⟨w, d⟩
  cases ls using List.reverseRecOn with
  | nil =>
    cases d <;> cases rs <;>
      simp [row, updatedRow, sweep_bad, sweep, visit, finish, accepted, sweep_suffix]
    rfl
  | append_singleton pre x =>
    unfold row
    rw [sweep_prefix]
    cases d <;> cases rs <;>
        simp [row, updatedRow, sweep, visit, finish, accepted, sweep_suffix,
          List.append_assoc] <;>
      rfl

-- One binary TM2 statement reads an entire fixed-size cell. Both the edit and the one-cell
-- lookbehind are finite control; the input after the frame remains untouched.
private inductive RowLab
  | scan (a : Edit) (s : Scan)
  | done (ok : Bool)
  deriving DecidableEq, Fintype

private abbrev Cmd :=
  TM2.Stmt (fun _ : Fin 2 => Bool) RowLab Bool
private def jump (l : RowLab) : Cmd :=
  .load (fun _ => false) (.goto (fun _ => l))
private def rd (yes no : Cmd) : Cmd :=
  .pop 0 (fun _ o => o.getD false) (.branch id yes no)
private def nextBit (f : Bool → Cmd) : Cmd :=
  rd (f true) (f false)
private def puts : List Bool → Cmd → Cmd
  | [], k => k
  | b :: bs, k => .push 1 (fun _ => b) (puts bs k)

private def rowProg : RowLab → Cmd
  | .done _ => .halt
  | .scan a q =>
    let bad := jump (.done false)
    rd
      (nextBit fun flag =>
        rd
          (nextBit fun present =>
            rd
              (nextBit fun value =>
                let r := visit a q (flag, if present then some value else none)
                puts (r.2.flatMap wire) (jump (.scan a r.1)))
              bad)
          bad)
      (puts [false] (jump (.done (finish q))))

private def pairStacks (input output : List Bool) (i : Fin 2) :=
  if i = 0 then input else output

private theorem setIn (x y w : List Bool) : update (pairStacks x y) 0 w = pairStacks w y := by
  funext i
  fin_cases i <;> rfl

private theorem setOut (x y w : List Bool) : update (pairStacks x y) 1 w = pairStacks x w := by
  funext i
  fin_cases i <;> rfl

private theorem put_aux (bs : List Bool) (k : Cmd) (x y : List Bool) (v : Bool) :
    TM2.stepAux (puts bs k) v (pairStacks x y) =
      TM2.stepAux k v (pairStacks x (bs.reverse ++ y)) := by
  induction bs generalizing y with
  | nil => rfl
  | cons b bs ih => simp [puts, setOut, ih, List.append_assoc, pairStacks]

private theorem read_aux (b : Bool) (yes no : Cmd) (x y : List Bool) (v : Bool) :
    TM2.stepAux (rd yes no) v (pairStacks (b :: x) y) =
      TM2.stepAux (if b then yes else no) b (pairStacks x y) :=
  by cases b <;> simp [rd, TM2.stepAux, setIn, pairStacks]

private theorem readBit_aux (b : Bool) (f : Bool → Cmd) (x y : List Bool) (v : Bool) :
    TM2.stepAux (nextBit f) v (pairStacks (b :: x) y) =
      TM2.stepAux (f b) b (pairStacks x y) :=
  by cases b <;> simp [nextBit, read_aux]

private theorem visit_step (a : Edit) (q : Scan) (c : Cell) (x y : List Bool) (v : Bool) :
    Run rowProg 1 ⟨some (.scan a q), v, pairStacks (wire c ++ x) y⟩
      ⟨some (.scan a (visit a q c).1), false,
        pairStacks x (((visit a q c).2.flatMap wire).reverse ++ y)⟩ := by
  apply Run.single
  rcases c with ⟨flag, s⟩
  cases s <;> simp [rowProg, wire, read_aux, readBit_aux, put_aux, jump]

private theorem scanned (a : Edit) (q : Scan) (cs : List Cell) (x y : List Bool) (v : Bool) :
    Run rowProg (cs.length + 1) ⟨some (.scan a q), v, pairStacks (framed cs ++ x) y⟩
      ⟨some (.done (sweep a q cs).1), false,
        pairStacks x ((framed (sweep a q cs).2).reverse ++ y)⟩ := by
  induction cs generalizing q y v with
  | nil =>
    apply Run.single
    change TM2.stepAux (rowProg (.scan a q)) v (pairStacks (false :: x) y) = _
    simp [rowProg, read_aux, put_aux, jump, sweep, framed, delimit]
  | cons c cs ih =>
    have h :=
      (visit_step a q c (framed cs ++ x) y v).trans
        (ih (visit a q c).1 (((visit a q c).2.flatMap wire).reverse ++ y) false)
    have hf (u z : List Cell) : framed (u ++ z) = u.flatMap wire ++ framed z := by
      induction u with
      | nil => rfl
      | cons d u ih => simp [framed_cons, ih, List.append_assoc]
    simpa only [framed_cons, List.append_assoc, sweep, hf, List.reverse_append,
      List.length_cons, Nat.add_comm 1] using h

open MetaMathlibExt.TM2Embedding

private inductive BatchLab
  | select
  | run (l : RowLab)
  | done (ok : Bool)
  deriving DecidableEq, Fintype

private abbrev BatchCmd :=
  TM2.Stmt (fun _ : Fin 3 => Bool) BatchLab Bool
private def rowSlots : SEmb (fun _ : Fin 2 => Bool) (fun _ : Fin 3 => Bool) :=
  ⟨Fin.castSucc, Fin.castSucc_injective _, fun _ => Equiv.refl _⟩
private def getCmdBit (f : Bool → BatchCmd) : BatchCmd :=
  .pop 2 (fun _ o => o.getD false) (.branch id (f true) (f false))
private def enter (l : BatchLab) : BatchCmd :=
  .load (fun _ => false) (.goto fun _ => l)
private def writeCode (w : Option (Option Bool)) : Bool × Bool :=
  match w with
  | none => (false, false)
  | some none => (false, true)
  | some (some b) => (true, b)
private def dirCode (d : SignType) : Bool × Bool :=
  match d with
  | .neg => (false, false)
  | .zero => (false, true)
  | .pos => (true, false)
private def cmdWord (a : Edit) : List Bool :=
  [true, (writeCode a.1).1, (writeCode a.1).2, (dirCode a.2).1, (dirCode a.2).2]

private def batch : BatchLab → BatchCmd
  | .done _ => .halt
  | .run (.done ok) => enter (if ok then .select else .done false)
  | .run l@(.scan ..) => mapS rowSlots BatchLab.run (rowProg l)
  | .select =>
    getCmdBit fun more =>
      if !more then enter (.done true)
      else
        getCmdBit fun b =>
          getCmdBit fun c =>
            getCmdBit fun d =>
              getCmdBit fun e =>
                let w := if b then some (some c) else if c then some none else none
                let m := if d then SignType.pos else if e then SignType.zero else SignType.neg
                enter (.run (.scan (w, m) (.before none)))

private def bs3 (x y ins : List Bool) (i : Fin 3) :=
  if i = 0 then x else if i = 1 then y else ins
private theorem bs3_update (x y ins ins' : List Bool) :
    update (bs3 x y ins) 2 ins' = bs3 x y ins' := by funext i; fin_cases i <;> rfl

private theorem getCmdBit_step (b : Bool) (f : Bool → BatchCmd) (v : Bool)
    (x y ins : List Bool) :
    TM2.stepAux (getCmdBit f) v (bs3 x y (b :: ins)) = TM2.stepAux (f b) b (bs3 x y ins) := by
  cases b <;> simp [getCmdBit, bs3_update, bs3]

private theorem load_edit (a : Edit) (x y ins : List Bool) (v : Bool) :
    Run batch 1 ⟨some .select, v, bs3 x y (cmdWord a ++ ins)⟩
      ⟨some (.run (.scan a (.before none))), false, bs3 x y ins⟩ := by
  apply Run.single
  rcases a with ⟨_ | (_ | b), d⟩ <;> cases d <;>
    simp [batch, cmdWord, dirCode, writeCode, getCmdBit_step, enter]

private theorem batch_scan (a : Edit) (cs : List Cell) (x y ins : List Bool) :
    RunLe batch (cs.length + 1)
      ⟨some (.run (.scan a (.before none))), false, bs3 (framed cs ++ x) y ins⟩
      ⟨some (.run (.done (sweep a (.before none) cs).1)), false,
        bs3 x ((framed (sweep a (.before none) cs).2).reverse ++ y) ins⟩ := by
  have he : Embeds rowSlots BatchLab.run rowProg batch := by
    intro l
    cases l
    · exact Or.inl rfl
    · exact Or.inr rfl
  have ha : Agree rowSlots (pairStacks (framed cs ++ x) y) (bs3 (framed cs ++ x) y ins) := by
    intro i
    fin_cases i <;> simp [rowSlots, pairStacks, bs3]
  obtain ⟨S, h, hs, hf⟩ :=
    runLe_embed BatchLab.run he ((scanned a (.before none) cs x y false).le le_rfl) ha
  convert h using 2
  funext i
  fin_cases i
  · simpa [rowSlots, pairStacks, bs3] using (hs 0).symm
  · simpa [rowSlots, pairStacks, bs3] using (hs 1).symm
  · exact (hf 2 (by intro i; fin_cases i <;> decide)).symm

private abbrev Job :=
  Edit × List Cell
private def allRows (jobs : List Job) :=
  jobs.flatMap fun j => framed j.2
private def allOps (jobs : List Job) :=
  jobs.flatMap fun j => cmdWord j.1
private def budget (jobs : List Job) :=
  (jobs.map (fun j => j.2.length + 3)).sum + 1

private def batchEnd (xs ins : List Bool) :
    List Job → List Bool → TM2.Cfg (fun _ : Fin 3 => Bool) BatchLab Bool
  | [], acc => ⟨some (.done true), false, bs3 xs acc ins⟩
  | (a, row) :: jobs, acc =>
    let r := sweep a (.before none) row
    let acc' := (framed r.2).reverse ++ acc
    if r.1 then batchEnd xs ins jobs acc'
    else
      ⟨some (.done false), false, bs3 (allRows jobs ++ xs) acc' (allOps jobs ++ false :: ins)⟩

private theorem batch_run (jobs : List Job) (xs acc ins : List Bool) (v : Bool) :
    RunLe batch (budget jobs)
      ⟨some .select, v, bs3 (allRows jobs ++ xs) acc (allOps jobs ++ false :: ins)⟩
      (batchEnd xs ins jobs acc) := by
  induction jobs generalizing acc v with
  | nil =>
    apply Run.le (n := 1) _ le_rfl
    apply Run.single
    simp [batch, allOps, allRows, getCmdBit_step, enter, batchEnd]
  | cons j js ih =>
    rcases j with ⟨a, row⟩
    let r := sweep a (.before none) row
    let X := allRows js ++ xs
    let I := allOps js ++ false :: ins
    let Y := (framed r.2).reverse ++ acc
    have one := (load_edit a (framed row ++ X) acc I v).le le_rfl
    have two := batch_scan a row X acc I
    have three :
      Run batch 1 ⟨some (.run (.done r.1)), false, bs3 X Y I⟩
        ⟨some (if r.1 then .select else .done false), false, bs3 X Y I⟩ := by
      apply Run.single
      rfl
    have seq := (one.trans two).trans (three.le le_rfl)
    simp only [allRows, allOps, List.flatMap_cons, List.append_assoc]
    cases h : r.1
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at seq
      change RunLe _ _ _ (if r.1 then batchEnd xs ins js Y else _)
      rw [h]
      exact seq.mono (by simp [budget]; omega)
    · simp only [h, ↓reduceIte] at seq
      change RunLe _ _ _ (if r.1 then batchEnd xs ins js Y else _)
      rw [h]
      exact (seq.trans (ih Y false)).mono (by simp [budget]; omega)
end UpdateRow

-- A fixed-width, little-endian step counter.
namespace BinaryClock
open Turing MetaMathlibExt.TM2Program Function

private inductive Tick
  | carry
  | back
  | resumed
  | overflow
  deriving DecidableEq

private instance tickFintype : Fintype Tick :=
  Fintype.ofList [.carry, .back, .resumed, .overflow] (by intro i; cases i <;> decide)

private def tickProg : Tick → TM2.Stmt (fun _ : Fin 2 => Bool) Tick Bool
  | .carry =>
    .peek 0 (fun _ o => o.isSome) <|
      .branch id
        (.pop 0 (fun _ o => o.getD false) <|
          .branch id (.push 1 (fun _ => false) (.goto fun _ => .carry))
            (.push 0 (fun _ => true) (.goto fun _ => .back)))
        (.goto fun _ => .overflow)
  | .back =>
    .pop 1 (fun _ o => o.isSome) <|
      .branch id (.push 0 (fun _ => false) (.goto fun _ => .back)) (.goto fun _ => .resumed)
  | .resumed | .overflow => .halt

private def regs (word tmp : List Bool) (i : Fin 2) :=
  if i = 0 then word else tmp

private theorem writeReg (word tmp new : List Bool) :
    update (regs word tmp) 0 new = regs new tmp := by
  funext i
  by_cases h : i = 0 <;> simp [regs, h, Function.update_of_ne]

private theorem writeTmp (word tmp new : List Bool) :
    update (regs word tmp) 1 new = regs word new := by
  funext i
  fin_cases i <;> simp [regs]

private theorem regs_zero (w s : List Bool) : regs w s 0 = w :=
  rfl
private theorem regs_one (w s : List Bool) : regs w s 1 = s :=
  rfl
attribute [local simp] regs_zero regs_one writeReg writeTmp

private def bump : List Bool → Option (List Bool)
  | [] => none
  | false :: bs => some (true :: bs)
  | true :: bs => (bump bs).map (false :: ·)

private def tickEnd (p : ℕ) (bs : List Bool) : TM2.Cfg (fun _ : Fin 2 => Bool) Tick Bool :=
  match bump bs with
  | none => ⟨some .overflow, false, regs [] (List.replicate (p + bs.length) false)⟩
  | some cs => ⟨some .resumed, false, regs (List.replicate p false ++ cs) []⟩

private theorem back_run (p : ℕ) (word : List Bool) (v : Bool) :
    Run tickProg (p + 1) ⟨some .back, v, regs word (List.replicate p false)⟩
      ⟨some .resumed, false, regs (List.replicate p false ++ word) []⟩ := by
  induction p generalizing word v with
  | zero =>
    apply Run.single
    simp [tickProg, TM2.stepAux]
  | succ p ih =>
    have h :
      Run tickProg 1 ⟨some .back, v, regs word (List.replicate (p + 1) false)⟩
        ⟨some .back, true, regs (false :: word) (List.replicate p false)⟩ := by
      apply Run.single
      simp [tickProg, TM2.stepAux, List.replicate_succ]
    have hr := h.trans (ih (false :: word) true)
    rw [show List.replicate (p + 1) false ++ word = List.replicate p false ++ false :: word by
        rw [List.replicate_add]; simp]
    exact hr.of_eq (by omega)

private theorem carry_run (bs : List Bool) (p : ℕ) (v : Bool) :
    RunLe tickProg (2 * bs.length + p + 2) ⟨some .carry, v, regs bs (List.replicate p false)⟩
      (tickEnd p bs) := by
  induction bs generalizing p v with
  | nil => exact (Run.single (by simp [tickProg, TM2.stepAux, tickEnd, bump])).le (by simp)
  | cons b bs ih =>
    cases b with
    |
      false =>
      have h :
        Run tickProg 1 ⟨some .carry, v, regs (false :: bs) (List.replicate p false)⟩
          ⟨some .back, false, regs (true :: bs) (List.replicate p false)⟩ := by
        apply Run.single
        simp [tickProg, TM2.stepAux]
      exact (h.trans (back_run p (true :: bs) false)).le (by simp; omega)
    |
      true =>
      have h :
        Run tickProg 1 ⟨some .carry, v, regs (true :: bs) (List.replicate p false)⟩
          ⟨some .carry, true, regs bs (List.replicate (p + 1) false)⟩ := by
        apply Run.single
        simp [tickProg, TM2.stepAux, List.replicate_succ]
      have he : tickEnd p (true :: bs) = tickEnd (p + 1) bs := by
        cases hb : bump bs <;>
          simp [tickEnd, bump, hb, List.replicate_add, Nat.add_assoc, Nat.add_comm 1]
      rw [he]
      exact ((h.le le_rfl).trans (ih (p + 1) true)).mono (by simp; omega)

private theorem bump_spec (bs : List Bool) :
    match bump bs with
    | none => bitsVal bs + 1 = 2 ^ bs.length
    | some cs =>
      cs.length = bs.length ∧
        bitsVal cs = bitsVal bs + 1 ∧ bitsVal cs < 2 ^ bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      have ub := bitsVal_lt bs
      simp [bump, pow_succ]
      omega
    | true => cases hb : bump bs <;> simp [bump, hb, pow_succ] at ih ⊢ <;> omega
private theorem remaining_decreases {word word' : List Bool} (h : bump word = some word') :
    2 ^ word'.length - bitsVal word' < 2 ^ word.length - bitsVal word := by
  have he := bump_spec word
  rw [h] at he
  obtain ⟨hlen, hval, hbelow⟩ := he
  rw [hlen]
  omega
end BinaryClock

-- Joined controller.
open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Turing.Universal Cslib.Complexity.PolynomialEncoding

open Cslib.Complexity

private inductive Slot
  | ck (j : Diag.Check.K)
  | cur (k : Cslib.Complexity.BoundedBinaryCursor.K)
  | rom (k : Clocked.K)
  | book
  | scanBook
  | tmpBook
  | ops
  | rows
  | result
  | word
  | carry
  | raw
  | inputWord
  | stash
  | headerTmp
  | template
  | outer
  | inputLeft
  | atLeft
  | emitted
  | decision
  deriving DecidableEq, Fintype

private inductive Field
  | code
  | actions
  | template
  deriving DecidableEq
private instance fieldType : Fintype Field :=
  Fintype.ofList [.code, .actions, .template] (by intro i; cases i <;> decide)
private def fieldTarget : Field → Slot
  | .code => .rom .C
  | .actions => .book
  | .template => .template

private inductive Label
  | copyRaw
  | dupRaw
  | readField (f : Field)
  | storeField (f : Field)
  | parsed
  | checkCopy
  | validate (j : Diag.Check.Lab)
  | allocClock
  | dupSize
  | clockOuter
  | clockInner
  | clockBack
  | clockReady
  | expandBlock
  | restoreBlock
  | startRows
  | gather (inside seen : Bool)
  | restoreRead
  | makeFuel
  | restoreFuel
  | convertKey (l : BoundedBinaryCursor.Lab)
  | cleanKey
  | lut (l : Clocked.Lab)
  | decode (l : IndexedLookup.Lab)
  | edit (l : UpdateRow.BatchLab)
  | tick (l : BinaryClock.Tick)
  | restore
  | reject
  | boundary
  | moveInput (d : SignType)
  | emit
  | nextOrHalt
  | loadNext
  | collect
  | accept
  | answered
  deriving DecidableEq, Fintype

private abbrev Cmd :=
  TM2.Stmt (fun _ : Slot => Bool) Label Bool
private def romE : SEmb Clocked.Γ (fun _ : Slot => Bool) :=
  ⟨Slot.rom, by intro i j h; cases h; rfl, fun _ => Equiv.refl _⟩
private def indexSlot : IndexedLookup.K → Slot
  | .table => .book
  | .work => .scanBook
  | .cursor => .rom .H
  | .scratch => .tmpBook
  | .output => .ops
private def bookE : SEmb (fun _ : IndexedLookup.K => Bool) (fun _ : Slot => Bool) :=
  ⟨indexSlot, by intro i j; cases i <;> cases j <;> simp [indexSlot], fun _ => Equiv.refl _⟩
private def editSlot : Fin 3 → Slot :=
  ![.rows, .result, .ops]
private def editE : SEmb (fun _ : Fin 3 => Bool) (fun _ : Slot => Bool) :=
  ⟨editSlot, by intro i j; fin_cases i <;> fin_cases j <;> decide, fun _ => Equiv.refl _⟩
private def tickSlot : Fin 2 → Slot :=
  ![.word, .carry]
private def tickE : SEmb (fun _ : Fin 2 => Bool) (fun _ : Slot => Bool) :=
  ⟨tickSlot, by intro i j; fin_cases i <;> fin_cases j <;> decide, fun _ => Equiv.refl _⟩

-- The universal routine exits through the one-bit timeout packet after exactly one table query.
private def nextField : Field → Label
  | .code => .readField .actions
  | .actions => .readField .template
  | .template => .parsed

private def readOp (f : Bool → Cmd) : Cmd :=
  .peek .ops (fun _ o => o.isSome) <|
    .branch id (.pop .ops (fun _ o => o.getD false) (.branch id (f true) (f false)))
      (.goto fun _ => .reject)

private def constJump (l : Label) : Cmd :=
  .load (fun _ => false) (.goto fun _ => l)

private def checkE : SEmb Diag.Check.Γ (fun _ : Slot => Bool) :=
  ⟨Slot.ck, by intro i j h; cases h; rfl, fun _ => Equiv.refl _⟩

private def curSlot : BoundedBinaryCursor.K → Slot
  | .count => .rom .H
  | k => .cur k
private def curE : SEmb (fun _ : BoundedBinaryCursor.K => Bool) (fun _ : Slot => Bool) :=
  ⟨curSlot, by intro i j; cases i <;> cases j <;> simp [curSlot], fun _ => Equiv.refl _⟩
private abbrev keySlot : Slot :=
  .cur BoundedBinaryCursor.keyStack

private def sendBits (dst : Slot) : List Bool → Cmd → Cmd
  | [], k => k
  | b :: bs, k => .push dst (fun _ => b) (sendBits dst bs k)

private def pullBit (src : Slot) (f : Bool → Cmd) : Cmd :=
  .peek src (fun _ o => o.isSome) <|
    .branch id (.pop src (fun _ o => o.getD false) (.branch id (f true) (f false)))
      (constJump .reject)

private def saveBit (f : Bool → Cmd) : Cmd :=
  pullBit .rows fun b => .push .result (fun _ => b) (f b)
private def markedBit (f : Bool → Cmd) : Cmd :=
  saveBit fun tag => if tag then saveBit f else constJump .reject

private def collectInput (s : Option Bool) :=
  sendBits keySlot (true :: Lookup.symBits s) (constJump (.gather false false))

private def gatherCmd (inside seen : Bool) : Cmd :=
  .peek .rows (fun _ o => o.isSome) <|
    .branch id
      (saveBit fun tag =>
        if !tag then constJump (if seen then .gather false false else .reject)
        else
          saveBit fun marker =>
            markedBit fun present =>
              markedBit fun bit =>
                if (!present && bit) || (seen && marker) then constJump .reject
                else
                  let nxt := constJump (.gather true (seen || marker))
                  if marker then sendBits keySlot [present, bit] nxt else nxt)
      (constJump (if inside then .reject else .restoreRead))

private def initToken : Cmd :=
  .peek .template (fun _ o => o.isSome) <|
    .branch id
      (pullBit .template fun hi =>
        pullBit .template fun lo =>
          if hi then
            if lo then constJump .reject else sendBits .result [false] (constJump .clockReady)
          else
            if lo then sendBits .result (UpdateRow.wire (true, none)) (constJump .clockReady)
            else constJump .expandBlock)
      (constJump .startRows)

private def controller : Label → Cmd
  | .copyRaw => moveB .raw .stash some id .copyRaw .dupRaw
  | .dupRaw => splitB .stash .raw .inputWord some id id .dupRaw (.readField .code)
  | .readField f =>
    Cslib.Complexity.FramedCNF.Block.read .raw .headerTmp some id (.readField f)
      (.storeField f) .reject
  | .storeField f => moveB .headerTmp (fieldTarget f) some id (.storeField f) (nextField f)
  | .parsed => moveB (.rom .C) .stash some id .parsed .checkCopy
  | .checkCopy => splitB .stash (.rom .C) (.ck .X) some id id .checkCopy (.validate .dupP)
  | .validate .done =>
    .peek (.ck .O) (fun _ o => o == some true)
      (.branch id (constJump .allocClock) (constJump .reject))
  | .validate l => mapS checkE Label.validate (Diag.Check.prog l)
  | .allocClock => moveB .inputWord .stash some id .allocClock .dupSize
  | .dupSize => splitB .stash .inputWord .outer some id id .dupSize .clockOuter
  | .clockOuter => decr .outer .clockReady .clockInner
  | .clockInner =>
    splitB .inputWord .stash .word some id (fun _ => false) .clockInner .clockBack
  | .clockBack => moveB .stash .inputWord some id .clockBack .clockOuter
  | .clockReady => initToken
  | .expandBlock =>
    .peek .inputWord (fun _ o => o.isSome) <|
      .branch id
        (.pop .inputWord (fun _ o => o.getD false) <|
          .push .stash id <|
            sendBits .result (UpdateRow.wire (false, none)) (constJump .expandBlock))
        (constJump .restoreBlock)
  | .restoreBlock => moveB .stash .inputWord some id .restoreBlock .clockReady
  | .startRows => moveB .result .rows some id .startRows .collect
  | .lut .done =>
    let takeResult :=
      .pop (.rom .O) (fun _ b => b == some false) <|
        .branch id (.goto fun _ => .decode .copy) (.goto fun _ => .reject)
    .peek (.rom .L) (fun _ o => o.isSome) <|
      .branch id (constJump .reject) <|
        .peek (.rom .R) (fun _ o => o.isSome) <|
          .branch id (constJump .reject) <|
            .peek (.rom .Q) (fun _ o => o.isSome) (.branch id (constJump .reject) takeResult)
  | .lut l => mapS romE Label.lut (Clocked.prog l)
  | .decode .good => .goto fun _ => .edit .select
  | .decode .bad => .goto fun _ => .reject
  | .decode l => mapS bookE Label.decode (IndexedLookup.prog l)
  | .edit (.done true) =>
    .peek .rows (fun _ o => o.isSome) (.branch id (constJump .reject) (constJump .restore))
  | .edit (.done false) => .goto fun _ => .reject
  | .edit l => mapS editE Label.edit (UpdateRow.batch l)
  | .restore => moveB .result .rows some id .restore (.tick .carry)
  | .tick .resumed => .goto fun _ => .boundary
  | .tick .overflow => .goto fun _ => .reject
  | .tick l => mapS tickE Label.tick (BinaryClock.tickProg l)
  | .boundary =>
    readOp fun b =>
      readOp fun c => constJump (.moveInput (if b then .pos else if c then .zero else .neg))
  | .moveInput .zero => constJump .emit
  | .moveInput .pos =>
    .peek .atLeft (fun _ o => o.isSome) <|
      .branch id (.pop .atLeft (fun _ _ => false) (constJump .emit))
        (.peek .inputWord (fun _ o => o.isSome) <|
          .branch id
            (.pop .inputWord (fun _ o => o.getD false)
              (.push .inputLeft id (constJump .emit)))
            (constJump .emit))
  | .moveInput .neg =>
    .peek .atLeft (fun _ o => o.isSome) <|
      .branch id (constJump .emit)
        (.peek .inputLeft (fun _ o => o.isSome) <|
          .branch id
            (.pop .inputLeft (fun _ o => o.getD false)
              (.push .inputWord id (constJump .emit)))
            (.push .atLeft (fun _ => true) (constJump .emit)))
  | .emit =>
    readOp fun present =>
      readOp fun bit =>
        if present then
          .peek .emitted (fun _ o => o.isSome) <|
            .branch id (constJump .reject)
              (.push .emitted (fun _ => bit) (constJump .nextOrHalt))
        else constJump .nextOrHalt
  | .nextOrHalt =>
    readOp fun more =>
      if more then constJump .loadNext
      else
        .peek .emitted (fun _ o => o == some false)
          (.branch id (constJump .accept) (constJump .reject))
  | .loadNext =>
    readOp fun more =>
      if more then .push (.rom .Q) (fun _ => true) (constJump .loadNext)
      else constJump .collect
  | .collect =>
    .peek .ops (fun _ o => o.isSome) <|
      .branch id (constJump .reject)
        (.peek .atLeft (fun _ o => o.isSome) <|
          .branch id (collectInput none)
            (.peek .inputWord (fun _ o => o.isSome) <|
              .branch id
                (.peek .inputWord (fun _ o => o.getD false)
                  (.branch id (collectInput (some true)) (collectInput (some false))))
                (collectInput none)))
  | .gather inside seen => gatherCmd inside seen
  | .restoreRead => moveB .result .rows some id .restoreRead .makeFuel
  | .makeFuel => moveB (.rom .C) .stash some id .makeFuel .restoreFuel
  | .restoreFuel =>
    splitB .stash (.rom .C) (.cur .fuel) some id (fun _ => true) .restoreFuel
      (.convertKey .loop)
  | .convertKey (.done true) => constJump .cleanKey
  | .convertKey (.done false) => constJump .reject
  | .convertKey l => mapS curE Label.convertKey (BoundedBinaryCursor.prog l)
  | .cleanKey =>
    .pop keySlot (fun _ o => o.isSome) <|
      .branch id (constJump .cleanKey) (constJump (.lut .sc0))
  | .reject => .push .decision (fun _ => false) (constJump .answered)
  | .accept => .push .decision (fun _ => true) (constJump .answered)
  | .answered => .halt

private theorem check_embeds : Embeds checkE Label.validate Diag.Check.prog controller := by
  intro l
  cases l <;>
    first
    | exact Or.inl rfl
    | exact Or.inr rfl

private theorem rom_embeds : Embeds romE Label.lut Clocked.prog controller := by
  intro l
  cases l <;>
    first
    | exact Or.inl rfl
    | exact Or.inr rfl
private theorem book_embeds : Embeds bookE Label.decode IndexedLookup.prog controller := by
  intro l
  cases l <;>
    first
    | exact Or.inl rfl
    | exact Or.inr rfl
private theorem edit_embeds : Embeds editE Label.edit UpdateRow.batch controller := by
  intro l
  cases l with
  | done b => cases b <;> exact Or.inr rfl
  | select
  | run => exact Or.inl rfl
private theorem tick_embeds : Embeds tickE Label.tick BinaryClock.tickProg controller := by
  intro l
  cases l <;>
    first
    | exact Or.inl rfl
    | exact Or.inr rfl

private def banks (spare : Slot → List Bool) (r : Clocked.K → List Bool)
    (book scan tmp ops rows result word carry : List Bool) : Slot → List Bool
  | .rom k => r k
  | .book => book
  | .scanBook => scan
  | .tmpBook => tmp
  | .ops => ops
  | .rows => rows
  | .result => result
  | .word => word
  | .carry => carry
  | i => spare i

variable (spare : Slot → List Bool)

private def tableRegs (d : Code) (q a : ℕ) :=
  Clocked.stk d 0 (Lookup.query q a) 0 0

private theorem liftRom {b : ℕ} {l l' : Clocked.Lab} {s s' : Clocked.K → List Bool}
    {v v' : Bool} (h : RunLe Clocked.prog b ⟨some l, v, s⟩ ⟨some l', v', s'⟩)
    (book ops rows word : List Bool) :
    RunLe controller b ⟨some (.lut l), v, banks spare s book [] [] ops rows [] word []⟩
      ⟨some (.lut l'), v', banks spare s' book [] [] ops rows [] word []⟩ := by
  apply ClosestValidityTools.embed_to rom_embeds h
  · simp [Agree, romE, banks]
  · simp [Agree, romE, banks]
  · intro i hi
    cases i with
    | rom j => exact (hi j rfl).elim
    | _ => rfl

private theorem romReturn (s : Clocked.K → List Bool) (ho : s .O = []) (hl : s .L = [])
    (hr : s .R = []) (hq : s .Q = []) (book ops rows word : List Bool) (v : Bool) :
    Run controller 1
      ⟨some (.lut .done), v, banks spare (update s .O [false]) book [] [] ops rows [] word []⟩
      ⟨some (.decode .copy), true, banks spare s book [] [] ops rows [] word []⟩ := by
  apply Run.single
  let B := fun r => banks spare r book [] [] ops rows [] word []
  have hstack : update (B (update s .O [false])) (.rom .O) [] = B s := by
    funext i
    cases i with
    | rom j => cases j <;> simp [B, banks, ho]
    | _ => rfl
  change TM2.stepAux (controller (.lut .done)) v (B (update s .O [false])) = _
  have hL : B (update s .O [false]) (.rom .L) = [] := hl
  have hR : B (update s .O [false]) (.rom .R) = [] := hr
  have hQ : B (update s .O [false]) (.rom .Q) = [] := hq
  simp only [controller, TM2.stepAux, hL, hR, hQ, List.head?_nil, Option.isSome_none,
    Bool.cond_false, show B (update s .O [false]) (.rom .O) = [false] by rfl, List.head?_cons,
    beq_self_eq_true, id_eq, Bool.cond_true, List.tail_cons, hstack]
  rfl

private theorem lookupReturn {d : Code} {q key answer fuel : ℕ}
    (book ops rows word : List Bool) {v v' : Bool}
    (hr :
      RunLe Clocked.prog fuel ⟨some .sc0, v, tableRegs d q key⟩
        ⟨some .fin, v', tableRegs d 0 answer⟩) :
    RunLe controller (fuel + 3)
      ⟨some (.lut .sc0), v, banks spare (tableRegs d q key) book [] [] ops rows [] word []⟩
      ⟨some (.decode .copy), true,
        banks spare (tableRegs d 0 answer) book [] [] ops rows [] word []⟩ := by
  let s := tableRegs d 0 answer
  have ht : Run Clocked.prog 1 ⟨some .fin, v', s⟩ ⟨some .tmo, false, s⟩ :=
    decr_run_zero (k := Clocked.K.Ck) rfl v' rfl
  have h2 := Clocked.tmo_run d 0 (Lookup.query 0 answer) false
  have hs := (hr.trans (ht.le le_rfl)).trans (h2.le le_rfl)
  exact
    (liftRom spare hs book ops rows word).trans
      ((romReturn spare s rfl rfl rfl rfl book ops rows word false).le le_rfl)

private theorem joined_lookup {k : ℕ} (c : Cslib.Turing.MultiTapeTM.Code k)
    (q : Fin c.stateBound) (h : Lookup.Heads k) (book ops rows word : List Bool) (v : Bool) :
    let code := Lookup.lookupCode c
    let src := tableRegs code q (Lookup.rank h)
    let dst := tableRegs code 0 (Encodable.encode (c.act q h.1 h.2))
    RunLe controller (Lookup.tableBudget c + 3)
      ⟨some (.lut .sc0), v, banks spare src book [] [] ops rows [] word []⟩
      ⟨some (.decode .copy), true, banks spare dst book [] [] ops rows [] word []⟩ := by
  obtain ⟨v', h1⟩ := Lookup.lookup_run c q h v
  exact
    lookupReturn spare (d := Lookup.lookupCode c) (q := q) (key := Lookup.rank h) (answer :=
      Encodable.encode (c.act q h.1 h.2)) (fuel := Lookup.tableBudget c) book ops rows word h1

private theorem joined_decode (r : Clocked.K → List Bool) (ps : List (List Bool)) (i : ℕ)
    (packet rows word : List Bool) (v : Bool) (hi : ps[i]? = some packet)
    (hh : r .H = List.replicate i true) :
    let book := IndexedLookup.frames ps
    RunLe controller (5 * book.length + i + 5)
      ⟨some (.decode .copy), v, banks spare r book [] [] [] rows [] word []⟩
      ⟨some (.edit .select), false,
        banks spare (update r .H []) book [] [] packet rows [] word []⟩ := by
  let book := IndexedLookup.frames ps
  have h := IndexedLookup.run_frames ps (List.replicate i true) [] v
  simp only [List.length_replicate, hi, IndexedLookup.result, Option.isSome_some,
    IndexedLookup.exit, ↓reduceIte, Option.getD_some, List.append_nil] at h
  let B := banks spare (update r .H []) book [] [] packet rows [] word []
  have hr :
    RunLe controller (5 * book.length + i + 4)
      ⟨some (.decode .copy), v, banks spare r book [] [] [] rows [] word []⟩
      ⟨some (.decode .good), false, B⟩ := by
    apply ClosestValidityTools.embed_to book_embeds h
    · intro j; cases j <;> simp [bookE, indexSlot, banks, IndexedLookup.st, hh, book]
    · intro j; cases j <;> simp [bookE, indexSlot, banks, B, IndexedLookup.st, book]
    · intro j hj
      cases j with
      | rom k =>
        by_cases hk : k = .H
        · subst k; exact (hj .cursor rfl).elim
        · simp [banks, B, hk]
      | ops => exact (hj .output rfl).elim
      | _ => rfl
  exact hr.trans ((Run.single (M := controller) (by rfl)).le (Nat.le_refl 1))

private theorem batchEnd_ok (jobs : List UpdateRow.Job) (ops : List Bool) (acc : List Bool)
    (ok : ∀ j ∈ jobs, (UpdateRow.sweep j.1 (.before none) j.2).1 = true) :
    UpdateRow.batchEnd [] ops jobs acc =
      ⟨some (.done true), false,
        UpdateRow.bs3 []
          ((jobs.flatMap fun j =>
                UpdateRow.framed (UpdateRow.sweep j.1 (.before none) j.2).2).reverse ++
            acc)
          ops⟩ := by
  induction jobs generalizing acc with
  | nil => rfl
  | cons j jobs ih =>
    rcases j with ⟨a, cs⟩
    rw [UpdateRow.batchEnd, ite_eq_left (ok _ List.mem_cons_self),
      ih _ (fun j hj => ok _ (List.mem_cons_of_mem _ hj))]
    simp [List.append_assoc]

private def changed (jobs : List UpdateRow.Job) :=
  jobs.flatMap fun j => UpdateRow.framed (UpdateRow.sweep j.1 (.before none) j.2).2

private theorem joined_rows (jobs : List UpdateRow.Job) (r : Clocked.K → List Bool)
    (book post word : List Bool) (v : Bool)
    (ok : ∀ j ∈ jobs, (UpdateRow.sweep j.1 (.before none) j.2).1 = true) :
    ∃ v',
      RunLe controller (UpdateRow.budget jobs + 1 + ((changed jobs).length + 1))
        ⟨some (.edit .select), v,
          banks spare r book [] [] (UpdateRow.allOps jobs ++ false :: post)
            (UpdateRow.allRows jobs) [] word []⟩
        ⟨some (.tick .carry), v', banks spare r book [] [] post (changed jobs) [] word []⟩ := by
  have h := UpdateRow.batch_run jobs [] [] post v
  rw [batchEnd_ok jobs post [] ok] at h
  simp only [List.append_nil] at h
  let acc := (changed jobs).reverse
  let B := banks spare r book [] [] post [] acc word []
  have hr :
    RunLe controller (UpdateRow.budget jobs)
      ⟨some (.edit .select), v,
        banks spare r book [] [] (UpdateRow.allOps jobs ++ false :: post)
          (UpdateRow.allRows jobs) [] word []⟩
      ⟨some (.edit (.done true)), false, B⟩ := by
    apply ClosestValidityTools.embed_to edit_embeds h
    · intro j; fin_cases j <;> simp [editE, editSlot, banks, UpdateRow.bs3]
    · intro j; fin_cases j <;> simp [editE, editSlot, banks, B, acc, changed, UpdateRow.bs3]
    · intro j hj
      cases j with
      | rows => exact (hj 0 rfl).elim
      | result => exact (hj 1 rfl).elim
      | ops => exact (hj 2 rfl).elim
      | _ => rfl
  have hg :
    Run controller 1 ⟨some (.edit (.done true)), false, B⟩ ⟨some .restore, false, B⟩ :=
    Run.single rfl
  obtain ⟨v', hm⟩ :=
    Cslib.Complexity.ClosestValidityTools.move_run (M := controller) (a := Slot.result) (b :=
      Slot.rows) (self := Label.restore) (next := .tick .carry) rfl (by decide) B false
  have he :
    update (update B .result []) .rows ((B .result).reverse ++ B .rows) =
      banks spare r book [] [] post (changed jobs) [] word [] :=
    by funext j; cases j <;> simp [B, banks, acc]
  rw [he] at hm
  refine ⟨v', ?_⟩
  simpa only [B, banks, acc, List.length_reverse] using (hr.trans (hg.le le_rfl)).trans hm

private theorem joined_tick (r : Clocked.K → List Bool) (book post rows w w' : List Bool)
    (v : Bool) (hw : BinaryClock.bump w = some w') :
    RunLe controller (2 * w.length + 3)
      ⟨some (.tick .carry), v, banks spare r book [] [] post rows [] w []⟩
      ⟨some .boundary, false, banks spare r book [] [] post rows [] w' []⟩ := by
  have h := BinaryClock.carry_run w 0 v
  simp only [BinaryClock.tickEnd, hw, add_zero, List.replicate_zero, List.nil_append] at h
  have hr :
    RunLe controller (2 * w.length + 2)
      ⟨some (.tick .carry), v, banks spare r book [] [] post rows [] w []⟩
      ⟨some (.tick .resumed), false, banks spare r book [] [] post rows [] w' []⟩ := by
    apply ClosestValidityTools.embed_to tick_embeds h
    · intro j; fin_cases j <;> simp [tickE, tickSlot, banks, BinaryClock.regs]
    · intro j; fin_cases j <;> simp [tickE, tickSlot, banks, BinaryClock.regs]
    · intro j hj
      cases j with
      | word => exact (hj 0 rfl).elim
      | _ => rfl
  exact hr.trans ((Run.single (M := controller) (by rfl)).le (Nat.le_refl 1))

private def editOf {k : ℕ} (a : Cslib.Turing.MultiTapeTM.CodeAction k) (j : Fin k) :
    UpdateRow.Edit :=
  ((a.work j).1, Cslib.Turing.MultiTapeTM.decodeMove (a.work j).2)

private def jobsOf {k : ℕ} (a : Cslib.Turing.MultiTapeTM.CodeAction k)
    (rows : Fin k → List UpdateRow.Cell) :=
  List.ofFn fun j => (editOf a j, rows j)

private def metadata {k : ℕ} (a : Cslib.Turing.MultiTapeTM.CodeAction k) : List Bool :=
  let d := UpdateRow.dirCode (Cslib.Turing.MultiTapeTM.decodeMove a.inputMove)
  [d.1, d.2, a.out.isSome, a.out.getD false] ++
    match a.next with
    | none => [false]
    | some q => true :: Clocked.cell q

private def packet {k : ℕ} (a : Cslib.Turing.MultiTapeTM.CodeAction k) : List Bool :=
  (List.ofFn (editOf a)).flatMap UpdateRow.cmdWord ++ false :: metadata a

private theorem packet_jobs {k : ℕ} (a : Cslib.Turing.MultiTapeTM.CodeAction k)
    (rows : Fin k → List UpdateRow.Cell) :
    packet a = UpdateRow.allOps (jobsOf a rows) ++ false :: metadata a := by
  have he : (jobsOf a rows).map Prod.fst = List.ofFn (editOf a) := by
    rw [jobsOf, List.map_ofFn]
    rfl
  rw [packet, ← he, List.flatMap_map]
  rfl

private def actionBound {k : ℕ} (c : Cslib.Turing.MultiTapeTM.Code k) :=
  (Finset.univ : Finset (Fin c.stateBound × Lookup.Heads k)).sup
      (fun p => Encodable.encode (c.act p.1 p.2.1 p.2.2)) +
    1

private def actionBook {k : ℕ} (c : Cslib.Turing.MultiTapeTM.Code k) :=
  List.ofFn fun j : Fin (actionBound c) =>
    ((Encodable.decode (α := Cslib.Turing.MultiTapeTM.CodeAction k) j.val).map packet).getD []

private theorem book_lookup {k : ℕ} (c : Cslib.Turing.MultiTapeTM.Code k)
    (q : Fin c.stateBound) (h : Lookup.Heads k) :
    (actionBook c)[Encodable.encode (c.act q h.1 h.2)]? = some (packet (c.act q h.1 h.2)) := by
  have hi : Encodable.encode (c.act q h.1 h.2) < actionBound c :=
    Nat.lt_succ_of_le
      (Finset.le_sup (f := fun p : Fin c.stateBound × Lookup.Heads k =>
        Encodable.encode (c.act p.1 p.2.1 p.2.2)) (Finset.mem_univ (q, h)))
  simp only [actionBook, List.getElem?_ofFn, hi, ↓reduceDIte, Encodable.encodek,
    Option.map_some, Option.getD_some]

private noncomputable def costPerStep {k : ℕ} (c : Cslib.Turing.MultiTapeTM.Code k)
    (a : Cslib.Turing.MultiTapeTM.CodeAction k) (js : List UpdateRow.Job) (w : List Bool) :=
  Lookup.tableBudget c + 3 +
        (5 * (IndexedLookup.frames (actionBook c)).length + Encodable.encode a + 5) +
      (UpdateRow.budget js + 1 + ((changed js).length + 1)) +
    (2 * w.length + 3)

private theorem joined_step {k : ℕ} (c : Cslib.Turing.MultiTapeTM.Code k)
    (q : Fin c.stateBound) (h : Lookup.Heads k) (rows : Fin k → List UpdateRow.Cell)
    (word word' : List Bool) (v : Bool)
    (ok :
      ∀ j ∈ jobsOf (c.act q h.1 h.2) rows, (UpdateRow.sweep j.1 (.before none) j.2).1 = true)
    (hw : BinaryClock.bump word = some word') :
    let a := c.act q h.1 h.2
    let d := Lookup.lookupCode c
    let book := IndexedLookup.frames (actionBook c)
    let js := jobsOf a rows
    RunLe controller (costPerStep c a js word)
      ⟨some (.lut .sc0), v,
        banks spare (tableRegs d q (Lookup.rank h)) book [] [] [] (UpdateRow.allRows js) []
          word []⟩
      ⟨some .boundary, false,
        banks spare (update (tableRegs d 0 (Encodable.encode a)) .H []) book [] []
          (metadata a) (changed js) [] word' []⟩ := by
  let a := c.act q h.1 h.2
  let js := jobsOf a rows
  let d := Lookup.lookupCode c
  let ps := actionBook c
  let b := IndexedLookup.frames ps
  let r := tableRegs d 0 (Encodable.encode a)
  let r' := update r .H []
  have h1 := joined_lookup spare c q h b [] (UpdateRow.allRows js) word v
  have h2 :=
    joined_decode spare r ps (Encodable.encode a) (packet a) (UpdateRow.allRows js) word true
      (book_lookup c q h) rfl
  rw [packet_jobs a rows] at h2
  obtain ⟨vv, h3⟩ := joined_rows spare js r' b (metadata a) word false ok
  have h4 := joined_tick spare r' b (metadata a) (changed js) word word' vv hw
  exact ((h1.trans h2).trans h3).trans h4

open MetaMathlibExt.BitstringEncoding

-- Raw input and quadratic clock initialization.
private def fieldState (f : Field) (S : Slot → List Bool) (payload tail : List Bool) :=
  update (update S .raw tail) (fieldTarget f) (payload ++ S (fieldTarget f))

private theorem read_field (f : Field) (payload tail : List Bool) (v : Bool)
    (S : Slot → List Bool) (head : S .raw = delimit payload ++ tail)
    (empty : S .headerTmp = []) :
    ∃ v',
      RunLe controller (2 * payload.length + 2) ⟨some (.readField f), v, S⟩
        ⟨some (nextField f), v', fieldState f S payload tail⟩ := by
  have ha : Slot.raw ≠ fieldTarget f := by cases f <;> decide
  have hb : Slot.headerTmp ≠ fieldTarget f := by cases f <;> decide
  obtain ⟨T, hr, ht, ho, hf⟩ :=
    Cslib.Complexity.FramedCNF.Block.run_delimit (M := controller) (a := Slot.raw) (b :=
      Slot.headerTmp) (d := some) (g := id) (self := Label.readField f) (good :=
      Label.storeField f) (bad := Label.reject) rfl (by decide) id (fun _ => rfl) payload tail
      v S (by simpa only [List.map_id] using head)
  have htmp : T .headerTmp = payload.reverse := by
    simpa only [List.map_id, empty, List.append_nil] using ho
  obtain ⟨v', hm⟩ :=
    Cslib.Complexity.ClosestValidityTools.move_run (M := controller) (a := Slot.headerTmp)
      (b := fieldTarget f) (self := Label.storeField f) (next := nextField f) rfl hb T false
  have hT :
    update (update T Slot.headerTmp []) (fieldTarget f)
        ((T .headerTmp).reverse ++ T (fieldTarget f)) =
      fieldState f S payload tail := by
    funext i
    by_cases h1 : i = fieldTarget f
    · subst i
      simp [fieldState, htmp, hf _ ha.symm hb.symm]
    by_cases h2 : i = .raw
    · subst i; simp [fieldState, ha, ht]
    by_cases h3 : i = .headerTmp
    · subst i; simp [fieldState, hb, empty]
    simp [fieldState, h1, h2, h3, hf i h2 h3]
  rw [hT, htmp, List.length_reverse] at hm
  exact ⟨v', ((hr.le le_rfl).trans hm).mono (by omega)⟩

private def rawStacks (x : List Bool) : Slot → List Bool :=
  update (fun _ => []) .raw x
private def initialCopy (x : List Bool) :=
  update (rawStacks x) .inputWord x
private def sampleHeader (c b t pad : List Bool) :=
  delimit c ++ delimit b ++ delimit t ++ pad
private def headerResult (c b t pad : List Bool) :=
  let S := initialCopy (sampleHeader c b t pad)
  let A := fieldState .code S c (delimit b ++ delimit t ++ pad)
  let B := fieldState .actions A b (delimit t ++ pad)
  fieldState .template B t pad

private theorem header_run (c b t pad : List Bool) :
    let x := sampleHeader c b t pad
    ∃ v,
      RunLe controller (4 * x.length + 8) ⟨some .copyRaw, false, rawStacks x⟩
        ⟨some .parsed, v, headerResult c b t pad⟩ := by
  let x := sampleHeader c b t pad
  let S := initialCopy x
  let A := fieldState .code S c (delimit b ++ delimit t ++ pad)
  let B := fieldState .actions A b (delimit t ++ pad)
  have cp :=
    Cslib.Complexity.ClosestValidityTools.copy_run (M := controller) (a := Slot.raw) (b :=
      Slot.inputWord) (t := Slot.stash) (first := Label.copyRaw) (second := Label.dupRaw)
      (next := .readField .code) rfl rfl (by decide) (by decide) (by decide) (rawStacks x)
      false rfl
  have cpr :
    RunLe controller (2 * x.length + 2) ⟨some .copyRaw, false, rawStacks x⟩
      ⟨some (.readField .code), false, S⟩ :=
    by simpa [S, initialCopy, rawStacks] using cp
  obtain ⟨v₁, h₁⟩ :=
    read_field .code c (delimit b ++ delimit t ++ pad) false S
      (by simp [S, initialCopy, rawStacks, x, sampleHeader, List.append_assoc]) rfl
  obtain ⟨v₂, h₂⟩ :=
    read_field .actions b (delimit t ++ pad) v₁ A
      (by simp [A, fieldState, fieldTarget, List.append_assoc]) rfl
  obtain ⟨v₃, h₃⟩ :=
    read_field .template t pad v₂ B (by simp [B, fieldState, fieldTarget]) rfl
  refine ⟨v₃, (((cpr.trans h₁).trans h₂).trans h₃).mono ?_⟩
  simp [x, sampleHeader, length_delimit]
  omega

private def clockState (base : Slot → List Bool) (x outer : List Bool) (zeros : ℕ) :
    Slot → List Bool
  | .inputWord => x
  | .outer => outer
  | .word => List.replicate zeros false
  | .stash => []
  | k => base k

private theorem clock_fill (base : Slot → List Bool) (x outer : List Bool) (z : ℕ)
    (v : Bool) :
    let S := clockState base x outer z
    ∃ v',
      RunLe controller (2 * x.length + 2) ⟨some .clockInner, v, S⟩
        ⟨some .clockOuter, v', clockState base x outer (x.length + z)⟩ := by
  let S := clockState base x outer z
  obtain ⟨T, run, hi, ht, hw, hf⟩ :=
    splitB_run (M := controller) (a := Slot.inputWord) (b := Slot.stash) (c := Slot.word)
      (self := Label.clockInner) (next := Label.clockBack) (d := some) (gb := id) (gc :=
      fun _ => false) rfl (by decide) (by decide) (by decide) id (fun _ => rfl) x [] v S rfl
      (by simp [S, clockState])
  obtain ⟨v', back⟩ :=
    Cslib.Complexity.ClosestValidityTools.move_run (M := controller) (a := Slot.stash) (b :=
      Slot.inputWord) (self := Label.clockBack) (next := Label.clockOuter) rfl (by decide) T
      false
  have htmp : T .stash = x.reverse := by simpa [S, clockState] using ht
  have hres :
    update (update T Slot.stash []) .inputWord ((T .stash).reverse ++ T .inputWord) =
      clockState base x outer (x.length + z) := by
    funext j
    cases j with
    | inputWord
    | stash => simp [clockState, hi, htmp]
    | word =>
      change T .word = List.replicate (x.length + z) false
      rw [hw, List.replicate_add]
      simp only [List.map_const', List.reverse_replicate, S, clockState]
    | _ => exact hf _ (by simp) (by simp) (by simp)
  rw [hres, htmp, List.length_reverse] at back
  exact ⟨v', ((run.le le_rfl).trans back).mono (by omega)⟩

private theorem clock_loop (base : Slot → List Bool) (x outer : List Bool) (z : ℕ)
    (v : Bool) :
    RunLe controller (outer.length * (2 * x.length + 3) + 1)
      ⟨some .clockOuter, v, clockState base x outer z⟩
      ⟨some .clockReady, false, clockState base x [] (outer.length * x.length + z)⟩ := by
  induction outer generalizing z v with
  | nil =>
    simp only [List.length_nil, zero_mul, zero_add]
    apply Run.le (n := 1) _ le_rfl
    apply Run.single
    change
      (⟨some Label.clockReady, false, update (clockState base x [] z) .outer []⟩ :
          TM2.Cfg (fun _ : Slot => Bool) Label Bool) =
        _
    congr 1
    funext i; cases i <;> rfl
  | cons b bs ih =>
    have h :
      Run controller 1 ⟨some .clockOuter, v, clockState base x (b :: bs) z⟩
        ⟨some .clockInner, true, clockState base x bs z⟩ := by
      apply Run.single
      simp only [controller, decr, TM2.stepAux,
        show clockState base x (b :: bs) z .outer = b :: bs from rfl, List.head?_cons,
        Option.isSome_some, Flag.untag_tag, Bool.cond_true, List.tail_cons]
      congr 1
      funext j; cases j <;> rfl
    obtain ⟨w, hr⟩ := clock_fill base x bs z true
    have hs := ((h.le le_rfl).trans hr).trans (ih (x.length + z) w)
    simpa [List.length_cons, Nat.succ_mul, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hs

private theorem clock_initialize (x : List Bool) (S : Slot → List Bool) (v : Bool)
    (hx : S .inputWord = x) (hs : S .stash = []) (ho : S .outer = []) (hw : S .word = []) :
    RunLe controller (2 * x.length + 2 + (x.length * (2 * x.length + 3) + 1))
      ⟨some .allocClock, v, S⟩ ⟨some .clockReady, false, clockState S x [] (x.length ^ 2)⟩ := by
  have h :=
    Cslib.Complexity.ClosestValidityTools.copy_run (M := controller) (a := Slot.inputWord)
      (b := Slot.outer) (t := Slot.stash) (first := Label.allocClock) (second :=
      Label.dupSize) (next := Label.clockOuter) rfl rfl (by decide) (by decide) (by decide) S
      v hs
  rw [hx, ho, List.append_nil] at h
  have he : update S .outer x = clockState S x x 0 := by
    funext j
    cases j <;> simp [clockState, hx, hs, hw]
  rw [he] at h
  simpa only [pow_two, add_zero] using h.trans (clock_loop S x x 0 false)

open Cslib.Complexity.TM2ToMultiTape

private abbrev tapeCount :=
  Fintype.card Slot
private noncomputable def numbering :=
  Fintype.equivFin Slot
private noncomputable def stackE :
    SEmb (fun _ : Slot => Bool) (fun _ : Fin tapeCount => Bool) :=
  ⟨numbering, numbering.injective, fun _ => Equiv.refl _⟩
private noncomputable def numbered (l : Label) :=
  mapS stackE id (controller l)
private noncomputable def placed (s : Slot → List Bool) := fun i => s (numbering.symm i)

private theorem number_run {l l' : Label} {v v' : Bool} {s s' : Slot → List Bool} {b : ℕ}
    (h : RunLe controller b ⟨some l, v, s⟩ ⟨some l', v', s'⟩) :
    RunLe numbered b ⟨some l, v, placed s⟩ ⟨some l', v', placed s'⟩ := by
  apply
    Cslib.Complexity.ClosestValidityTools.embed_to (E := stackE) (φ := id)
      (fun _ => Or.inl rfl) h
  · simp [Agree, stackE, placed]
  · simp [Agree, stackE, placed]
  · exact fun i hi => (hi (numbering.symm i) (numbering.apply_symm_apply i)).elim

private theorem validate_header (c : List Bool) (S : Slot → List Bool) (v : Bool)
    (hc : S (.rom .C) = c) (hs : S .stash = []) (he : ∀ j, S (.ck j) = []) :
    ∃ T,
      RunLe controller (2 * c.length + 2 + 33 * (c.length + 1) ^ 2 + 1) ⟨some .parsed, v, S⟩
          ⟨some (if Diag.chkFrom 0 0 c then .allocClock else .reject), false, T⟩ ∧
        ∀ i, (∀ j, Slot.ck j ≠ i) → T i = S i := by
  let S₁ := update S (.ck .X) c
  have cp :=
    Cslib.Complexity.ClosestValidityTools.copy_run (M := controller) (a := Slot.rom .C) (b :=
      Slot.ck .X) (t := Slot.stash) (first := Label.parsed) (second := Label.checkCopy)
      (next := .validate .dupP) rfl rfl (by decide) (by decide) (by decide) S v hs
  rw [hc, he, List.append_nil] at cp
  obtain ⟨w, s', hr, ho⟩ := Diag.Check.run c
  have ha : Agree checkE (update (fun _ => []) .X c) S₁ := by
    intro j
    cases j <;> simp [S₁, checkE, he]
  obtain ⟨T, run, ht, hf⟩ := runLe_embed Label.validate check_embeds hr ha
  have hv : T (.ck .O) = Diag.Check.answer c := by simpa [checkE, ho] using ht .O
  have done :
    Run controller 1 ⟨some (.validate .done), w, T⟩
      ⟨some (if Diag.chkFrom 0 0 c then .allocClock else .reject), false, T⟩ := by
    apply Run.single
    cases hh : Diag.chkFrom 0 0 c <;> simp [controller, hv, Diag.Check.answer, hh, constJump]
  refine ⟨T, (cp.trans run).trans (done.le le_rfl), ?_⟩
  intro i hi
  exact (hf i hi).trans (update_of_ne (Ne.symm (hi .X)) _ _)

-- Expansion of blank work-tape records and collection of the scanned symbols.
private def buildSlots (S : Slot → List Bool) (x tmp templ acc rows : List Bool) :
    Slot → List Bool
  | .inputWord => x
  | .stash => tmp
  | .template => templ
  | .result => acc
  | .rows => rows
  | z => S z

private theorem sendBits_spec (dst : Slot) (bs : List Bool) (k : Cmd) (v : Bool)
    (S : Slot → List Bool) :
    TM2.stepAux (sendBits dst bs k) v S =
      TM2.stepAux k v (update S dst (bs.reverse ++ S dst)) := by
  induction bs generalizing S with
  | nil => simp [sendBits]
  | cons b bs ih => simp [sendBits, ih, List.append_assoc]

private def blankBlock (n : ℕ) :=
  (List.replicate n (UpdateRow.wire (false, none))).flatten
private theorem block_succ (n : ℕ) :
    blankBlock (n + 1) = UpdateRow.wire (false, none) ++ blankBlock n := by
  simp [blankBlock, List.replicate_succ]

private theorem expand_scan (S : Slot → List Bool) (x tmp templ acc : List Bool) (v : Bool) :
    Run controller (x.length + 1) ⟨some .expandBlock, v, buildSlots S x tmp templ acc []⟩
      ⟨some .restoreBlock, false,
        buildSlots S [] (x.reverse ++ tmp) templ ((blankBlock x.length).reverse ++ acc) []⟩ := by
  induction x generalizing tmp acc v with
  | nil =>
    apply Run.single
    simp [controller, buildSlots, constJump, blankBlock]
  | cons b xs ih =>
    let w := UpdateRow.wire (false, none)
    have h :
      Run controller 1 ⟨some .expandBlock, v, buildSlots S (b :: xs) tmp templ acc []⟩
        ⟨some .expandBlock, false, buildSlots S xs (b :: tmp) templ (w.reverse ++ acc) []⟩ := by
      apply Run.single
      simp only [controller, TM2.stepAux,
        show buildSlots S (b :: xs) tmp templ acc [] .inputWord = b :: xs from rfl,
        List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true, Option.getD_some,
        List.tail_cons, sendBits_spec, constJump]
      congr 1
      funext i; cases i <;> rfl
    have hr := h.trans (ih (b :: tmp) (w.reverse ++ acc) false)
    simpa only [List.length_cons, block_succ, List.reverse_append, List.reverse_cons,
      List.append_assoc, List.cons_append, List.nil_append, Nat.add_comm 1, w] using hr

private theorem expand_unit (S : Slot → List Bool) (x templ acc : List Bool) (v : Bool) :
    ∃ v',
      RunLe controller (2 * x.length + 2)
        ⟨some .expandBlock, v, buildSlots S x [] templ acc []⟩
        ⟨some .clockReady, v',
          buildSlots S x [] templ ((blankBlock x.length).reverse ++ acc) []⟩ := by
  let a := (blankBlock x.length).reverse ++ acc
  let T := buildSlots S [] x.reverse templ a []
  have h₁ := expand_scan S x [] templ acc v
  simp only [List.append_nil] at h₁
  obtain ⟨v', h₂⟩ :=
    Cslib.Complexity.ClosestValidityTools.move_run (M := controller) (a := Slot.stash) (b :=
      Slot.inputWord) (self := Label.restoreBlock) (next := Label.clockReady) rfl (by decide)
      T false
  have he :
    update (update T .stash []) .inputWord ((T .stash).reverse ++ T .inputWord) =
      buildSlots S x [] templ a [] :=
    by funext i; cases i <;> simp [T, buildSlots]
  rw [he] at h₂
  change RunLe _ (x.reverse.length + 1) _ _ at h₂
  rw [List.length_reverse] at h₂
  exact ⟨v', ((h₁.le le_rfl).trans h₂).mono (by omega)⟩

private inductive Directive
  | block
  | head
  | endRow
private def token : Directive → List Bool
  | .block => [false, false]
  | .head => [false, true]
  | .endRow => [true, false]
private def expanded (n : ℕ) : Directive → List Bool
  | .block => blankBlock n
  | .head => UpdateRow.wire (true, none)
  | .endRow => [false]

private theorem template_one (S : Slot → List Bool) (x tail acc : List Bool) (v : Bool)
    (d : Directive) :
    ∃ v',
      RunLe controller (2 * x.length + 3)
        ⟨some .clockReady, v, buildSlots S x [] (token d ++ tail) acc []⟩
        ⟨some .clockReady, v',
          buildSlots S x [] tail ((expanded x.length d).reverse ++ acc) []⟩ := by
  cases d with
  |
    block =>
    have h :
      Run controller 1 ⟨some .clockReady, v, buildSlots S x [] (token .block ++ tail) acc []⟩
        ⟨some .expandBlock, false, buildSlots S x [] tail acc []⟩ := by
      apply Run.single
      change
        (⟨some .expandBlock, false,
              update (update (buildSlots S x [] _ acc []) .template (false :: tail)) .template
                tail⟩ :
            TM2.Cfg (fun _ : Slot => Bool) Label Bool) =
          _
      congr 1; funext i; cases i <;> rfl
    obtain ⟨v', hr⟩ := expand_unit S x tail acc false
    exact ⟨v', ((h.le le_rfl).trans hr).mono (by omega)⟩
  | head
  | endRow =>
    refine ⟨false, Run.le (n := 1) ?_ (by omega)⟩
    apply Run.single
    change (⟨some Label.clockReady, false, _⟩ : TM2.Cfg (fun _ : Slot => Bool) Label Bool) = _
    congr 1
    funext i; cases i <;> rfl

private theorem template_scan (S : Slot → List Bool) (x : List Bool) (ds : List Directive)
    (acc : List Bool) (v : Bool) :
    RunLe controller ((2 * x.length + 3) * ds.length + 1)
      ⟨some .clockReady, v, buildSlots S x [] (ds.flatMap token) acc []⟩
      ⟨some .startRows, false,
        buildSlots S x [] [] ((ds.flatMap (expanded x.length)).reverse ++ acc) []⟩ := by
  induction ds generalizing acc v with
  | nil => exact (Run.single (M := controller) (by rfl)).le (Nat.le_refl 1)
  | cons d ds ih =>
    obtain ⟨v', h⟩ := template_one S x (ds.flatMap token) acc v d
    have hr := h.trans (ih ((expanded x.length d).reverse ++ acc) v')
    simpa [Nat.mul_succ, List.append_assoc, Nat.add_comm (2 * x.length + 3),
      Nat.add_assoc] using hr

private theorem template_ready (S : Slot → List Bool) (x : List Bool) (ds : List Directive)
    (v : Bool) :
    let rows := ds.flatMap (expanded x.length)
    ∃ v',
      RunLe controller ((2 * x.length + 3) * ds.length + 1 + (rows.length + 1))
        ⟨some .clockReady, v, buildSlots S x [] (ds.flatMap token) [] []⟩
        ⟨some .collect, v', buildSlots S x [] [] [] rows⟩ := by
  let rows := ds.flatMap (expanded x.length)
  let A := buildSlots S x [] [] rows.reverse []
  have hs := template_scan S x ds [] v
  simp only [List.append_nil] at hs
  obtain ⟨v', r⟩ :=
    Cslib.Complexity.ClosestValidityTools.move_run (M := controller) (a := Slot.result) (b :=
      Slot.rows) (self := Label.startRows) (next := Label.collect) rfl (by decide) A false
  have he :
    update (update A .result []) .rows ((A .result).reverse ++ A .rows) =
      buildSlots S x [] [] [] rows :=
    by funext i; cases i <;> simp [A, buildSlots]
  rw [he] at r
  refine ⟨v', ?_⟩
  simpa only [A, buildSlots, List.length_reverse] using hs.trans r

private def gs (S : Slot → List Bool) (rs acc key : List Bool) :=
  update (update (update S .rows rs) .result acc) keySlot key

private theorem gs_rows (S rs acc key) : gs S rs acc key .rows = rs := by simp [gs, keySlot]
private theorem gs_res (S rs acc key) : gs S rs acc key .result = acc := by simp [gs, keySlot]
private theorem gs_key (S rs acc key) : gs S rs acc key keySlot = key := by simp [gs]
private theorem set_gs_rows (S rs acc key new) :
    update (gs S rs acc key) .rows new = gs S new acc key := by
  funext j
  by_cases h : j = .rows <;> by_cases h₁ : j = keySlot <;> by_cases h₂ : j = .result <;>
    simp_all [gs]
private theorem set_gs_res (S rs acc key new) :
    update (gs S rs acc key) .result new = gs S rs new key := by
  funext j
  by_cases h : j = .result <;> by_cases h₁ : j = keySlot <;> simp_all [gs]
private theorem set_gs_key (S rs acc key new) :
    update (gs S rs acc key) keySlot new = gs S rs acc new := by simp [gs, update_idem]
attribute [local simp] gs_rows gs_res gs_key set_gs_rows set_gs_res set_gs_key

private theorem read_saved (b : Bool) (f : Bool → Cmd) (v : Bool) (S rs acc key) :
    TM2.stepAux (saveBit f) v (gs S (b :: rs) acc key) =
      TM2.stepAux (f b) b (gs S rs (b :: acc) key) :=
  by cases b <;> simp [saveBit, pullBit]

private theorem read_marked (b : Bool) (f : Bool → Cmd) (v : Bool) (S rs acc key) :
    TM2.stepAux (markedBit f) v (gs S (true :: b :: rs) acc key) =
      TM2.stepAux (f b) b (gs S rs (b :: true :: acc) key) :=
  by simp [markedBit, read_saved]

private theorem gather_cell (S : Slot → List Bool) (c : UpdateRow.Cell) (inside seen v : Bool)
    (rest acc key : List Bool) (ok : seen = false ∨ c.1 = false) :
    Run controller 1 ⟨some (.gather inside seen), v, gs S (UpdateRow.wire c ++ rest) acc key⟩
      ⟨some (.gather true (seen || c.1)), false,
        gs S rest ((UpdateRow.wire c).reverse ++ acc)
          (if c.1 then (Lookup.symBits c.2).reverse ++ key else key)⟩ := by
  apply Run.single
  rcases c with ⟨flag, s⟩
  cases flag <;> cases seen <;> cases s <;>
    simp_all [controller, gatherCmd, read_saved, read_marked, sendBits_spec, constJump,
      UpdateRow.wire, Lookup.symBits]

private theorem gather_plain (S : Slot → List Bool) (ls : List (Option Bool))
    (inside seen v : Bool) (rest acc key : List Bool) :
    let bits := ls.flatMap fun s => UpdateRow.wire (false, s)
    Run controller ls.length ⟨some (.gather inside seen), v, gs S (bits ++ rest) acc key⟩
      ⟨some (.gather (inside || !ls.isEmpty) seen), (ls.isEmpty && v),
        gs S rest (bits.reverse ++ acc) key⟩ := by
  induction ls generalizing inside v acc with
  | nil =>
    simpa using
      Run.zero (M := controller) (⟨some (.gather inside seen), v, gs S rest acc key⟩)
  | cons s ls ih =>
    let tail := ls.flatMap fun a => UpdateRow.wire (false, a)
    let w := UpdateRow.wire (false, s)
    have h := gather_cell S (false, s) inside seen v (tail ++ rest) acc key (.inr rfl)
    simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
    have next := ih true false (w.reverse ++ acc)
    simpa [w, tail, List.append_assoc, Nat.add_comm 1] using h.trans next

private abbrev Parts :=
  List (Option Bool) × Option Bool × List (Option Bool)
private def rowData (p : Parts) :=
  UpdateRow.framed (UpdateRow.row p.1 p.2.1 p.2.2)
private theorem framed_eq (cs : List UpdateRow.Cell) :
    UpdateRow.framed cs = cs.flatMap UpdateRow.wire ++ [false] := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [UpdateRow.framed_cons, ih, List.append_assoc]

private theorem gather_row (S : Slot → List Bool) (ls rs : List (Option Bool))
    (s : Option Bool) (v : Bool) (rest acc key : List Bool) :
    Run controller (ls.length + 1 + rs.length + 1)
      ⟨some (.gather false false), v, gs S (rowData (ls, s, rs) ++ rest) acc key⟩
      ⟨some (.gather false false), false,
        gs S rest ((rowData (ls, s, rs)).reverse ++ acc)
          ((Lookup.symBits s).reverse ++ key)⟩ := by
  let l := ls.flatMap fun a => UpdateRow.wire (false, a)
  let r := rs.flatMap fun a => UpdateRow.wire (false, a)
  let w := UpdateRow.wire (true, s)
  have h₁ := gather_plain S ls false false v (w ++ r ++ false :: rest) acc key
  have h₂ :=
    gather_cell S (true, s) (!ls.isEmpty) false (ls.isEmpty && v) (r ++ false :: rest)
      (l.reverse ++ acc) key (.inl rfl)
  simp only [Bool.false_or, ↓reduceIte] at h₁ h₂
  have h₃ :=
    gather_plain S rs true true false (false :: rest) (w.reverse ++ (l.reverse ++ acc))
      ((Lookup.symBits s).reverse ++ key)
  simp only [Bool.true_or, Bool.and_false] at h₃
  let temp := r.reverse ++ (w.reverse ++ (l.reverse ++ acc))
  let k := (Lookup.symBits s).reverse ++ key
  have h₄ :
    Run controller 1 ⟨some (.gather true true), false, gs S (false :: rest) temp k⟩
      ⟨some (.gather false false), false, gs S rest (false :: temp) k⟩ := by
    apply Run.single
    simp [controller, gatherCmd, read_saved, constJump]
  have h := ((h₁.trans h₂).trans h₃).trans h₄
  simpa [rowData, framed_eq, UpdateRow.row, List.flatMap_map, Function.comp_def, l, r, w, k,
    temp, List.append_assoc] using h

private def rowTape (ps : List Parts) :=
  ps.flatMap rowData
private def readDigits (ps : List Parts) :=
  ps.flatMap fun p => Lookup.symBits p.2.1
private def scanCost (ps : List Parts) :=
  (ps.map (fun p => p.1.length + 1 + p.2.2.length + 1)).sum

private theorem gather_rows (S : Slot → List Bool) (ps : List Parts) (acc key : List Bool)
    (v : Bool) :
    Run controller (scanCost ps + 1)
      ⟨some (.gather false false), v, gs S (rowTape ps) acc key⟩
      ⟨some .restoreRead, false,
        gs S [] ((rowTape ps).reverse ++ acc) ((readDigits ps).reverse ++ key)⟩ := by
  induction ps generalizing acc key v with
  | nil =>
    apply Run.single
    simp [rowTape, readDigits, controller, gatherCmd, constJump]
  | cons p ps ih =>
    have one := gather_row S p.1 p.2.2 p.2.1 v (rowTape ps) acc key
    have rest := ih ((rowData p).reverse ++ acc) ((Lookup.symBits p.2.1).reverse ++ key) false
    simpa [scanCost, rowTape, readDigits, List.append_assoc, Nat.add_assoc] using
      one.trans rest

private def inputHead (S : Slot → List Bool) : Option Bool :=
  if (S .atLeft).isEmpty then (S .inputWord).head? else none

private theorem enter_gather (S : Slot → List Bool) (rows : List Bool) (v : Bool)
    (ho : S .ops = []) :
    Run controller 1 ⟨some .collect, v, gs S rows [] []⟩
      ⟨some (.gather false false), false,
        gs S rows [] ((Lookup.symBits (inputHead S)).reverse ++ [true])⟩ := by
  apply Run.single
  have hslot (i : Slot) (a : i ≠ .rows) (b : i ≠ .result) (c : i ≠ keySlot) :
    gs S rows [] [] i = S i := by simp [gs, a, b, c]
  rw [controller]
  cases hl : S .atLeft with
  | cons b tl =>
    simp [TM2.stepAux, hslot .ops (by decide) (by decide) (by decide), ho,
      hslot .atLeft (by decide) (by decide) (by decide), hl, collectInput, sendBits_spec,
      constJump, inputHead]
  | nil =>
    cases hh : S .inputWord with
    | nil =>
      simp [TM2.stepAux, hslot .ops (by decide) (by decide) (by decide), ho,
        hslot .atLeft (by decide) (by decide) (by decide), hl,
        hslot .inputWord (by decide) (by decide) (by decide), hh, collectInput, sendBits_spec,
        constJump, inputHead]
    | cons b tl =>
      cases b <;>
        simp [TM2.stepAux, hslot .ops (by decide) (by decide) (by decide), ho,
          hslot .atLeft (by decide) (by decide) (by decide), hl,
          hslot .inputWord (by decide) (by decide) (by decide), hh, collectInput,
          sendBits_spec, constJump, inputHead]

private def gathered (S : Slot → List Bool) (ps : List Parts) :=
  (Lookup.symBits (inputHead S) ++ readDigits ps).reverse ++ [true]

private theorem collect_rows (S : Slot → List Bool) (ps : List Parts) (v : Bool)
    (ho : S .ops = []) :
    ∃ v',
      RunLe controller (1 + (scanCost ps + 1) + ((rowTape ps).length + 1))
        ⟨some .collect, v, gs S (rowTape ps) [] []⟩
        ⟨some .makeFuel, v', gs S (rowTape ps) [] (gathered S ps)⟩ := by
  have one := enter_gather S (rowTape ps) v ho
  have scan := gather_rows S ps [] ((Lookup.symBits (inputHead S)).reverse ++ [true]) false
  let T := gs S [] (rowTape ps).reverse (gathered S ps)
  have r :
    Run controller (scanCost ps + 1)
      ⟨some (.gather false false), false,
        gs S (rowTape ps) [] ((Lookup.symBits (inputHead S)).reverse ++ [true])⟩
      ⟨some .restoreRead, false, T⟩ := by
    simpa only [T, gathered, List.reverse_append, List.append_assoc, List.append_nil] using
      scan
  obtain ⟨v', back⟩ :=
    Cslib.Complexity.ClosestValidityTools.move_run (M := controller) (a := Slot.result) (b :=
      Slot.rows) (self := Label.restoreRead) (next := Label.makeFuel) rfl (by decide) T false
  refine ⟨v', ?_⟩
  simpa only [T, gs_rows, gs_res, List.reverse_reverse, List.length_reverse, List.append_nil,
    set_gs_res, set_gs_rows] using ((one.le le_rfl).trans (r.le le_rfl)).trans back

private theorem make_fuel (S : Slot → List Bool) (v : Bool) (hS : S .stash = [])
    (hf : S (.cur .fuel) = []) :
    ∃ w,
      RunLe controller (2 * (S (.rom .C)).length + 2) ⟨some .makeFuel, v, S⟩
        ⟨some (.convertKey .loop), w,
          update S (.cur .fuel) (List.replicate (S (.rom .C)).length true)⟩ := by
  let cs := S (.rom .C)
  let T := update (update S (.rom .C) []) .stash cs.reverse
  obtain ⟨v', m⟩ :=
    Cslib.Complexity.ClosestValidityTools.move_run (M := controller) (a := Slot.rom .C) (b :=
      Slot.stash) (self := Label.makeFuel) (next := Label.restoreFuel) rfl (by decide) S v
  simp only [hS, List.append_nil] at m
  obtain ⟨A, h, ht, hc, hh, hrest⟩ :=
    splitB_run (M := controller) (a := Slot.stash) (b := Slot.rom .C) (c := Slot.cur .fuel)
      (d := some) (gb := id) (gc := fun _ => true) (self := Label.restoreFuel) (next :=
      Label.convertKey .loop) rfl (by decide) (by decide) (by decide) id (fun _ => rfl)
      cs.reverse [] v' T rfl (by simp [T])
  have hA : A = update S (.cur .fuel) (List.replicate cs.length true) := by
    funext i
    by_cases h1 : i = .cur .fuel
    · subst i; simpa [T, hf] using hh
    by_cases h2 : i = .rom .C
    · subst i; simpa [T, cs] using hc
    by_cases h3 : i = .stash
    · subst i; simpa [hS] using ht
    simpa [T, h1, h2, h3] using hrest i h3 h2 h1
  rw [hA, List.length_reverse] at h
  exact ⟨false, (m.trans (h.le le_rfl)).mono (by dsimp [cs]; omega)⟩

private theorem clear_key (k : List Bool) (v : Bool) (S : Slot → List Bool)
    (hs : S keySlot = k) :
    Run controller (k.length + 1) ⟨some .cleanKey, v, S⟩
      ⟨some (.lut .sc0), false, update S keySlot []⟩ := by
  induction k generalizing S v with
  | nil => apply Run.single; simp [controller, hs, constJump]
  | cons b bs ih =>
    have one :
      Run controller 1 ⟨some .cleanKey, v, S⟩ ⟨some .cleanKey, false, update S keySlot bs⟩ := by
      apply Run.single
      simp [controller, hs, constJump]
    simpa [Nat.add_comm 1, update_idem] using
      one.trans (ih false (update S keySlot bs) (by simp))

private theorem cursor_run (S : Slot → List Bool) (v : Bool) (r : ℕ) (hs : S .stash = [])
    (prepared :
      ∀ j,
        S (curSlot j) =
          if j = BoundedBinaryCursor.keyStack then Computability.encodeNat r else []) :
    let n := (S (.rom .C)).length
    let found := decide (r < n)
    RunLe controller (2 * n + 2 + BoundedBinaryCursor.time n r.size) ⟨some .makeFuel, v, S⟩
      ⟨some (.convertKey (.done found)), false,
        update S (.rom .H) (if found then List.replicate r true else [])⟩ := by
  let n := (S (.rom .C)).length
  have hf : S (.cur .fuel) = [] := by
    simpa [curSlot, BoundedBinaryCursor.keyStack] using prepared .fuel
  obtain ⟨w, hr⟩ := make_fuel S v hs hf
  let ready := update S (.cur .fuel) (List.replicate n true)
  let found := decide (r < n)
  let doneS := update S (.rom .H) (if found then List.replicate r true else [])
  have h := BoundedBinaryCursor.run n r w
  change
    RunLe _ _ _
      ⟨some (BoundedBinaryCursor.Lab.done found), false,
        BoundedBinaryCursor.result r found⟩ at h
  have he : Embeds curE Label.convertKey BoundedBinaryCursor.prog controller := by
    intro l
    cases l with
    | done flag => cases flag <;> exact Or.inr rfl
    | _ => exact Or.inl rfl
  have hin (j : BoundedBinaryCursor.K) :
    BoundedBinaryCursor.input n r j =
      (if j = .fuel then List.replicate n true
      else if j = BoundedBinaryCursor.keyStack then Computability.encodeNat r else []) := by
    cases j with
    | fuel
    | count => rfl
    | order j =>
      cases j with
      | temp => rfl
      | word side
      | work side => cases side <;> rfl
  have hout (j : BoundedBinaryCursor.K) :
    BoundedBinaryCursor.result r found j =
      (if j = .count then (if found then List.replicate r true else [])
      else if j = BoundedBinaryCursor.keyStack then Computability.encodeNat r else []) := by
    cases j with
    | fuel
    | count => rfl
    | order j =>
      cases j with
      | temp => rfl
      | word side
      | work side => cases side <;> rfl
  have lift :
    RunLe controller (BoundedBinaryCursor.time n r.size) ⟨some (.convertKey .loop), w, ready⟩
      ⟨some (.convertKey (.done found)), false, doneS⟩ := by
    apply ClosestValidityTools.embed_to he h
    · intro j
      simpa only [curE, Equiv.refl_apply, List.map_id_fun, hin] using
        (show ready (curSlot j) = _ from
          by
          by_cases hj : j = .fuel
          · subst j; simp [ready, curSlot]
          · have ne : curSlot j ≠ .cur .fuel := curE.inj.ne hj
            simp [ready, update_of_ne ne, prepared, hj])
    · intro j
      simpa only [curE, Equiv.refl_apply, List.map_id_fun, hout] using
        (show doneS (curSlot j) = _ from
          by
          by_cases hj : j = .count
          · subst j; simp [doneS, curSlot]
          · have ne : curSlot j ≠ .rom .H := curE.inj.ne hj
            simp [doneS, update_of_ne ne, prepared, hj])
    · intro j hj
      have ha : j ≠ .rom .H := (hj .count).symm
      have hb : j ≠ .cur .fuel := (hj .fuel).symm
      simp [ready, doneS, ha, hb]
  exact hr.trans lift

private theorem convert_key (S : Slot → List Bool) (v : Bool) (r : ℕ) (hs : S .stash = [])
    (prepared :
      ∀ j,
        S (curSlot j) =
          if j = BoundedBinaryCursor.keyStack then Computability.encodeNat r else [])
    (fits : r < (S (.rom .C)).length) :
    let n := (S (.rom .C)).length
    RunLe controller
      (2 * n + 2 + BoundedBinaryCursor.time n r.size + 1 +
        ((Computability.encodeNat r).length + 1))
      ⟨some .makeFuel, v, S⟩
      ⟨some (.lut .sc0), false,
        update (update S (.rom .H) (List.replicate r true)) keySlot []⟩ := by
  let n := (S (.rom .C)).length
  let doneS := update S (.rom .H) (List.replicate r true)
  have hr := cursor_run S v r hs prepared
  simp only [fits, decide_true, ↓reduceIte] at hr
  have exit :
    Run controller 1 ⟨some (.convertKey (.done true)), false, doneS⟩
      ⟨some .cleanKey, false, doneS⟩ :=
    Run.single rfl
  have hk : doneS keySlot = Computability.encodeNat r := by
    simpa [doneS, keySlot, curSlot, BoundedBinaryCursor.keyStack] using
      prepared BoundedBinaryCursor.keyStack
  exact (hr.trans (exit.le le_rfl)).trans ((clear_key _ false doneS hk).le le_rfl)

private theorem gather_key_for {k : ℕ} (S : Slot → List Bool) (p : Fin k → Parts) :
    gathered S (List.ofFn p) =
      Computability.encodeNat (Lookup.rank (inputHead S, fun j => (p j).2.1)) := by
  rw [Lookup.binary_rank]
  simp only [gathered, Lookup.keyBits, List.flatMap_cons, readDigits]
  congr 2
  apply congrArg (fun z => Lookup.symBits (inputHead S) ++ z)
  have eq : List.ofFn (fun j => (p j).2.1) = (List.ofFn p).map (fun a : Parts => a.2.1) := by
    rw [List.map_ofFn]; rfl
  rw [eq, List.flatMap_map]

private theorem collected_for_lookup {k : ℕ} (S : Slot → List Bool) (p : Fin k → Parts)
    (v : Bool) (ho : S .ops = []) (hs : S .stash = []) (empty : ∀ j, S (curSlot j) = [])
    (fits : Lookup.rank (inputHead S, fun j => (p j).2.1) < (S (.rom .C)).length) :
    let ps := List.ofFn p
    let rs := rowTape ps
    let r := Lookup.rank (inputHead S, fun j => (p j).2.1)
    let n := (S (.rom .C)).length
    let cost :=
      1 + (scanCost ps + 1) + (rs.length + 1) +
        (2 * n + 2 + BoundedBinaryCursor.time n r.size + 1 +
          ((Computability.encodeNat r).length + 1))
    RunLe controller cost ⟨some .collect, v, gs S rs [] []⟩
      ⟨some (.lut .sc0), false, update (gs S rs [] []) (.rom .H) (List.replicate r true)⟩ := by
  let ps := List.ofFn p
  let rs := rowTape ps
  let r := Lookup.rank (inputHead S, fun j => (p j).2.1)
  let key := Computability.encodeNat r
  let T := gs S rs [] key
  have prep : ∀ j, T (curSlot j) = if j = BoundedBinaryCursor.keyStack then key else [] := by
    intro j
    by_cases h : j = BoundedBinaryCursor.keyStack
    · subst j; exact (gs_key _ _ _ _).trans (by simp)
    have hne : curSlot j ≠ keySlot := curE.inj.ne h
    have a : curSlot j ≠ .rows := by cases j <;> simp [curSlot]
    have b : curSlot j ≠ .result := by cases j <;> simp [curSlot]
    simp [T, gs, hne, a, b, empty, h]
  obtain ⟨w, h₁⟩ := collect_rows S ps v ho
  change
    RunLe controller _ _ ⟨some Label.makeFuel, w, gs S rs [] (gathered S (List.ofFn p))⟩ at h₁
  rw [gather_key_for] at h₁
  have h₂ :=
    convert_key T w r (by simpa [T, gs, keySlot] using hs) prep
      (by simpa [T, gs, keySlot] using fits)
  have endS :
    update (update T (.rom .H) (List.replicate r true)) keySlot [] =
      update (gs S rs [] []) (.rom .H) (List.replicate r true) :=
    by funext i; by_cases h : i = keySlot <;> by_cases h' : i = .rom .H <;> simp_all [T, gs]
  rw [endS] at h₂
  exact h₁.trans h₂

-- Exit cases. A rejecting branch need not restore temporary stacks, but it must not alter
-- the decision stack before it reaches the rejecting label.
private abbrev CfgS :=
  TM2.Cfg (fun _ : Slot => Bool) Label Bool
private def rejected (t : ℕ) (c : CfgS) :=
  ∃ v T, RunLe controller t c ⟨some .reject, v, T⟩ ∧ T .decision = c.stk .decision

private theorem overflow_reject (r : Clocked.K → List Bool) (book post rows w : List Bool)
    (v : Bool) (hw : BinaryClock.bump w = none) :
    rejected (2 * w.length + 3)
      ⟨some (.tick .carry), v, banks spare r book [] [] post rows [] w []⟩ := by
  have h := BinaryClock.carry_run w 0 v
  simp only [BinaryClock.tickEnd, hw, add_zero, zero_add] at h
  let out := banks spare r book [] [] post rows [] [] (List.replicate w.length false)
  have hr :
    RunLe controller (2 * w.length + 2)
      ⟨some (.tick .carry), v, banks spare r book [] [] post rows [] w []⟩
      ⟨some (.tick .overflow), false, out⟩ := by
    apply ClosestValidityTools.embed_to tick_embeds h
    · intro j; fin_cases j <;> simp [tickE, tickSlot, banks, BinaryClock.regs]
    · intro j; fin_cases j <;> simp [tickE, tickSlot, out, banks, BinaryClock.regs]
    · intro j hj
      cases j with
      | word => exact (hj 0 rfl).elim
      | carry => exact (hj 1 rfl).elim
      | _ => rfl
  exact ⟨false, out, hr.trans ((Run.single rfl).le (Nat.le_refl 1)), rfl⟩

private theorem book_missing (r : Clocked.K → List Bool) (ps : List (List Bool)) (i : ℕ)
    (rows word : List Bool) (v : Bool) (hi : ps.length ≤ i)
    (hh : r .H = List.replicate i true) :
    let book := IndexedLookup.frames ps
    rejected (5 * book.length + i + 5)
      ⟨some (.decode .copy), v, banks spare r book [] [] [] rows [] word []⟩ := by
  let book := IndexedLookup.frames ps
  have h := IndexedLookup.run_frames ps (List.replicate i true) [] v
  simp only [List.length_replicate, List.getElem?_eq_none hi, IndexedLookup.result,
    Option.isSome_none, IndexedLookup.exit, Bool.false_eq_true, ↓reduceIte, Option.getD_none,
    List.append_nil] at h
  let B := banks spare (update r .H []) book [] [] [] rows [] word []
  have hr :
    RunLe controller (5 * book.length + i + 4)
      ⟨some (.decode .copy), v, banks spare r book [] [] [] rows [] word []⟩
      ⟨some (.decode .bad), false, B⟩ := by
    apply ClosestValidityTools.embed_to book_embeds h
    · intro j; cases j <;> simp [bookE, indexSlot, banks, IndexedLookup.st, hh, book]
    · intro j; cases j <;> simp [bookE, indexSlot, banks, B, IndexedLookup.st, book]
    · intro j hj
      cases j with
      | rom j =>
        by_cases hj' : j = .H
        · subst j; exact (hj .cursor rfl).elim
        · simp [banks, B, hj']
      | _ => rfl
  exact ⟨false, B, hr.trans ((Run.single rfl).le (Nat.le_refl 1)), rfl⟩

private theorem stop_bad_rom (S : Slot → List Bool) (v : Bool)
    (bad :
      S (.rom .L) ≠ [] ∨
        S (.rom .R) ≠ [] ∨ S (.rom .Q) ≠ [] ∨ (S (.rom .O)).head? ≠ some false) :
    rejected 1 ⟨some (.lut .done), v, S⟩ := by
  by_cases hl : (S (.rom .L)).isEmpty
  · by_cases hr : (S (.rom .R)).isEmpty
    · by_cases hq : (S (.rom .Q)).isEmpty
      · have l := List.isEmpty_iff.mp hl
        have r := List.isEmpty_iff.mp hr
        have q := List.isEmpty_iff.mp hq
        have out : (S (.rom .O)).head? ≠ some false := by simpa [l, r, q] using bad
        refine ⟨false, update S (.rom .O) (S (.rom .O)).tail, (Run.single ?_).le le_rfl, rfl⟩
        simp [controller, l, r, q, beq_eq_false_iff_ne.mpr out]
      · obtain ⟨b, bs, hh⟩ :=
          List.exists_cons_of_ne_nil (show S (.rom .Q) ≠ [] by simpa using hq)
        exact
          ⟨false, S,
            (Run.single
                  (by
                    simp [controller, List.isEmpty_iff.mp hl, List.isEmpty_iff.mp hr, hh,
                      constJump])).le
              le_rfl,
            rfl⟩
    · obtain ⟨b, bs, hh⟩ :=
        List.exists_cons_of_ne_nil (show S (.rom .R) ≠ [] by simpa using hr)
      exact
        ⟨false, S,
          (Run.single (by simp [controller, List.isEmpty_iff.mp hl, hh, constJump])).le
            le_rfl,
          rfl⟩
  · obtain ⟨b, bs, hh⟩ := List.exists_cons_of_ne_nil (show S (.rom .L) ≠ [] by simpa using hl)
    exact ⟨false, S, (Run.single (by simp [controller, hh, constJump])).le le_rfl, rfl⟩

private theorem fail_rom_of_run {s s' : Clocked.K → List Bool} {v w : Bool} {t : ℕ}
    (run : RunLe Clocked.prog t ⟨some .sc0, v, s⟩ ⟨some .done, w, s'⟩)
    (bad : s' .L ≠ [] ∨ s' .R ≠ [] ∨ s' .Q ≠ [] ∨ (s' .O).head? ≠ some false)
    (book rows word : List Bool) :
    rejected (t + 1) ⟨some (.lut .sc0), v, banks spare s book [] [] [] rows [] word []⟩ := by
  let T := banks spare s' book [] [] [] rows [] word []
  obtain ⟨w', T', hr, hdec⟩ := stop_bad_rom T w bad
  exact ⟨w', T', (liftRom spare run book [] rows word).trans hr, hdec⟩

private theorem rom_missing (d : Code) (q key : ℕ) (v : Bool) (book rows word : List Bool)
    (miss : d.lookup q key = none) :
    rejected (Clocked.stepTime d (Lookup.query q key) + (4 * (key + 1) + 8) + 1)
      ⟨some (.lut .sc0), v, banks spare (tableRegs d q key) book [] [] [] rows [] word []⟩ := by
  have step : d.step (Lookup.query q key) = none := by simp [Code.step, Lookup.query, miss]
  obtain ⟨v', hr⟩ := Clocked.step_run_of_step_eq_none step 0 v
  obtain ⟨w, T, ret, out⟩ := Clocked.out_run d 0 (Lookup.query q key) v'
  have bad : (T .O).head? ≠ some false := by simp [out, Clocked.encOut]
  have all :=
    fail_rom_of_run spare (hr.trans ret) (Or.inr (Or.inr (Or.inr bad))) book rows word
  simpa [tableRegs, Lookup.query, Clocked.cells, Clocked.cell, cnt] using all

private theorem rom_bad_action (d : Code) (q key q' action : ℕ) (v : Bool)
    (book rows word : List Bool) (found : d.lookup q key = some (q', action))
    (bad : q' ≠ 0 ∨ action < 2) :
    rejected (Clocked.stepTime d (Lookup.query q key) + 3)
      ⟨some (.lut .sc0), v, banks spare (tableRegs d q key) book [] [] [] rows [] word []⟩ := by
  let cfg := Lookup.query q key
  let cfg' := cfg.act q' action
  have step : d.step cfg = some cfg' := by simp [Code.step, cfg', cfg, Lookup.query, found]
  obtain ⟨v', hr⟩ := Clocked.step_run_of_step_eq_some step 0 v
  let R := Clocked.stk d 0 cfg' 0 0
  have ht : Run Clocked.prog 1 ⟨some .fin, v', R⟩ ⟨some .tmo, false, R⟩ :=
    decr_run_zero (k := Clocked.K.Ck) rfl v' rfl
  have out := Clocked.tmo_run d 0 cfg' false
  let T := update R Clocked.K.O [false]
  have hx : T .L ≠ [] ∨ T .R ≠ [] ∨ T .Q ≠ [] ∨ (T .O).head? ≠ some false := by
    rcases bad with h | h
    · right; right; left
      cases action with
      | zero => simp [T, R, cfg', Code.Cfg.act, Clocked.stk, cnt, h]
      | succ a => cases a <;> simp [T, R, cfg', Code.Cfg.act, Clocked.stk, cnt, h]
    · rcases (show action = 0 ∨ action = 1 by omega) with rfl | rfl
      · right; left
        simp [T, R, cfg', cfg, Lookup.query, Code.Cfg.act, Clocked.stk, Clocked.cells,
          Clocked.cell]
      · left
        simp [T, R, cfg', cfg, Lookup.query, Code.Cfg.act, Clocked.stk, Clocked.cells,
          Clocked.cell]
  exact
    fail_rom_of_run spare ((hr.trans (ht.le le_rfl)).trans (out.le le_rfl)) hx book rows word

private structure Cursor where
  left : List Bool
  right : List Bool
  wall : Bool
  deriving DecidableEq

private def Cursor.move (p : Cursor) : SignType → Cursor
  | .zero => p
  | .pos =>
    if p.wall then { p with wall := false }
    else
      match p.right with
      | [] => p
      | b :: r => ⟨b :: p.left, r, false⟩
  | .neg =>
    if p.wall then p
    else
      match p.left with
      | [] => { p with wall := true }
      | b :: l => ⟨l, b :: p.right, false⟩

private def metaS (base : Slot → List Bool) (p : Cursor) (emitted : Option Bool)
    (ops q : List Bool) : Slot → List Bool
  | .inputLeft => p.left
  | .inputWord => p.right
  | .atLeft => if p.wall then [true] else []
  | .emitted => emitted.toList
  | .ops => ops
  | .rom .Q => q
  | i => base i

private theorem metaOps (base p e ops q new) :
    update (metaS base p e ops q) .ops new = metaS base p e new q := by
  funext i
  cases i with
  | rom j => cases j <;> rfl
  | _ => rfl
private theorem metaQ (base p e ops q new) :
    update (metaS base p e ops q) (.rom .Q) new = metaS base p e ops new := by
  funext i
  cases i with
  | rom j => cases j <;> rfl
  | _ => rfl
private theorem metaEmit (base p ops q b) :
    update (metaS base p none ops q) .emitted [b] = metaS base p (some b) ops q := by
  funext i
  cases i with
  | rom j => cases j <;> rfl
  | _ => rfl
private theorem readMeta (b : Bool) (f : Bool → Cmd) (v : Bool) (S p e ops q) :
    TM2.stepAux (readOp f) v (metaS S p e (b :: ops) q) =
      TM2.stepAux (f b) b (metaS S p e ops q) := by
  cases b <;>
    simp [readOp, show ∀ b, metaS S p e (b :: ops) q .ops = b :: ops from fun _ => rfl,
      metaOps]

private theorem move_meta (base p e ops q v) (d : SignType) :
    Run controller 1 ⟨some (.moveInput d), v, metaS base p e ops q⟩
      ⟨some .emit, false, metaS base (p.move d) e ops q⟩ := by
  rcases p with ⟨left, right, wall⟩
  cases d with
  | zero => exact Run.single rfl
  | pos =>
    cases wall <;> cases right <;> apply Run.single <;>
          change (⟨some Label.emit, false, _⟩ : CfgS) = _ <;>
        congr 1 <;>
      (funext i;
        cases i with
        | rom j => cases j <;> rfl
        | _ => rfl)
  | neg =>
    cases wall <;> cases left <;> apply Run.single <;>
          change (⟨some Label.emit, false, _⟩ : CfgS) = _ <;>
        congr 1 <;>
      (funext i;
        cases i with
        | rom j => cases j <;> rfl
        | _ => rfl)

private def appendBit (old new : Option Bool) : Option (Option Bool) :=
  match old, new with
  | some _, some _ => none
  | _, none => some old
  | none, some b => some (some b)
private def emitNext (base : Slot → List Bool) (p : Cursor) (ops q : List Bool)
    (old new : Option Bool) : CfgS :=
  match appendBit old new with
  | none => ⟨some .reject, false, metaS base p old ops q⟩
  | some e => ⟨some .nextOrHalt, false, metaS base p e ops q⟩

private theorem emit_meta (S p e ops q v) (o : Option Bool) :
    Run controller 1 ⟨some .emit, v, metaS S p e ([o.isSome, o.getD false] ++ ops) q⟩
      (emitNext S p ops q e o) := by
  apply Run.single
  cases e <;> cases o <;>
    simp [controller, readMeta, emitNext, appendBit, constJump, metaEmit, metaS]

private theorem boundary_prefix (S p e ops q v) (d : SignType) (o : Option Bool) :
    let m := UpdateRow.dirCode d
    Run controller 3
      ⟨some .boundary, v, metaS S p e ([m.1, m.2, o.isSome, o.getD false] ++ ops) q⟩
      (emitNext S (p.move d) ops q e o) := by
  have hd :
    Run controller 1
      ⟨some .boundary, v,
        metaS S p e
          ([(UpdateRow.dirCode d).1, (UpdateRow.dirCode d).2, o.isSome, o.getD false] ++ ops)
          q⟩
      ⟨some (.moveInput d), false, metaS S p e ([o.isSome, o.getD false] ++ ops) q⟩ := by
    apply Run.single
    cases d <;> simp [controller, readMeta, constJump, UpdateRow.dirCode]
  exact
    (hd.trans (move_meta S p e _ q false d)).trans (emit_meta S (p.move d) e ops q false o)

private theorem load_state (S p e q) (n : ℕ) (rest : List Bool) (v : Bool) :
    Run controller (n + 1) ⟨some .loadNext, v, metaS S p e (Clocked.cell n ++ rest) q⟩
      ⟨some .collect, false, metaS S p e rest (List.replicate n true ++ q)⟩ := by
  induction n generalizing q v with
  | zero =>
    apply Run.single
    change TM2.stepAux (controller .loadNext) v (metaS S p e (false :: rest) q) = _
    simp [controller, readMeta, constJump]
  | succ n ih =>
    have h :
      Run controller 1 ⟨some .loadNext, v, metaS S p e (Clocked.cell (n + 1) ++ rest) q⟩
        ⟨some .loadNext, false, metaS S p e (Clocked.cell n ++ rest) (true :: q)⟩ := by
      apply Run.single
      change
        TM2.stepAux (controller .loadNext) v
            (metaS S p e (true :: (Clocked.cell n ++ rest)) q) =
          _
      simp [controller, readMeta, constJump, metaQ, metaS]
    have hr := h.trans (ih (true :: q) false)
    simpa [Nat.add_comm 1, List.replicate_add, List.append_assoc] using hr

private def lastMeta (S : Slot → List Bool) (p : Cursor) (e : Option Bool) (q : List Bool)
    (next : Option ℕ) : CfgS :=
  match next with
  | none => ⟨some (if e = some false then .accept else .reject), false, metaS S p e [] q⟩
  | some j => ⟨some .collect, false, metaS S p e [] (List.replicate j true ++ q)⟩
private def nextBits : Option ℕ → List Bool
  | none => [false]
  | some j => true :: Clocked.cell j
private theorem finish_meta (S p e q v) (next : Option ℕ) :
    RunLe controller ((nextBits next).length)
      ⟨some .nextOrHalt, v, metaS S p e (nextBits next) q⟩ (lastMeta S p e q next) := by
  cases next with
  | none =>
    apply Run.le (n := 1) _ le_rfl
    apply Run.single
    cases e with
    | none => simp [controller, nextBits, readMeta, constJump, lastMeta, metaS]
    | some b => cases b <;> simp [controller, nextBits, readMeta, constJump, lastMeta, metaS]
  | some j =>
    have h :
      Run controller 1 ⟨some .nextOrHalt, v, metaS S p e (true :: Clocked.cell j) q⟩
        ⟨some .loadNext, false, metaS S p e (Clocked.cell j) q⟩ :=
      by apply Run.single; simp [controller, readMeta, constJump]
    have h₂ := load_state S p e q j [] false
    rw [List.append_nil] at h₂
    exact (h.trans h₂).le (by simp [nextBits, Clocked.cell, cnt]; omega)

private def cellsOf (p : Parts) :=
  UpdateRow.row p.1 p.2.1 p.2.2
-- Total behavior of the controller on arbitrary action packets.
private def advanceRow (a : UpdateRow.Edit) (p : Parts) : Option Parts :=
  let w := a.1.getD p.2.1
  match a.2 with
  | .zero => some (p.1, w, p.2.2)
  | .pos =>
    match p.2.2 with
    | [] => none
    | s :: ss => some (p.1 ++ [w], s, ss)
  | .neg => p.1.getLast?.map fun s => (p.1.dropLast, s, w :: p.2.2)

private theorem sweep_result (a : UpdateRow.Edit) (p : Parts) :
    UpdateRow.accepted (UpdateRow.sweep a (.before none) (cellsOf p)) =
      (advanceRow a p).map cellsOf := by
  rcases p with ⟨l, h, r⟩
  rcases a with ⟨w, d⟩
  rw [cellsOf, UpdateRow.sweep_row]
  cases d <;>
    simp [advanceRow, UpdateRow.updatedRow, cellsOf, Option.map_map, Function.comp_def]
  cases r <;> rfl

private theorem width_stable {a : UpdateRow.Edit} {p p' : Parts}
    (h : advanceRow a p = some p') : (rowData p').length = (rowData p).length := by
  rcases p with ⟨l, b, r⟩
  rcases a with ⟨w, d⟩
  cases d with
  | zero =>
    simp [advanceRow] at h; subst p'
    simp [rowData, UpdateRow.framed_size, UpdateRow.row]
  | pos =>
    cases r with
    | nil => simp [advanceRow] at h
    | cons s ss =>
      simp [advanceRow] at h; subst p'
      simp [rowData, UpdateRow.framed_size, UpdateRow.row]
  | neg =>
    cases l using List.reverseRecOn with
    | nil => simp [advanceRow] at h
    | append_singleton pre last =>
      simp [advanceRow] at h; subst p'
      simp [rowData, UpdateRow.framed_size, UpdateRow.row]

private def bit0 (s : List Bool) :=
  s.head?.getD false
private def getEdit (s : List Bool) : UpdateRow.Edit :=
  let w :=
    if bit0 s then some (some (bit0 s.tail)) else if bit0 s.tail then some none else none
  let d :=
    if bit0 s.tail.tail then SignType.pos
    else if bit0 s.tail.tail.tail then SignType.zero else .neg
  (w, d)
private def restEdit (s : List Bool) :=
  s.tail.tail.tail.tail
private theorem raw_bit (s : List Bool) (f : Bool → UpdateRow.BatchCmd) (v : Bool)
    (x y : List Bool) :
    TM2.stepAux (UpdateRow.getCmdBit f) v (UpdateRow.bs3 x y s) =
      TM2.stepAux (f (bit0 s)) (bit0 s) (UpdateRow.bs3 x y s.tail) := by
  cases s with
  | nil => simp [UpdateRow.getCmdBit, bit0, UpdateRow.bs3_update, UpdateRow.bs3]
  | cons b bs => exact UpdateRow.getCmdBit_step b f v x y bs

private theorem raw_edit (ops x y : List Bool) (v : Bool) :
    Run UpdateRow.batch 1 ⟨some .select, v, UpdateRow.bs3 x y (true :: ops)⟩
      ⟨some (.run (.scan (getEdit ops) (.before none))), false,
        UpdateRow.bs3 x y (restEdit ops)⟩ := by
  apply Run.single
  simp only [UpdateRow.batch, raw_bit, bit0, List.head?_cons, Option.getD_some, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, List.tail_cons, UpdateRow.enter, TM2.stepAux, getEdit,
    restEdit]

private abbrev BC :=
  TM2.Cfg (fun _ : Fin 3 => Bool) UpdateRow.BatchLab Bool
private def failedUpdate (c : BC) :=
  c.l = some (.done false) ∨ (c.l = some (.done true) ∧ c.stk 0 ≠ [])
private def kept (ps ps' : List Parts) (tail ops : List Bool) :=
  (rowTape ps').length = (rowTape ps).length ∧
    ps'.length = ps.length ∧ tail.length ≤ ops.length

private theorem scan_empty (a : UpdateRow.Edit) (ys ops : List Bool) :
    RunLe UpdateRow.batch 1
      ⟨some (.run (.scan a (.before none))), false, UpdateRow.bs3 [] ys ops⟩
      ⟨some (.run (.done false)), false, UpdateRow.bs3 [] (false :: ys) ops⟩ := by
  apply Run.le (n := 1) _ le_rfl
  apply Run.single
  rcases a with ⟨w, d⟩
  change (⟨some (.run (.done false)), false, _⟩ : BC) = _
  congr 1; funext i; fin_cases i <;> rfl

private theorem batch_total (ps : List Parts) (ops acc : List Bool) (v : Bool) :
    ∃ z : BC,
      RunLe UpdateRow.batch (4 * (rowTape ps).length + 4)
          ⟨some .select, v, UpdateRow.bs3 (rowTape ps) acc ops⟩ z ∧
        (failedUpdate z ∨
          ∃ ps' tail,
            kept ps ps' tail ops ∧
              z =
                ⟨some (.done true), false,
                  UpdateRow.bs3 [] ((rowTape ps').reverse ++ acc) tail⟩) := by
  induction ps generalizing ops acc v with
  | nil =>
    cases ops with
    | nil =>
      exact
        ⟨_,
          (Run.single (M := UpdateRow.batch) (d :=
                ⟨some (.done true), false, UpdateRow.bs3 [] acc []⟩)
                (by simp [UpdateRow.batch, raw_bit, bit0, UpdateRow.enter, rowTape])).le
            (by simp [rowTape]),
          Or.inr ⟨[], [], by simp [kept, rowTape], rfl⟩⟩
    | cons o ops =>
      cases o with
      | false =>
        exact
          ⟨_,
            (Run.single (M := UpdateRow.batch) (d :=
                  ⟨some (.done true), false, UpdateRow.bs3 [] acc ops⟩)
                  (by simp [UpdateRow.batch, raw_bit, bit0, UpdateRow.enter, rowTape])).le
              (by simp [rowTape]),
            Or.inr ⟨[], ops, by simp [kept, rowTape], rfl⟩⟩
      | true =>
        have h := raw_edit ops [] acc v
        have h₂ := scan_empty (getEdit ops) acc (restEdit ops)
        let z :=
          (⟨some (.done false), false, UpdateRow.bs3 [] (false :: acc) (restEdit ops)⟩ : BC)
        have h₃ : Run UpdateRow.batch 1 _ z :=
          Run.single (l := .run (.done false)) (S := z.stk) (v := false) rfl
        exact
          ⟨z, (((h.le le_rfl).trans h₂).trans (h₃.le le_rfl)).mono (by simp [rowTape]),
            Or.inl (Or.inl rfl)⟩
  | cons p ps ih =>
    let xs := rowTape ps
    have hlen : (rowData p).length = 6 * (cellsOf p).length + 1 := UpdateRow.framed_size _
    have nonempty : rowTape (p :: ps) ≠ [] := by
      intro e
      have := congrArg List.length e
      simp only [rowTape, List.flatMap_cons, List.length_append, List.length_nil] at this
      omega
    cases ops with
    | nil =>
      exact
        ⟨_,
          (Run.single (M := UpdateRow.batch) (d :=
                ⟨some (.done true), false, UpdateRow.bs3 (rowTape (p :: ps)) acc []⟩)
                (by simp [UpdateRow.batch, raw_bit, bit0, UpdateRow.enter])).le
            (by omega),
          Or.inl (Or.inr ⟨rfl, nonempty⟩)⟩
    | cons o ops =>
      cases o with
      | false =>
        exact
          ⟨_,
            (Run.single (M := UpdateRow.batch) (d :=
                  ⟨some (.done true), false, UpdateRow.bs3 (rowTape (p :: ps)) acc ops⟩)
                  (by simp [UpdateRow.batch, raw_bit, bit0, UpdateRow.enter])).le
              (by omega),
            Or.inl (Or.inr ⟨rfl, nonempty⟩)⟩
      | true =>
        let a := getEdit ops
        let post := restEdit ops
        let res := UpdateRow.sweep a (.before none) (cellsOf p)
        let ys := (UpdateRow.framed res.2).reverse ++ acc
        have h₁ := (raw_edit ops (rowData p ++ xs) acc v).le le_rfl
        have h₂ := UpdateRow.batch_scan a (cellsOf p) xs acc post
        have h₃ :
          Run UpdateRow.batch 1 ⟨some (.run (.done res.1)), false, UpdateRow.bs3 xs ys post⟩
            ⟨some (if res.1 then .select else .done false), false,
              UpdateRow.bs3 xs ys post⟩ :=
          Run.single rfl
        have seq := (h₁.trans h₂).trans (h₃.le le_rfl)
        have hbudget :
          1 + ((cellsOf p).length + 1) + 1 + (4 * xs.length + 4) ≤
            4 * (rowTape (p :: ps)).length + 4 := by
          simp only [rowTape, List.flatMap_cons, List.length_append] at *
          dsimp only [xs, rowTape]
          omega
        cases he : res.1 with
        | false =>
          simp only [he, Bool.false_eq_true, ↓reduceIte] at seq
          exact ⟨_, seq.mono (by omega), Or.inl (Or.inl rfl)⟩
        | true =>
          simp only [he, ↓reduceIte] at seq
          have hs := sweep_result a p
          change UpdateRow.accepted res = _ at hs
          simp only [UpdateRow.accepted, he, ↓reduceIte] at hs
          obtain ⟨p', hp', hr⟩ := Option.map_eq_some_iff.mp hs.symm
          have hy : ys = (rowData p').reverse ++ acc := by dsimp only [ys]; rw [← hr]; rfl
          obtain ⟨z, tailRun, hz⟩ := ih post ys false
          refine ⟨z, (seq.trans tailRun).mono hbudget, ?_⟩
          rcases hz with fail | ⟨tail, rest, ⟨hwidth, hn, ho⟩, hz⟩
          · exact Or.inl fail
          · refine Or.inr ⟨p' :: tail, rest, ⟨?_, by simp [hn], ?_⟩, ?_⟩
            · simpa only [rowTape, List.flatMap_cons, List.length_append,
                width_stable hp'] using congrArg (fun n => (rowData p).length + n) hwidth
            · simp [post, restEdit] at ho; simp; omega
            · simpa [hy, rowTape, List.append_assoc] using hz

private theorem meta_reject_short {S p e q v} {ops : List Bool} (short : ops.length < 4) :
    rejected 3 ⟨some .boundary, v, metaS S p e ops q⟩ := by
  cases ops with
  | nil =>
    exact
      ⟨false, _,
        (Run.single (M := controller) (d := ⟨some .reject, false, metaS S p e [] q⟩) rfl).le
          (by decide),
        rfl⟩
  | cons a ops =>
    cases ops with
    | nil =>
      refine ⟨false, metaS S p e [] q, (Run.single ?_).le (by decide), rfl⟩
      simp [controller, readOp, metaS, metaOps]
    | cons b ops =>
      let d := if a then SignType.pos else if b then .zero else .neg
      have m :
        Run controller 1 ⟨some .boundary, v, metaS S p e (a :: b :: ops) q⟩
          ⟨some (.moveInput d), false, metaS S p e ops q⟩ :=
        by apply Run.single; simp [controller, readMeta, constJump, d]
      have mm := m.trans (move_meta S p e ops q false d)
      cases ops with
      | nil =>
        exact
          ⟨false, _,
            (mm.trans
                  (Run.single (M := controller) (d :=
                    ⟨some .reject, false, metaS S (p.move d) e [] q⟩) rfl)).le
              le_rfl,
            rfl⟩
      | cons c ops =>
        cases ops with
        |
          nil =>
          have no :
            Run controller 1 ⟨some .emit, false, metaS S (p.move d) e [c] q⟩
              ⟨some .reject, false, metaS S (p.move d) e [] q⟩ :=
            by apply Run.single; simp [controller, readOp, metaS, metaOps]
          exact ⟨false, _, (mm.trans no).le le_rfl, rfl⟩
        | cons => simp at short; omega

private theorem raw_boundary_prefix (S p e ops q v) (a b c f : Bool) :
    let d := if a then SignType.pos else if b then .zero else .neg
    let o := if c then some f else none
    Run controller 3 ⟨some .boundary, v, metaS S p e (a :: b :: c :: f :: ops) q⟩
      (emitNext S (p.move d) ops q e o) := by
  let d := if a then SignType.pos else if b then .zero else .neg
  have mv :
    Run controller 1 ⟨some .boundary, v, metaS S p e (a :: b :: c :: f :: ops) q⟩
      ⟨some (.moveInput d), false, metaS S p e (c :: f :: ops) q⟩ :=
    by apply Run.single; simp [controller, readMeta, constJump, d]
  have last :
    Run controller 1 ⟨some .emit, false, metaS S (p.move d) e (c :: f :: ops) q⟩
      (emitNext S (p.move d) ops q e (if c then some f else none)) := by
    apply Run.single
    cases c <;> cases e <;>
      simp [controller, readMeta, emitNext, appendBit, metaS, metaEmit, constJump]
  exact (mv.trans (move_meta S p e _ q false d)).trans last

private theorem unary_cut (xs : List Bool) :
    xs = List.replicate xs.length true ∨ ∃ j rest, xs = Clocked.cell j ++ rest := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons b bs ih =>
    cases b with
    | false => exact Or.inr ⟨0, bs, rfl⟩
    | true =>
      rcases ih with he | ⟨j, rest, rfl⟩
      · left; rw [List.length_cons, List.replicate_succ, ← he]
      · exact Or.inr ⟨j + 1, rest, rfl⟩

private theorem load_no_end (S p e q) (n : ℕ) (v : Bool) :
    rejected (n + 1) ⟨some .loadNext, v, metaS S p e (List.replicate n true) q⟩ := by
  induction n generalizing q v with
  | zero =>
    exact
      ⟨false, _,
        (Run.single (M := controller) (d := ⟨some .reject, false, metaS S p e [] q⟩) rfl).le
          le_rfl,
        rfl⟩
  | succ n ih =>
    have h :
      Run controller 1 ⟨some .loadNext, v, metaS S p e (List.replicate (n + 1) true) q⟩
        ⟨some .loadNext, false, metaS S p e (List.replicate n true) (true :: q)⟩ := by
      apply Run.single
      simp [List.replicate_succ, controller, readMeta, constJump, metaS, metaQ]
    obtain ⟨v', T, hr, hT⟩ := ih (true :: q) false
    exact ⟨v', T, ((h.le le_rfl).trans hr).mono (by omega), hT⟩

private theorem cursor_size (p : Cursor) (d : SignType) :
    (p.move d).left.length + (p.move d).right.length = p.left.length + p.right.length := by
  rcases p with ⟨l, r, b⟩
  cases d <;> cases b <;> cases l <;> cases r <;> simp [Cursor.move] <;> omega

private def tailSpec (S : Slot → List Bool) (initial : Cursor) (n : ℕ) (z : CfgS) : Prop :=
  ((z.l = some .reject ∨ z.l = some .accept) ∧ z.stk .decision = S .decision) ∨
    ∃ (p : Cursor) (e : Option Bool) (q : ℕ),
      z = ⟨some .collect, false, metaS S p e [] (List.replicate q true)⟩ ∧
        p.left.length + p.right.length = initial.left.length + initial.right.length ∧ q ≤ n

private theorem meta_total (S : Slot → List Bool) (p : Cursor) (e : Option Bool)
    (ops : List Bool) (v : Bool) :
    ∃ z,
      RunLe controller (ops.length + 8) ⟨some .boundary, v, metaS S p e ops []⟩ z ∧
        tailSpec S p ops.length z := by
  by_cases h : ops.length < 4
  · obtain ⟨w, T, hr, hd⟩ := meta_reject_short (S := S) (p := p) (e := e) (q := []) (v := v) h
    exact ⟨_, hr.mono (by omega), Or.inl ⟨Or.inl rfl, hd⟩⟩
  obtain ⟨a, b, c, f, rest, rfl⟩ : ∃ a b c f rest, ops = a :: b :: c :: f :: rest := by
    cases ops with
    | nil => simp at h
    | cons a t =>
      cases t with
      | nil => simp at h
      | cons b t =>
        cases t with
        | nil => simp at h
        | cons c t =>
          cases t with
          | nil => simp at h
          | cons f t => exact ⟨a, b, c, f, t, rfl⟩
  let d := if a then SignType.pos else if b then .zero else .neg
  let o := if c then some f else none
  have pref := raw_boundary_prefix S p e rest [] v a b c f
  change Run controller 3 _ (emitNext S (p.move d) rest [] e o) at pref
  cases he : appendBit e o with
  | none =>
    simp only [emitNext, he] at pref
    exact ⟨_, pref.le (by simp), Or.inl ⟨Or.inl rfl, rfl⟩⟩
  | some e' =>
    simp only [emitNext, he] at pref
    cases rest with
    |
      nil =>
      have no :
        Run controller 1 ⟨some .nextOrHalt, false, metaS S (p.move d) e' [] []⟩
          ⟨some .reject, false, metaS S (p.move d) e' [] []⟩ :=
        Run.single rfl
      exact ⟨_, (pref.trans no).le (by simp), Or.inl ⟨Or.inl rfl, rfl⟩⟩
    | cons more rest =>
      cases more with
      |
        false =>
        have st :
          Run controller 1 ⟨some .nextOrHalt, false, metaS S (p.move d) e' (false :: rest) []⟩
            ⟨some (if e' = some false then .accept else .reject), false,
              metaS S (p.move d) e' rest []⟩ := by
          apply Run.single
          rcases e' with _ | (_ | _) <;> simp [controller, readMeta, constJump, metaS]
        refine ⟨_, (pref.trans st).le (by simp), Or.inl ⟨?_, rfl⟩⟩
        split <;> simp
      |
        true =>
        have start :
          Run controller 1 ⟨some .nextOrHalt, false, metaS S (p.move d) e' (true :: rest) []⟩
            ⟨some .loadNext, false, metaS S (p.move d) e' rest []⟩ :=
          by apply Run.single; simp [controller, readMeta, constJump]
        have pre := pref.trans start
        rcases unary_cut rest with hn | ⟨j, rem, rfl⟩
        · obtain ⟨w, T, hr, hd⟩ := load_no_end S (p.move d) e' [] rest.length false
          rw [← hn] at hr hd
          exact ⟨_, ((pre.le le_rfl).trans hr).mono (by simp; omega), Or.inl ⟨Or.inl rfl, hd⟩⟩
        · have g := load_state S (p.move d) e' [] j rem false
          simp only [List.append_nil] at g
          cases rem with
          | nil =>
            exact
              ⟨_, (pre.trans g).le (by simp [Clocked.cell, cnt]; omega),
                Or.inr ⟨_, _, _, rfl, cursor_size p d, by simp [Clocked.cell, cnt]; omega⟩⟩
          | cons x xs =>
            have no :
              Run controller 1
                ⟨some .collect, false,
                  metaS S (p.move d) e' (x :: xs) (List.replicate j true)⟩
                ⟨some .reject, false,
                  metaS S (p.move d) e' (x :: xs) (List.replicate j true)⟩ :=
              Run.single rfl
            exact
              ⟨_, ((pre.trans g).trans no).le (by simp [Clocked.cell, cnt]; omega),
                Or.inl ⟨Or.inl rfl, rfl⟩⟩

private theorem rejected_mono {b b' : ℕ} {s : CfgS} (hs : rejected b s) (h : b ≤ b') :
    rejected b' s := by obtain ⟨v, T, hr, hd⟩ := hs; exact ⟨v, T, hr.mono h, hd⟩
private theorem raw_entry_size {d : Code} {q k s a : ℕ} (hit : d.lookup q k = some (s, a)) :
    q + k + s + a < (Clocked.codeCells d).length := by
  rw [← Clocked.findEntry_entries] at hit
  change q + k + s + a < (Clocked.cells (Clocked.entryNums (Clocked.entries d))).length
  generalize Clocked.entries d = es at *
  induction es with
  | nil => simp [Clocked.findEntry] at hit
  | cons head es ih =>
    obtain ⟨i, j, h, v⟩ := head
    simp only [Clocked.findEntry] at hit
    have eq :
      Clocked.cells (Clocked.entryNums ((i, j, h, v) :: es)) =
        Clocked.cell i ++ Clocked.cell j ++ Clocked.cell h ++ Clocked.cell v ++
          Clocked.cells (Clocked.entryNums es) :=
      by simp [Clocked.cells, Clocked.entryNums, List.append_assoc]
    rw [eq]
    simp only [List.length_append, Clocked.cell, cnt, List.length_replicate,
      List.length_singleton]
    split at hit
    · obtain ⟨rfl, rfl⟩ := ‹i = q ∧ j = k›
      cases hit; omega
    · have := ih hit; omega

private def romTime (d : Code) (q k : ℕ) :=
  10 * (Clocked.codeCells d).length + q + 5 * k + 32
private theorem rom_total (d : Code) (q key : ℕ) (book rows word : List Bool) (v : Bool) :
    let start :=
      (⟨some (.lut .sc0), v, banks spare (tableRegs d q key) book [] [] [] rows [] word []⟩ :
        CfgS)
    rejected (romTime d q key) start ∨
      ∃ a < (Clocked.codeCells d).length,
        RunLe controller (romTime d q key) start
          ⟨some (.decode .copy), true,
            banks spare (tableRegs d 0 a) book [] [] [] rows [] word []⟩ := by
  cases hit : d.lookup q key with
  | none =>
    left; apply rejected_mono (rom_missing spare d q key v book rows word hit)
    simp [romTime, Clocked.stepTime, Lookup.query]; omega
  | some e =>
    rcases e with ⟨s, a⟩
    by_cases bad : s ≠ 0 ∨ a < 2
    · left; apply rejected_mono (rom_bad_action spare d q key s a v book rows word hit bad)
      simp [romTime, Clocked.stepTime, Lookup.query]; omega
    · push Not at bad
      rcases bad with ⟨rfl, ge⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ge
      have h : d.step (Lookup.query q key) = some (Lookup.query 0 j) := by
        simp [Code.step, Lookup.query, hit, show 2 + j = j + 2 by omega, Code.Cfg.act]
      obtain ⟨w, run⟩ := Clocked.step_run_of_step_eq_some h 0 v
      refine Or.inr ⟨j, by have := raw_entry_size hit; omega, ?_⟩
      apply
        (lookupReturn spare (d := d) (q := q) (key := key) (answer := j) book [] rows word
            run).mono
      simp [romTime, Clocked.stepTime, Lookup.query]; omega

private def editLayout (r : Clocked.K → List Bool) (book word : List Bool)
    (s : Fin 3 → List Bool) :=
  banks spare r book [] [] (s 2) (s 0) (s 1) word []
private theorem editLift {t : ℕ} {l l' : UpdateRow.BatchLab} {v w : Bool}
    {s s' : Fin 3 → List Bool} (h : RunLe UpdateRow.batch t ⟨some l, v, s⟩ ⟨some l', w, s'⟩)
    (r : Clocked.K → List Bool) (book word : List Bool) :
    RunLe controller t ⟨some (.edit l), v, editLayout spare r book word s⟩
      ⟨some (.edit l'), w, editLayout spare r book word s'⟩ := by
  apply ClosestValidityTools.embed_to edit_embeds h
  · intro j; fin_cases j <;> simp [editE, editSlot, editLayout, banks]
  · intro j; fin_cases j <;> simp [editE, editSlot, editLayout, banks]
  · intro j hj
    cases j with
    | rows => exact (hj 0 rfl).elim
    | result => exact (hj 1 rfl).elim
    | ops => exact (hj 2 rfl).elim
    | _ => rfl

private theorem edits_total (r : Clocked.K → List Bool) (book word : List Bool)
    (ps : List Parts) (ops : List Bool) (v : Bool) :
    let start :=
      (⟨some (.edit .select), v, banks spare r book [] [] ops (rowTape ps) [] word []⟩ : CfgS)
    let budget := 5 * (rowTape ps).length + 6
    rejected budget start ∨
      ∃ out tail w,
        kept ps out tail ops ∧
          RunLe controller budget start
            ⟨some (.tick .carry), w,
              banks spare r book [] [] tail (rowTape out) [] word []⟩ := by
  obtain ⟨⟨l, u, s⟩, h, fail | ⟨out, tail, hk, eq⟩⟩ := batch_total ps ops [] v
  · rcases fail with fl | ⟨fl, hleft⟩ <;> change l = _ at fl <;> subst l
    · have hr := editLift spare h r book word
      exact
        Or.inl ⟨u, _, (hr.trans ((Run.single rfl).le (Nat.le_refl 1))).mono (by omega), rfl⟩
    · have hr := editLift spare h r book word
      have hne : s 0 ≠ [] := hleft
      obtain ⟨b, bs, he⟩ := List.exists_cons_of_ne_nil hne
      have last :
        Run controller 1 ⟨some (.edit (.done true)), u, editLayout spare r book word s⟩
          ⟨some .reject, false, editLayout spare r book word s⟩ := by
        apply Run.single
        simp [controller, editLayout, banks, he, constJump]
      exact Or.inl ⟨false, _, (hr.trans (last.le le_rfl)).mono (by omega), rfl⟩
  · cases eq
    simp only [List.append_nil] at h
    let T := banks spare r book [] [] tail [] (rowTape out).reverse word []
    have hr := editLift spare h r book word
    have again :
      Run controller 1 ⟨some (.edit (.done true)), false, T⟩ ⟨some .restore, false, T⟩ :=
      Run.single rfl
    obtain ⟨w, hm⟩ :=
      Cslib.Complexity.ClosestValidityTools.move_run (M := controller) (a := Slot.result)
        (b := Slot.rows) (self := Label.restore) (next := .tick .carry) rfl (by decide) T
        false
    have changeS :
      update (update T .result []) .rows ((T .result).reverse ++ T .rows) =
        banks spare r book [] [] tail (rowTape out) [] word [] :=
      by funext j; cases j <;> simp [T, banks]
    rw [changeS] at hm
    have len : (T .result).length = (rowTape ps).length := by simpa [T, banks] using hk.1
    rw [len] at hm
    exact Or.inr ⟨out, tail, w, hk, (((hr.trans (again.le le_rfl)).trans hm).mono (by omega))⟩

private theorem collect_total {k : ℕ} (S : Slot → List Bool) (p : Fin k → Parts) (v : Bool)
    (ho : S .ops = []) (hs : S .stash = []) (empty : ∀ j, S (curSlot j) = []) :
    let ps := List.ofFn p
    let rs := rowTape ps
    let r := Lookup.rank (inputHead S, fun j => (p j).2.1)
    let n := (S (.rom .C)).length
    let cost :=
      1 + (scanCost ps + 1) + (rs.length + 1) +
        (2 * n + 2 + BoundedBinaryCursor.time n r.size + 1 +
          ((Computability.encodeNat r).length + 1))
    let start := (⟨some .collect, v, gs S rs [] []⟩ : CfgS)
    rejected cost start ∨
      (r < n ∧
        RunLe controller cost start
          ⟨some (.lut .sc0), false,
            update (gs S rs [] []) (.rom .H) (List.replicate r true)⟩) := by
  let r := Lookup.rank (inputHead S, fun j => (p j).2.1)
  let n := (S (.rom .C)).length
  by_cases fits : r < n
  · exact Or.inr ⟨fits, collected_for_lookup S p v ho hs empty fits⟩
  · left
    let ps := List.ofFn p
    let rs := rowTape ps
    let T := gs S rs [] (Computability.encodeNat r)
    have prep (j) :
      T (curSlot j) =
        if j = BoundedBinaryCursor.keyStack then Computability.encodeNat r else [] := by
      by_cases hj : j = BoundedBinaryCursor.keyStack
      · subst j; exact (gs_key _ _ _ _).trans (by simp)
      have ne : curSlot j ≠ keySlot := curE.inj.ne hj
      have a : curSlot j ≠ .rows := by cases j <;> simp [curSlot]
      have b : curSlot j ≠ .result := by cases j <;> simp [curSlot]
      simp [T, gs, ne, a, b, empty, hj]
    obtain ⟨w, scan⟩ := collect_rows S ps v ho
    change
      RunLe controller _ _
        ⟨some Label.makeFuel, w, gs S rs [] (gathered S (List.ofFn p))⟩ at scan
    rw [gather_key_for] at scan
    have cu := cursor_run T w r (by simpa [T, gs, keySlot] using hs) prep
    have notfit : ¬r < (T (.rom .C)).length := fits
    simp only [notfit, decide_false, Bool.false_eq_true, ↓reduceIte] at cu
    have exit :
      Run controller 1 ⟨some (.convertKey (.done false)), false, update T (.rom .H) []⟩
        ⟨some .reject, false, update T (.rom .H) []⟩ :=
      Run.single rfl
    refine ⟨false, _, ((scan.trans cu).trans (exit.le le_rfl)).mono ?_, rfl⟩
    change
      1 + (scanCost ps + 1) + (rs.length + 1) +
            (2 * n + 2 + BoundedBinaryCursor.time n r.size) +
          1 ≤
        1 + (scanCost ps + 1) + (rs.length + 1) +
          (2 * n + 2 + BoundedBinaryCursor.time n r.size + 1 +
            ((Computability.encodeNat r).length + 1))
    omega

private def curKey (p : Cursor) : Option Bool :=
  if p.wall then none else p.right.head?
private def loopBoard (aux : Slot → List Bool) (d : Code) (book : List Bool) (q : ℕ)
    (ps : List Parts) (p : Cursor) (e : Option Bool) (w : List Bool) :=
  banks (metaS aux p e [] []) (tableRegs d q 0) book [] [] [] (rowTape ps) [] w []

private theorem scan_size (ps : List Parts) : scanCost ps ≤ (rowTape ps).length := by
  induction ps with
  | nil => simp [scanCost, rowTape]
  | cons p ps ih =>
    simp only [scanCost, rowTape, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.length_append] at ih ⊢
    have hh : p.1.length + 1 + p.2.2.length + 1 ≤ (rowData p).length := by
      simp [rowData, UpdateRow.framed_size, UpdateRow.row]; omega
    omega

private theorem rank_bits_len (p : Cursor) (ps : List Parts) :
    let r := Lookup.rank (curKey p, fun j : Fin ps.length => (ps.get j).2.1)
    (Computability.encodeNat r).length = 2 * ps.length + 3 := by
  dsimp only
  rw [Lookup.binary_rank]
  simp only [Lookup.keyBits, List.length_append, List.length_reverse, List.length_singleton,
    List.flatMap_cons]
  have two (ls : List (Option Bool)) : (ls.flatMap Lookup.symBits).length = 2 * ls.length := by
    induction ls with
    | nil => rfl
    | cons b bs ih => simp [Lookup.symBits] at ih ⊢; omega
  simp only [two, List.length_ofFn, Lookup.symBits, List.length_cons, List.length_nil]
  omega

private def collectCost (d : Code) (p : Cursor) (ps : List Parts) :=
  let r := Lookup.rank (curKey p, fun j : Fin ps.length => (ps.get j).2.1)
  let n := (Clocked.codeCells d).length
  1 + (scanCost ps + 1) + ((rowTape ps).length + 1) +
    (2 * n + 2 + BoundedBinaryCursor.time n r.size + 1 +
      ((Computability.encodeNat r).length + 1))

private theorem board_collect (aux : Slot → List Bool) (d : Code) (book : List Bool) (q : ℕ)
    (ps : List Parts) (p : Cursor) (e : Option Bool) (w : List Bool) (v : Bool)
    (st : aux .stash = []) (hc : ∀ k, aux (.cur k) = []) :
    let r := Lookup.rank (curKey p, fun j : Fin ps.length => (ps.get j).2.1)
    let start := (⟨some .collect, v, loopBoard aux d book q ps p e w⟩ : CfgS)
    rejected (collectCost d p ps) start ∨
      (r < (Clocked.codeCells d).length ∧
        RunLe controller (collectCost d p ps) start
          ⟨some (.lut .sc0), false,
            banks (metaS aux p e [] []) (tableRegs d q r) book [] [] [] (rowTape ps) [] w
              []⟩) := by
  let S := loopBoard aux d book q ps p e w
  let r := Lookup.rank (curKey p, fun j : Fin ps.length => (ps.get j).2.1)
  have a : ∀ k, S (curSlot k) = [] := by
    intro k
    cases k <;>
      simp [S, loopBoard, banks, curSlot, metaS, hc, tableRegs, Clocked.stk, Lookup.query,
        cnt]
  have h := collect_total S ps.get v rfl st a
  have he : inputHead S = curKey p := by
    cases hh : p.wall <;> simp [S, inputHead, metaS, loopBoard, banks, hh, curKey]
  simp only [List.ofFn_get, he] at h
  have same : gs S (rowTape ps) [] [] = S := by
    funext i
    cases i with
    | cur k =>
      by_cases eq : k = BoundedBinaryCursor.keyStack <;>
        simp_all [gs, keySlot, S, loopBoard, metaS, banks]
    | _ => rfl
  rw [same] at h
  rcases h with hr | ⟨hk, hr⟩
  · exact Or.inl hr
  · refine Or.inr ⟨hk, ?_⟩
    have hq :
      update S (.rom .H) (List.replicate r true) =
        banks (metaS aux p e [] []) (tableRegs d q r) book [] [] [] (rowTape ps) [] w [] := by
      funext i
      cases i with
      | rom j => cases j <;> rfl
      | _ => rfl
    rw [← hq]
    exact hr

private theorem collect_budget {d : Code} {p : Cursor} {ps : List Parts} {n : ℕ}
    (hc : (Clocked.codeCells d).length ≤ n) (hk : ps.length ≤ n) :
    collectCost d p ps ≤
      2 * (rowTape ps).length + BoundedBinaryCursor.time n (2 * n + 3) + 4 * n + 12 := by
  let r := Lookup.rank (curKey p, fun j : Fin ps.length => (ps.get j).2.1)
  have bits := rank_bits_len p ps
  change (Computability.encodeNat r).length = 2 * ps.length + 3 at bits
  have size : r.size ≤ 2 * n + 3 := by
    rw [← MetaMathlibExt.BinaryNatEncoding.length_encodeNat]; omega
  have tb :
    BoundedBinaryCursor.time (Clocked.codeCells d).length r.size ≤
      BoundedBinaryCursor.time n (2 * n + 3) :=
    by unfold BoundedBinaryCursor.time BoundedBinaryCursor.roundTime; gcongr
  change
    1 + (scanCost ps + 1) + ((rowTape ps).length + 1) +
        (2 * (Clocked.codeCells d).length + 2 +
              BoundedBinaryCursor.time (Clocked.codeCells d).length r.size +
            1 +
          ((Computability.encodeNat r).length + 1)) ≤
      _
  have := scan_size ps; omega

private theorem payload_size (entries : List (List Bool)) {i : ℕ} {x : List Bool}
    (h : entries[i]? = some x) : x.length ≤ (IndexedLookup.frames entries).length := by
  have hx := List.mem_of_getElem? h
  clear h
  induction entries with
  | nil => simp at hx
  | cons a l ih =>
    simp only [IndexedLookup.frames, List.map_cons, List.flatten_cons, List.length_append,
      length_delimit] at *
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

-- The segment budget bounds one iteration; it is not a bound on total running time.
private def phaseBudget (n width wlen : ℕ) :=
  2 * width + BoundedBinaryCursor.time n (2 * n + 3) + 4 * n + 12 + (16 * n + 32) +
          (6 * n + 5) +
        (5 * width + 6) +
      (2 * wlen + 3) +
    (n + 8)
private def remaining (w : List Bool) :=
  2 ^ w.length - bitsVal w
-- One simulation iteration, with a decreasing rank on every continuation.
private structure Board where
  q : ℕ
  ps : List Parts
  p : Cursor
  e : Option Bool
  w : List Bool
private def Board.store (f : Board) (aux : Slot → List Bool) (d : Code) (book : List Bool) :=
  loopBoard aux d book f.q f.ps f.p f.e f.w
private def Board.succ (a b : Board) (n : ℕ) :=
  b.q ≤ n ∧
    b.ps.length = a.ps.length ∧
      (rowTape b.ps).length = (rowTape a.ps).length ∧
        b.p.left.length + b.p.right.length = a.p.left.length + a.p.right.length ∧
          b.w.length = a.w.length ∧ remaining b.w < remaining a.w
private def disposition (aux : Slot → List Bool) (d : Code) (book : List Bool) (f : Board)
    (n : ℕ) (z : CfgS) :=
  ((z.l = some .reject ∨ z.l = some .accept) ∧ z.stk .decision = aux .decision) ∨
    ∃ g : Board, f.succ g n ∧ z = ⟨some .collect, false, g.store aux d book⟩

private theorem one_iteration (n : ℕ) (aux : Slot → List Bool) (d : Code)
    (entries : List (List Bool)) (f : Board) (v : Bool) (hs : aux .stash = [])
    (hcur : ∀ j, aux (.cur j) = []) (hc : (Clocked.codeCells d).length ≤ n)
    (hb : (IndexedLookup.frames entries).length ≤ n) (hq : f.q ≤ n) (hk : f.ps.length ≤ n) :
    let B := phaseBudget n (rowTape f.ps).length f.w.length
    let book := IndexedLookup.frames entries
    ∃ z,
      RunLe controller B ⟨some .collect, v, f.store aux d book⟩ z ∧
        disposition aux d book f n z := by
  let book := IndexedLookup.frames entries
  let width := (rowTape f.ps).length
  let cost := phaseBudget n width f.w.length
  let start := (⟨some .collect, v, f.store aux d book⟩ : CfgS)
  let target := disposition aux d book f n
  change ∃ z, RunLe controller cost start z ∧ target z
  have fail {s : CfgS} {a b : ℕ} (h : RunLe controller a start s)
    (hd : s.stk .decision = aux .decision) (r : rejected b s) (le : a + b ≤ cost) :
    ∃ z, RunLe controller cost start z ∧ target z := by
    obtain ⟨v', T, ret, eq⟩ := r
    exact ⟨_, (h.trans ret).mono le, Or.inl ⟨Or.inl rfl, eq.trans hd⟩⟩
  let A := collectCost d f.p f.ps
  let r := Lookup.rank (curKey f.p, fun j : Fin f.ps.length => (f.ps.get j).2.1)
  let sp := metaS aux f.p f.e [] []
  have ha : A ≤ 2 * width + BoundedBinaryCursor.time n (2 * n + 3) + 4 * n + 12 :=
    collect_budget hc hk
  obtain stop | ⟨fit, one⟩ := board_collect aux d book f.q f.ps f.p f.e f.w v hs hcur
  · exact
      fail (RunLe.refl 0 start) rfl stop
        (by dsimp only [cost, phaseBudget]; change 0 + A ≤ _; omega)
  let R := romTime d f.q r
  have hr : R ≤ 16 * n + 32 := by
    change r < _ at fit
    dsimp only [R, romTime]; omega
  obtain stop | ⟨a, ha', two⟩ := rom_total sp d f.q r book (rowTape f.ps) f.w false
  · exact fail one rfl stop (by change A + R ≤ cost; dsimp only [cost, phaseBudget]; omega)
  let regs := tableRegs d 0 a
  let D := 5 * book.length + a + 5
  have hd : D ≤ 6 * n + 5 := by dsimp only [D, book]; omega
  have first := one.trans two
  cases he : entries[a]? with
  | none =>
    exact
      fail first rfl
        (book_missing sp regs entries a (rowTape f.ps) f.w true
          (List.getElem?_eq_none_iff.mp he) rfl)
        (by change A + R + D ≤ cost; dsimp only [cost, phaseBudget]; omega)
  | some ops =>
    have opBound : ops.length ≤ n := (payload_size entries he).trans hb
    have three := joined_decode sp regs entries a ops (rowTape f.ps) f.w true he rfl
    have toEdit := first.trans three
    let regs' := update regs .H []
    have reset : regs' = tableRegs d 0 0 := by funext j; cases j <;> rfl
    obtain stop | ⟨ps', tail, w, hkept, h₄⟩ := edits_total sp regs' book f.w f.ps ops false
    · exact
        fail toEdit rfl stop
          (by
            change A + R + D + (5 * width + 6) ≤ cost; dsimp only [cost, phaseBudget]
            omega)
    have toTick := toEdit.trans h₄
    cases tick : BinaryClock.bump f.w with
    | none =>
      exact
        fail toTick rfl (overflow_reject sp regs' book tail (rowTape ps') f.w w tick)
          (by
            change A + R + D + (5 * width + 6) + (2 * f.w.length + 3) ≤ cost
            dsimp only [cost, phaseBudget]; omega)
    | some w' =>
      have h₅ := joined_tick sp regs' book tail (rowTape ps') f.w w' w tick
      have toMeta := toTick.trans h₅
      let mid := banks aux (tableRegs d 0 0) book [] [] [] (rowTape ps') [] w' []
      have mEq :
        banks sp regs' book [] [] tail (rowTape ps') [] w' [] = metaS mid f.p f.e tail [] := by
        rw [reset]; funext i
        cases i with
        | rom j => cases j <;> rfl
        | _ => rfl
      rw [mEq] at toMeta
      obtain ⟨z, h₆, exit | ⟨p', e', q', zEq, pEq, qLe⟩⟩ := meta_total mid f.p f.e tail false
      all_goals
        refine ⟨z, ((toMeta.trans h₆).mono ?_), ?_⟩
        · change A + R + D + (5 * width + 6) + (2 * f.w.length + 3) + (tail.length + 8) ≤ cost
          dsimp only [cost, phaseBudget]; have := hkept.2.2; omega
      · exact Or.inl exit
      · let g : Board := ⟨q', ps', p', e', w'⟩
        have spec := BinaryClock.bump_spec f.w
        rw [tick] at spec
        refine
          Or.inr
            ⟨g,
              ⟨qLe.trans (hkept.2.2.trans opBound), hkept.2.1, hkept.1, pEq, spec.1,
                BinaryClock.remaining_decreases tick⟩,
              ?_⟩
        rw [zEq]
        congr 1
        funext i
        cases i with
        | rom j => cases j <;> rfl
        | _ => rfl

-- Physical space accounting for a sequence of bounded stack runs.
namespace BoundedCompiler

open Turing Function Cslib.Complexity.TM2ToMultiTape Cslib.Complexity.ClosestWorkTape

-- At a stack boundary the occupied portion of the physical tape starts at coordinate zero.
private def Extent (h : ℤ) (t : ℤ → Option Bool) :=
  0 ≤ h ∧ ∀ z, t z ≠ none ↔ 0 ≤ z ∧ z < h

private theorem extent_push {h : ℤ} {t : ℤ → Option Bool} (H : Extent h t) (b : Bool) :
    Extent (h + 1) (update t h (some b)) := by
  refine ⟨by have := H.1; omega, fun z => ?_⟩
  by_cases hz : z = h
  · subst z; simp [H.1]
  · rw [update_of_ne hz, H.2]
    omega

private theorem extent_pop {h : ℤ} {t : ℤ → Option Bool} (H : Extent (h + 1) t)
    (b : t h ≠ none) : Extent h (update t h none) := by
  refine ⟨((H.2 h).mp b).1, fun z => ?_⟩
  by_cases hz : z = h
  · subst z; simp
  · rw [update_of_ne hz, H.2]
    omega

private theorem extent_length {h : ℤ} {t : ℤ → Option Bool} {s : List Bool} (H : Extent h t)
    (W : Holds s h t) : h = s.length := by
  have high := W.below s.length
  rw [List.getElem?_eq_none (by rfl)] at high
  have hi : h ≤ s.length := by
    by_contra! hc
    exact (H.2 _ |>.mpr ⟨by omega, by omega⟩) high
  by_cases he : s.length = 0
  · have := H.1
    omega
  · have low := W.below (s.length - 1)
    have hl : t (h - (s.length - 1 : ℕ) - 1) ≠ none := by
      rw [low, List.getElem?_eq_getElem (by omega)]
      simp
    have hz := ((H.2 _).mp hl).1
    omega

private abbrev Offset (k : ℕ) :=
  Fin k → ℤ
private def flat {k : ℕ} : Offset k := fun _ => 0
private def lower {k : ℕ} (i : Fin k) : Offset k := fun j => if j = i then 1 else 0
private def shifted {k : ℕ} {Q : Type} {x : List Bool} (c : Cfg k Bool Q x) (s : Offset k) :=
  ∀ i, Extent (c.workTapePos i + s i) (c.workTapes i)

private def effective {k : ℕ} {L V : Type} (out : Fin k) : Control k L V → Offset k
  | .read (.peek i ..) _ | .read (.pop i ..) _ => lower i
  | .emit => lower out
  | _ => flat

private def afterWrite (w : Option (Option Bool)) (t : ℤ → Option Bool) (h : ℤ) :=
  match w with
  | none => t
  | some s => update t h s

private theorem action_extent {k : ℕ} {Q : Type} {x : List Bool} {c : Cfg k Bool Q x}
    {a b : Offset k} (i : Fin k) (w : Option (Option Bool)) (m d : SignType) (o : Option Bool)
    (next : Option Q) (H : shifted c a) (hother : ∀ j ≠ i, a j = b j)
    (hi :
      Extent (c.workTapePos i + m.cast + b i)
        (afterWrite w (c.workTapes i) (c.workTapePos i))) :
    shifted ((⟨d, workAction i w m, o, next⟩ : Action k Bool Q).apply c) b := by
  intro j
  by_cases eq : j = i
  · subst j
    cases w <;> simpa [Action.apply, workAction, afterWrite] using hi
  · simpa [Action.apply, workAction, update_of_ne eq, eq, ← hother j eq] using H j

section
variable {k : ℕ} {Q : Type} {x : List Bool} {c : Cfg k Bool Q x}

private theorem push_at (i : Fin k) (b : Bool) (next : Option Q) (d : SignType)
    (h : shifted c flat) :
    shifted ((⟨d, workAction i (some (some b)) .pos, none, next⟩ : Action k Bool Q).apply c)
      flat := by
  apply action_extent i _ _ _ _ _ h (fun _ _ => rfl)
  simpa [flat, afterWrite, SignType.cast] using extent_push (by simpa [flat] using h i) b

private theorem go_below (i : Fin k) (next : Option Q) (h : shifted c flat) :
    shifted ((⟨0, workAction i none .neg, none, next⟩ : Action k Bool Q).apply c) (lower i) := by
  apply action_extent i _ _ _ _ _ h (fun j hj => by simp [flat, lower, hj])
  simpa [flat, lower, afterWrite, SignType.cast] using h i

private theorem go_back (i : Fin k) (next : Option Q) (h : shifted c (lower i)) :
    shifted ((⟨0, workAction i none .pos, none, next⟩ : Action k Bool Q).apply c) flat := by
  apply action_extent i _ _ _ _ _ h (fun j hj => by simp [flat, lower, hj])
  simpa [flat, lower, afterWrite, SignType.cast] using h i

private theorem remove_at (i : Fin k) (b : Bool) (out : Option Bool) (next : Option Q)
    (h : shifted c (lower i)) (hs : c.workTapeSymbols i = some b) :
    shifted ((⟨0, workAction i (some none) 0, out, next⟩ : Action k Bool Q).apply c) flat := by
  apply action_extent i _ _ _ _ _ h (fun j hj => by simp [flat, lower, hj])
  have hpos : c.workTapes i (c.workTapePos i) ≠ none := by
    change c.workTapeSymbols i ≠ none
    simp [hs]
  simpa [flat, afterWrite] using extent_pop (by simpa [lower] using h i) hpos

private theorem do_pop (i : Fin k) (next : Option Q) (h : shifted c (lower i)) :
    shifted
      ((⟨0,
              workAction i (finishPop (c.workTapeSymbols i)).1
                (finishPop (c.workTapeSymbols i)).2,
              none, next⟩ :
            Action k Bool Q).apply
        c)
      flat := by
  cases hs : c.workTapeSymbols i with
  | none => exact go_back i next h
  | some b => exact remove_at i b none next h hs

private theorem idle_at (q : Option Q) (h : shifted c flat) :
    shifted ((jump q).apply c) flat := by simpa [shifted, flat, jump, Action.apply] using h

end

private theorem tr_extent {k : ℕ} {L V : Type} (M : L → Stmt k L V) (start : L) (u : V)
    (iIn iOut : Fin k) {x : List Bool} (c : Cfg k Bool (Control k L V) x)
    (q q' : Control k L V) (h : shifted c (effective iOut q))
    (hs : (tr M start u iIn iOut q c.inputSymbol c.workTapeSymbols).state = some q') :
    shifted ((tr M start u iIn iOut q c.inputSymbol c.workTapeSymbols).apply c)
      (effective iOut q') := by
  cases q with
  | scan =>
    cases hi : c.inputSymbol <;> simp [tr, hi, jump] at hs <;> subst q' <;>
      simpa [tr, hi, effective, shifted, Action.apply, jump] using h
  | copy =>
    cases hi : c.inputSymbol with
    | none => simp only [tr, hi, jump, Option.some.injEq] at hs; subst q'; exact idle_at _ h
    | some b =>
      simp [tr, hi] at hs; subst q'
      simpa [tr, hi, effective] using push_at iIn b (some (.copy : Control k L V)) .neg h
  | flush =>
    simp only [tr, SignType.neg_eq_neg_one, Option.some.injEq] at hs; subst q'
    exact go_below iOut _ h
  | emit =>
    cases hw : c.workTapeSymbols iOut with
    | none => simp [tr, hw, jump] at hs
    | some b =>
      simp [tr, hw] at hs; subst q'
      simpa [tr, hw, effective] using
        remove_at iOut b (some b) (some (.flush : Control k L V)) h hw
  | eval st v =>
    cases st <;>
          simp only [tr, jump, SignType.pos_eq_one, SignType.neg_eq_neg_one,
            Option.some.injEq, cond_eq_ite] at hs <;>
        subst q' <;>
      simp only [tr, effective]
    case push i f s => exact push_at i (f v) _ 0 h
    case peek i f s => exact go_below i _ h
    case pop i f s => exact go_below i _ h
    all_goals exact idle_at _ h
  | read st v =>
    cases st <;>
          simp only [tr, jump, SignType.pos_eq_one, Option.some.injEq, reduceCtorEq] at hs <;>
        subst q' <;>
      simp only [tr, effective]
    case peek i f s => exact go_back i _ h
    case pop i f s => exact do_pop i _ h

section Runtime
variable {k : ℕ} {L V : Type} (M : L → Stmt k L V) (start : L) (u : V) (iIn iOut : Fin k)
local notation "tm" => machine M start u iIn iOut
variable {x : List Bool}

private def Good (out : Fin k) (c : Cfg k Bool (Control k L V) x) : Prop :=
  ∀ q, c.state = some q → shifted c (effective out q)

private theorem good_step (c : Cfg k Bool (Control k L V) x) (hc : Good iOut c) :
    Good iOut ((tm).step c) := by
  intro q' hq'
  cases hq : c.state with
  | none => rw [MultiTapeTM.step_of_halt hq] at hq' ⊢; exact hc _ hq'
  | some q =>
    have hstep :
      (tm).step c = (tr M start u iIn iOut q c.inputSymbol c.workTapeSymbols).apply c := by
      rw [machine, MultiTapeTM.step_of_state hq, MultiTapeTM.tr_ofTr]
    rw [hstep] at hq' ⊢
    exact tr_extent M start u iIn iOut c q q' (hc q hq) hq'

private theorem good_run (c : Cfg k Bool (Control k L V) x) (hc : Good iOut c) (t : ℕ) :
    Good iOut ((tm).runFrom c t) := by
  induction t with
  | zero => exact hc
  | succ t ih => rw [MultiTapeTM.runFrom_succ]; exact good_step M start u iIn iOut _ ih

private theorem good_init (x : List Bool) : Good iOut ((tm).initCfg x) := by
  intro q eq
  change some Control.scan = some q at eq
  cases Option.some.inj eq
  intro i
  simp [Extent, effective, flat, machine, Cfg.init]

private theorem head_eq_stack_height {c : Cfg k Bool (Control k L V) x} {d : StackCfg k L V}
    (hc : Good iOut c) (rep : Represents M d c) (i : Fin k) :
    c.workTapePos i = (d.stk i).length := by
  have hv := hc _ rep.1 i
  apply extent_length _ (rep.2 i)
  cases h : d.l <;> simpa [h, entry, effective, flat] using hv

end Runtime

private theorem pos_within_time {k : ℕ} {Q : Type} {x : List Bool} (tm : MultiTapeTM k Bool Q)
    (c : Cfg k Bool Q x) (i : Fin k) (t : ℕ) :
    c.workTapePos i - (t : ℤ) ≤ (tm.runFrom c t).workTapePos i ∧
      (tm.runFrom c t).workTapePos i ≤ c.workTapePos i + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [MultiTapeTM.runFrom_succ]
    let z := tm.runFrom c t
    have one : |(tm.step z).workTapePos i - z.workTapePos i| ≤ 1 := by
      cases h : z.state with
      | none => simp [MultiTapeTM.step_of_halt h]
      | some q => rw [MultiTapeTM.step_of_state h]; apply workTapePos_apply_le
    have h := abs_le.mp one
    dsimp only [z] at h
    push_cast
    omega

-- The number of segments is unrestricted. Each segment starts at a represented stack boundary
-- and has its own bound B; tape positions at boundaries are bounded by S, not by elapsed time.
private inductive Segments {k : ℕ} {L V : Type} (M : L → Stmt k L V) (S B : ℕ) :
    StackCfg k L V → StackCfg k L V → Prop
  | stop (a : StackCfg k L V) (bounded : ∀ i, (a.stk i).length ≤ S) : Segments M S B a a
  |
  cons {a b c : StackCfg k L V} (bounded : ∀ i, (a.stk i).length ≤ S)
    (seg : MetaMathlibExt.TM2Program.RunLe M B a b) (rest : Segments M S B b c) :
    Segments M S B a c

private theorem segments_run {k : ℕ} {L V : Type} [Fintype L] (M : L → Stmt k L V) (start : L)
    (u : V) (iIn iOut : Fin k) {x : List Bool} {S B : ℕ} {a b : StackCfg k L V}
    (h : Segments M S B a b) (z : Cfg k Bool (Control k L V) x) (hg : Good iOut z)
    (hz : Represents M a z) :
    let tm := machine M start u iIn iOut
    ∃ t,
      Represents M b (tm.runFrom z t) ∧
        (tm.runFrom z t).output = z.output ∧
          ∀ j ≤ t, ∀ i, ((tm.runFrom z j).workTapePos i).natAbs ≤ S + cycleBound M * B := by
  let tm := machine M start u iIn iOut
  induction h generalizing z with
  | stop a ha =>
    refine ⟨0, hz, rfl, fun j hj i => ?_⟩
    obtain rfl : j = 0 := by omega
    change (z.workTapePos i).natAbs ≤ _
    rw [head_eq_stack_height M iOut hg hz i]
    exact (ha i).trans (Nat.le_add_right _ _)
  | @cons a b c ha seg rest
    ih =>
    obtain ⟨t, ht, rep, out⟩ := run_le M start u iIn iOut seg z hz
    obtain ⟨n, rep', out', fence⟩ :=
      ih (tm.runFrom z t) (good_run M start u iIn iOut z hg t) rep
    refine ⟨t + n, ?_, ?_, fun j hj i => ?_⟩
    · rw [MultiTapeTM.runFrom_add]; exact rep'
    · rw [MultiTapeTM.runFrom_add]; exact out'.trans out
    · by_cases he : j ≤ t
      · have hp := pos_within_time tm z i j
        have hi := ha i
        rw [head_eq_stack_height M iOut hg hz i] at hp
        change ((tm.runFrom z j).workTapePos i).natAbs ≤ _
        omega
      · rw [show j = t + (j - t) by omega, MultiTapeTM.runFrom_add]
        exact fence _ (by omega) i

private theorem runsInSpace_of_window {k : ℕ} {Q : Type} {x : List Bool}
    {tm : MultiTapeTM k Bool Q} {w : ℕ}
    (h : ∀ t i, ((tm.runFrom (tm.initCfg x) t).workTapePos i).natAbs ≤ w) :
    tm.RunsInSpace x (k * (2 * w + 1)) := by
  intro p
  apply MultiTapeNTM.RunPath.InWindow.space_le (p := p.toRunPath) (s := w)
  rintro c ⟨j, rfl⟩ i
  rw [MultiTapeTM.runPath_apply_eq_runFrom, p.head_eq]
  exact mem_window.mpr (h _ i)

private theorem final_sizes {k : ℕ} {L V : Type} {M : L → Stmt k L V} {S B : ℕ}
    {a b : StackCfg k L V} (h : Segments M S B a b) : ∀ i, (b.stk i).length ≤ S := by
  induction h with
  | stop _ hb => exact hb
  | cons _ _ _ ih => exact ih

-- One finite-state machine works for all inputs and all space certificates.
private theorem compile_space {k : ℕ} {L V : Type} [Fintype L] [Finite V] (M : L → Stmt k L V)
    (start : L) (u : V) (iIn iOut : Fin k) :
    ∃ (N : ℕ) (tm : MultiTapeTM k Bool (Fin N)),
      ∀ (x out : List Bool) (S B : ℕ) (endCfg : StackCfg k L V),
        Segments M S B ⟨some start, u, loaded iIn x⟩ endCfg →
          endCfg.l = none →
            endCfg.stk iOut = out →
              ∃ t,
                tm.ComputesInTimeAndSpace x out t
                  (k *
                    (2 * (2 * x.length + 2 + S + cycleBound M * B + (2 * out.length + 2)) +
                      1)) := by
  let inst := Fintype.ofFinite (Live M)
  let e := @Fintype.equivFin (Live M) inst
  let f := finMachine M start u iIn iOut e
  let m := machine M start u iIn iOut
  refine ⟨_, f, ?_⟩
  intro x out S B d seg hd hout
  let A := x.length + 1 + (x.length + 1)
  let Z := 2 * out.length + 2
  let W := 2 * x.length + 2 + S + cycleBound M * B + Z
  let c₀ := m.initCfg x
  let c₁ := m.runFrom c₀ A
  obtain ⟨h₁, o₁⟩ := load_input M start u iIn iOut (input := x)
  have good₁ : Good iOut c₁ :=
    good_run M start u iIn iOut _ (good_init M start u iIn iOut x) _
  obtain ⟨t, h₂, o₂, hwin⟩ := segments_run M start u iIn iOut seg c₁ good₁ h₁
  let c₂ := m.runFrom c₁ t
  have good₂ : Good iOut c₂ := good_run M start u iIn iOut _ good₁ _
  have hflush : c₂.state = some .flush := by
    rw [show c₂.state = some (entry M d.l d.var) from h₂.1, hd]
    rfl
  obtain ⟨hh, ho⟩ := flush_output M start u iIn iOut _ out c₂ hflush h₂.2 hout
  let time := A + t + Z
  have hlast : m.runFrom c₀ time = m.runFrom c₂ Z := by
    rw [show time = (A + t) + Z from rfl, MultiTapeTM.runFrom_add,
      MultiTapeTM.runFrom_add c₀ A t]
  have hhalt : (m.runFrom c₀ time).Halted := hlast ▸ hh
  have wprefix (j : ℕ) (hj : j ≤ time) (i : Fin k) :
    ((m.runFrom c₀ j).workTapePos i).natAbs ≤ W := by
    by_cases ha : j ≤ A
    · have h := pos_within_time m c₀ i j
      have h₀ : c₀.workTapePos i = 0 := rfl
      rw [h₀] at h
      dsimp only [W, A] at *
      omega
    by_cases hb : j ≤ A + t
    · rw [show j = A + (j - A) by omega, MultiTapeTM.runFrom_add]
      exact (hwin (j - A) (by omega) i).trans (by dsimp [W]; omega)
    · rw [show j = (A + t) + (j - (A + t)) by omega, MultiTapeTM.runFrom_add,
        MultiTapeTM.runFrom_add c₀ A t]
      have pos := pos_within_time m c₂ i (j - (A + t))
      rw [head_eq_stack_height M iOut good₂ h₂ i] at pos
      have hi := final_sizes seg i
      change ((m.runFrom c₂ (j - (A + t))).workTapePos i).natAbs ≤ W
      dsimp only [time, W] at *
      omega
  have allpos (j : ℕ) (i : Fin k) : ((m.runFrom c₀ j).workTapePos i).natAbs ≤ W := by
    rcases le_total j time with hj | hj
    · exact wprefix j hj i
    · rw [MultiTapeTM.runFrom_eq_of_halt m c₀ hj hhalt]
      exact wprefix time le_rfl i
  have sync (j : ℕ) : forgetCfg M e (f.runFrom (f.initCfg x) j) = m.runFrom c₀ j :=
    forget_run M start u iIn iOut e x j
  have hf : (f.runFrom (f.initCfg x) time).Halted := by
    have h := congrArg Cfg.state (sync time)
    rw [hhalt] at h
    exact Option.map_eq_none_iff.mp h
  refine
    ⟨time, ⟨time, hf, ?_⟩, MultiTapeTM.runsInTime_of_halted hf,
      runsInSpace_of_window (w := W) ?_⟩
  · calc
      _ = (m.runFrom c₀ time).output := congrArg Cfg.output (sync time)
      _ = out := by rw [hlast, ho, show c₂.output = [] from o₂.trans o₁, List.nil_append]
  · intro j i
    simpa only [← sync j, forgetCfg, Cfg.mapState_workTapePos] using allpos j i

private theorem quadratic_of_segments {k : ℕ} {L V : Type} [Finite L] [Finite V]
    (M : L → Stmt k L V) (start : L) (u : V) (iIn iOut : Fin k) (P : Set (List Bool))
    (s b : ℕ)
    (trace :
      ∀ x : List Bool,
        ∃ d,
          Segments M (s * (x.length ^ 2 + 1)) (b * (x.length ^ 2 + 1))
              ⟨some start, u, loaded iIn x⟩ d ∧
            d.l = none ∧ d.stk iOut = [MultiTapeTM.indicator P x]) :
    P ∈ Cslib.Turing.MultiTapeTM.DSPACE (fun n => n ^ 2) := by
  classical
  let finiteControl : Fintype L := Fintype.ofFinite L
  obtain ⟨N, tm, comp⟩ := compile_space M start u iIn iOut
  let C := k * (17 + 2 * s + 2 * cycleBound M * b)
  have h (x : List Bool) :
    ∃ t, tm.ComputesInTimeAndSpace x [MultiTapeTM.indicator P x] t (C * x.length ^ 2 + C) := by
    obtain ⟨d, path, hh, out⟩ := trace x
    obtain ⟨t, hc, ht, hs⟩ := comp x [MultiTapeTM.indicator P x] _ _ d path hh out
    refine ⟨t, hc, ht, hs.mono ?_⟩
    let n := x.length
    have hn : n ≤ n ^ 2 + 1 := by cases n <;> simp [pow_two, Nat.succ_mul]; omega
    calc
      _ ≤
          k *
            (2 *
                (2 * (n ^ 2 + 1) + 2 + s * (n ^ 2 + 1) + cycleBound M * (b * (n ^ 2 + 1)) +
                  4) +
              1) := by
        apply Nat.mul_le_mul_left
        dsimp only [n] at hn ⊢
        simp only [List.length_singleton, Nat.reduceMul, Nat.reduceAdd]
        omega
      _ ≤ C * n ^ 2 + C := by dsimp [C]; ring_nf; omega
  choose T hT using h
  let time n := Finset.univ.sup fun x : Fin n → Bool => T (List.ofFn x)
  refine
    Cslib.Turing.MultiTapeTM.mem_DSPACE_iff.mpr
      ⟨C, C, k, Fin N, inferInstance, tm, fun x => (hT x).1, fun x => (hT x).2.2, time,
        fun x => (hT x).2.1.mono ?_⟩
  simpa only [List.ofFn_get] using
    Finset.le_sup (f := fun w : Fin x.length → Bool => T (List.ofFn w))
      (Finset.mem_univ x.get)

end BoundedCompiler

private def stmtCost : Cmd → ℕ
  | .push _ _ k | .pop _ _ k | .peek _ _ k | .load _ k => stmtCost k + 1
  | .branch _ t f => max (stmtCost t) (stmtCost f) + 1
  | .goto _ | .halt => 1
private def maxCost :=
  Finset.univ.sup (fun l => stmtCost (controller l))
private def small (S : Slot → List Bool) (B : ℕ) :=
  ∀ i, (S i).length ≤ B

private theorem stmt_growth (st : Cmd) (S : Slot → List Bool) (v : Bool) (n : ℕ)
    (good : small S n) : small (TM2.stepAux st v S).stk (n + stmtCost st) := by
  induction st generalizing S v n with
  | push i f st ih =>
    have h : small (update S i (f v :: S i)) (n + 1) := by
      intro j; by_cases eq : j = i
      · subst j; simpa using good i
      · simpa [update_of_ne eq] using (good j).trans (Nat.le_succ _)
    intro j; have := ih _ v (n + 1) h j
    simpa [Nat.add_assoc, Nat.add_comm 1, stmtCost] using this
  | pop i f st ih =>
    have h : small (update S i (S i).tail) n := by
      intro j; by_cases eq : j = i
      · subst j; simp; have := good i; omega
      · simpa [eq] using good j
    intro j; exact (ih _ _ _ h j).trans (by simp [stmtCost])
  | peek i f st ih
  | load f st ih => intro j; exact (ih _ _ _ good j).trans (by simp [stmtCost])
  | branch f t k ih jh =>
    cases h : f v <;>
        simp only [TM2.stepAux, h, Bool.cond_false, Bool.cond_true, stmtCost] <;>
      intro j
    · exact (jh _ v _ good j).trans (by omega)
    · exact (ih _ v _ good j).trans (by omega)
  | goto
  | halt => intro j; exact (good j).trans (Nat.le_add_right _ _)

private theorem run_growth {t : ℕ} {a b : CfgS} (h : RunLe controller t a b) {N : ℕ}
    (ha : small a.stk N) : small b.stk (N + maxCost * t) := by
  obtain ⟨m, hm, hr⟩ := h
  suffices h : small b.stk (N + maxCost * m) from fun j => (h j).trans (by gcongr)
  clear hm
  induction m generalizing a N with
  | zero => change some a = some b at hr; cases Option.some.inj hr; simpa using ha
  | succ m ih =>
    unfold Run at hr
    rw [Function.iterate_succ_apply] at hr
    rcases a with ⟨l, v, S⟩
    cases l with
    | none =>
      change (flip bind (TM2.step controller))^[m] none = some b at hr
      rw [iter_none] at hr; contradiction
    | some l =>
      have first := stmt_growth (controller l) S v N ha
      have last := ih first hr
      intro j
      have hj := last j
      have per : stmtCost (controller l) ≤ maxCost := by
        have h := Finset.le_sup (f := fun i : Label => stmtCost (controller i)) (Finset.mem_univ l)
        exact h
      rw [Nat.mul_succ]; omega

private def dataLimit (n : ℕ) :=
  10 * (n ^ 2 + 1)
private def loopLimit (n : ℕ) :=
  200 * (n ^ 2 + 1)
private theorem cycle_budget {n : ℕ} {ps : List Parts} {w : List Bool}
    (rows : (rowTape ps).length ≤ dataLimit n) (clock : w.length ≤ dataLimit n) :
    phaseBudget n (rowTape ps).length w.length ≤ loopLimit n := by
  calc
    _ ≤ phaseBudget n (dataLimit n) (dataLimit n) := by unfold phaseBudget; gcongr
    _ ≤ _ := by
      unfold phaseBudget loopLimit dataLimit BoundedBinaryCursor.time
        BoundedBinaryCursor.roundTime
      have hh : n ≤ n ^ 2 + 1 := by cases n <;> simp [pow_two, Nat.succ_mul]; omega
      nlinarith

private structure Ready (n : ℕ) (f : Board) : Prop where
  stateBound : f.q ≤ n
  tapeCount : f.ps.length ≤ n
  tapeBound : (rowTape f.ps).length ≤ dataLimit n
  headBound : f.p.left.length + f.p.right.length ≤ n
  clockBound : f.w.length ≤ dataLimit n
private theorem Ready.next {n : ℕ} {f g : Board} (hf : Ready n f) (change : f.succ g n) :
    Ready n g := by
  obtain ⟨hq, hk, hw, hp, ht, _⟩ := change
  exact ⟨hq, hk ▸ hf.tapeCount, hw ▸ hf.tapeBound, hp ▸ hf.headBound, ht ▸ hf.clockBound⟩

private theorem board_height {n A : ℕ} {f : Board} (ready : Ready n f) {aux d book}
    (code : (Clocked.codeCells d).length ≤ n) (bookLen : book.length ≤ n)
    (auxBound : small aux A) (nA : n ≤ A) (dA : dataLimit n ≤ A) (pos : 1 ≤ A) :
    small (f.store aux d book) A := by
  intro j
  have hl : f.p.left.length ≤ A := by have := ready.headBound; omega
  have hr : f.p.right.length ≤ A := by have := ready.headBound; omega
  cases j with
  | rom k =>
    cases k <;>
        simp only [Board.store, loopBoard, banks, tableRegs, Clocked.stk, Lookup.query,
          Clocked.cells, cnt, List.length_replicate, List.replicate_zero, List.flatMap_nil,
          List.length_nil, zero_le] <;>
      first
      | exact ready.stateBound.trans nA
      | exact code.trans nA
  | atLeft => cases h : f.p.wall <;> simp [Board.store, loopBoard, banks, metaS, h, pos]
  | emitted => cases h : f.e <;> simp [Board.store, loopBoard, banks, metaS, h, pos]
  | inputLeft => exact hl
  | inputWord => exact hr
  | rows => exact ready.tapeBound.trans dA
  | word => exact ready.clockBound.trans dA
  | book => exact bookLen.trans nA
  | _ =>
    first
    | exact auxBound _
    | exact Nat.zero_le _

-- Only the continuing branch recurses. It preserves the workspace bounds and consumes one tick.
private theorem finished_iteration_chain (n A : ℕ) (aux : Slot → List Bool) (d : Code)
    (entries : List (List Bool)) (f : Board) (v : Bool) (ready : Ready n f)
    (hs : aux .stash = []) (hc : ∀ j, aux (.cur j) = [])
    (code : (Clocked.codeCells d).length ≤ n)
    (bookLen : (IndexedLookup.frames entries).length ≤ n) (auxBound : small aux A)
    (nA : n ≤ A) (dA : dataLimit n ≤ A) (pos : 1 ≤ A) (emptyOut : aux .decision = []) :
    let book := IndexedLookup.frames entries
    ∃ z : StackCfg tapeCount Label Bool,
      BoundedCompiler.Segments numbered (A + maxCost * (loopLimit n + 2)) (loopLimit n + 2)
          ⟨some .collect, v, placed (f.store aux d book)⟩ z ∧
        z.l = none ∧ ∃ ans : Bool, z.stk (numbering .decision) = [ans] := by
  let book := IndexedLookup.frames entries
  let start := (⟨some .collect, v, f.store aux d book⟩ : CfgS)
  have height := board_height ready code bookLen auxBound nA dA pos
  obtain ⟨z, run, hz⟩ :=
    one_iteration n aux d entries f v hs hc code bookLen ready.stateBound ready.tapeCount
  have bound := cycle_budget ready.tapeBound ready.clockBound
  have hstart (i : Fin tapeCount) :
    (placed start.stk i).length ≤ A + maxCost * (loopLimit n + 2) :=
    (height (numbering.symm i)).trans (Nat.le_add_right _ _)
  rcases hz with ⟨ending, old⟩ | ⟨g, change, rfl⟩
  · have outNil := old.trans emptyOut
    rcases z with ⟨l, u, S⟩
    change S .decision = [] at outNil
    obtain ⟨ans, he⟩ : ∃ b : Bool, l = some (if b then Label.accept else Label.reject) := by
      rcases ending with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    have pre : Run controller 1 ⟨l, u, S⟩ ⟨some .answered, false, update S .decision [ans]⟩ := by
      subst l
      cases ans <;> apply Run.single <;> simp [controller, constJump, outNil]
    have readyEnd := (run.mono bound).trans (pre.le le_rfl)
    let endS := placed (update S .decision [ans])
    let endZ : StackCfg tapeCount Label Bool := ⟨none, false, endS⟩
    have last :
      Run controller 1 ⟨some .answered, false, update S .decision [ans]⟩
        ⟨none, false, update S .decision [ans]⟩ :=
      Run.single rfl
    have hsize := run_growth (readyEnd.trans (last.le le_rfl)) height
    have firstNum :=
      (number_run (l' := if ans then Label.accept else Label.reject)
            (he ▸ run.mono bound)).trans
        (number_run (he ▸ pre.le le_rfl))
    have nrun : RunLe numbered (loopLimit n + 2) ⟨some .collect, v, placed start.stk⟩ endZ :=
      firstNum.trans ((Run.single (M := numbered) rfl).le (Nat.le_refl 1))
    exact
      ⟨endZ, .cons hstart nrun (.stop endZ (fun i => hsize (numbering.symm i))), rfl, ans, by
        simp [endZ, endS, placed]⟩
  · have hr :=
      finished_iteration_chain n A aux d entries g false (ready.next change) hs hc code
        bookLen auxBound nA dA pos emptyOut
    obtain ⟨z, rest, fin⟩ := hr
    refine
      ⟨z, .cons hstart ((number_run run).mono (bound.trans (Nat.le_add_right _ _))) rest, fin⟩
termination_by remaining f.w
decreasing_by exact change.2.2.2.2.2

-- The language of well-framed headers is regular.
open scoped Computability

private def Ranges {α : Type} (f : α → List Bool) : Language Bool :=
  Set.range f
private def regularCodec {α : Type} (f : α → List Bool) : Prop :=
  ∀ h : Bool → List Bool, (Ranges fun a => (f a).flatMap h).IsRegular

private theorem join_ranges {α β : Type} (f : α → List Bool) (g : β → List Bool) :
    Ranges (fun x : α × β => f x.1 ++ g x.2) = Ranges f * Ranges g := by
  apply Language.ext
  intro x
  rw [Language.mem_mul]
  constructor
  · rintro ⟨⟨u, v⟩, rfl⟩; exact ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩; exact ⟨(u, v), rfl⟩

private theorem many_ranges {α : Type} (f : α → List Bool) :
    Ranges (fun xs : List α => xs.flatMap f) = (Ranges f)∗ := by
  apply Language.ext
  intro x
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨us, rfl⟩
    exact
      ⟨us.map f, rfl, fun _ hm => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm; exact ⟨a, rfl⟩⟩
  · rintro ⟨words, rfl, h⟩
    induction words with
    | nil => exact ⟨[], rfl⟩
    | cons w ws ih =>
      obtain ⟨a, ha⟩ := h _ List.mem_cons_self
      obtain ⟨l, hl⟩ := ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
      exact ⟨a :: l, by simp [ha, hl]⟩

private theorem reg_pair {α β : Type} {f : α → List Bool} {g : β → List Bool}
    (hf : regularCodec f) (hg : regularCodec g) :
    regularCodec (fun x : α × β => f x.1 ++ g x.2) := by
  intro h
  simpa only [← join_ranges, List.flatMap_append] using
    Cslib.Language.IsRegular.mul (hf h) (hg h)

private theorem reg_many {α : Type} {f : α → List Bool} (hf : regularCodec f) :
    regularCodec (fun l : List α => l.flatMap f) := by
  intro h
  simpa only [← many_ranges, List.flatMap_assoc] using Cslib.Language.IsRegular.kstar (hf h)

private theorem reg_word {α : Type} [Finite α] (f : α → List Bool) : regularCodec f :=
  fun _ => Cslib.Language.IsRegular.of_finite (Set.finite_range _)

private theorem reg_surj {α β : Type} {f : α → List Bool} {g : β → List Bool}
    (rf : regularCodec f) (same : Set.range f = Set.range g) : regularCodec g := by
  intro h
  have hr : Ranges (fun x => (f x).flatMap h) = Ranges (fun y => (g y).flatMap h) := by
    unfold Ranges
    change
      Set.range ((fun w : List Bool => w.flatMap h) ∘ f) =
        Set.range ((fun w : List Bool => w.flatMap h) ∘ g)
    rw [Set.range_comp, Set.range_comp, same]
  exact hr ▸ rf h

private theorem reg_replicate (word : List Bool) :
    regularCodec (fun n : ℕ => (List.replicate n word).flatten) := by
  apply reg_surj (reg_many (reg_word (fun _ : Unit => word)))
  ext w
  constructor
  · rintro ⟨l, rfl⟩; exact ⟨l.length, by simp [List.flatMap_def]⟩
  · rintro ⟨n, rfl⟩; exact ⟨List.replicate n (), by simp [List.flatMap_def]⟩

private theorem reg_bits : regularCodec (id : List Bool → List Bool) := by
  change regularCodec (fun l : List Bool => l)
  simpa only [List.flatMap_singleton'] using reg_many (reg_word (fun b : Bool => [b]))

private theorem reg_end {α : Type} {f : α → List Bool} (hf : regularCodec f) (w : List Bool) :
    regularCodec (fun x => f x ++ w) := by
  apply reg_surj (reg_pair hf (reg_word (fun _ : Unit => w)))
  ext a; exact ⟨fun ⟨p, h⟩ => ⟨p.1, h⟩, fun ⟨x, h⟩ => ⟨(x, ()), h⟩⟩

private theorem reg_framed {α : Type} {f : α → List Bool} (hf : regularCodec f) :
    regularCodec (fun x => delimit (f x)) := by
  have eq (x : List Bool) : delimit x = x.flatMap (fun b => [true, b]) ++ [false] := by
    induction x with
    | nil => rfl
    | cons b xs ih => simp [delimit, ih]
  simp only [eq]
  apply reg_end
  intro h; simpa only [List.flatMap_assoc] using hf (fun b => [true, b].flatMap h)

-- A block directive expands to one input-length run of blanks. A pair counts blocks on
-- either side of a marked cell; the regular guard admits only well-formed tape records.
private def recipe (w : ℕ × ℕ) : List Directive :=
  List.replicate w.1 .block ++ [.head] ++ List.replicate w.2 .block ++ [.endRow]
private def encodedRecipe (w : ℕ × ℕ) :=
  (recipe w).flatMap token
private def directives (ws : List (ℕ × ℕ)) :=
  ws.flatMap recipe
private theorem reg_recipe : regularCodec encodedRecipe := by
  have r :=
    reg_pair (reg_end (reg_replicate (token .block)) (token .head))
      (reg_end (reg_replicate (token .block)) (token .endRow))
  convert r using 1
  funext w
  simp [encodedRecipe, recipe, List.append_assoc, List.flatMap_replicate]

private abbrev Header :=
  List Bool × List (List Bool) × List (ℕ × ℕ) × List Bool
private def encodeHeader (h : Header) :=
  sampleHeader h.1 (IndexedLookup.frames h.2.1) ((directives h.2.2.1).flatMap token) h.2.2.2

private theorem header_regular : (Ranges encodeHeader).IsRegular := by
  have book : regularCodec IndexedLookup.frames := by
    change regularCodec (fun l : List (List Bool) => (l.map (fun x => delimit x)).flatten)
    simpa only [List.flatMap_def, id_eq] using reg_many (reg_framed reg_bits)
  have tmpl : regularCodec (fun ws => (directives ws).flatMap token) := by
    change regularCodec (fun ws : List (ℕ × ℕ) => (ws.flatMap recipe).flatMap token)
    simpa only [List.flatMap_assoc] using
      reg_many (f := fun w => (recipe w).flatMap token) reg_recipe
  have reg :=
    reg_pair (reg_framed reg_bits)
      (reg_pair (reg_framed book) (reg_pair (reg_framed tmpl) reg_bits))
  have res := reg (fun b => [b])
  change
    (Ranges
        (fun a : Header =>
          sampleHeader a.1 (IndexedLookup.frames a.2.1) ((directives a.2.2.1).flatMap token)
            a.2.2.2)).IsRegular
  simpa only [List.flatMap_singleton', sampleHeader, List.append_assoc, id_eq] using res

private def blanks (n blocks : ℕ) : List (Option Bool) :=
  (List.replicate blocks (List.replicate n none)).flatten
private def initialRows (n : ℕ) (ws : List (ℕ × ℕ)) : List Parts :=
  ws.map (fun p => (blanks n p.1, none, blanks n p.2))
private theorem blanks_size (n k : ℕ) : (blanks n k).length = k * n := by simp [blanks]
private theorem block_bits (n k : ℕ) :
    (List.replicate k Directive.block).flatMap (expanded n) =
      (blanks n k).flatMap fun s => UpdateRow.wire (false, s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.flatMap_replicate, expanded, blankBlock, blanks,
      List.flatten_replicate_replicate, List.replicate_succ, List.flatMap_cons,
      List.flatten_cons, List.replicate_append_replicate] at ih ⊢
    rw [ih, List.replicate_add, List.flatten_append]

private theorem expanded_rows (n : ℕ) (ws : List (ℕ × ℕ)) :
    (directives ws).flatMap (expanded n) = rowTape (initialRows n ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change ((recipe w ++ directives ws).flatMap _) = rowData _ ++ rowTape (initialRows n ws)
    rw [List.flatMap_append, ih]
    congr 1
    simp only [recipe, List.flatMap_append, block_bits, rowData, framed_eq, UpdateRow.row,
      List.flatMap_cons, List.flatMap_map, List.append_assoc]
    rfl

private theorem input_sizes (h : Header) :
    let x := encodeHeader h
    let n := x.length
    let ds := directives h.2.2.1
    let ps := initialRows n h.2.2.1
    h.1.length ≤ n ∧
      (IndexedLookup.frames h.2.1).length ≤ n ∧
        ds.length ≤ n ∧ ps.length ≤ n ∧ (rowTape ps).length ≤ dataLimit n := by
  let n := (encodeHeader h).length
  let ds := directives h.2.2.1
  have dlen (l : List Directive) : (l.flatMap token).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons d l ih => cases d <;> simp [token, ih] <;> omega
  have hn :
    n =
      2 * h.1.length + 1 + (2 * (IndexedLookup.frames h.2.1).length + 1) +
          (2 * (2 * ds.length) + 1) +
        h.2.2.2.length :=
    by simp [n, encodeHeader, sampleHeader, ds, length_delimit, dlen, Nat.add_assoc]
  have nk : h.2.2.1.length ≤ ds.length := by
    suffices ht : ∀ ws, ws.length ≤ (directives ws).length from ht _
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih => change _ ≤ (recipe w ++ directives ws).length; simp [recipe]; omega
  have bound :
    ∀ l : List Directive, (l.flatMap (expanded n)).length ≤ (6 * n + 6) * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      have : (expanded n d).length ≤ 6 * n + 6 := by
        cases d <;> simp [expanded, blankBlock, UpdateRow.wire]; omega
      omega
  change _ ≤ n ∧ _ ≤ n ∧ ds.length ≤ n ∧ _ ≤ n ∧ _ ≤ dataLimit n
  refine
    ⟨by omega, by omega, by omega, by
      simpa [initialRows] using nk.trans (show ds.length ≤ n by omega), ?_⟩
  rw [← expanded_rows]
  calc
    _ ≤ (6 * n + 6) * ds.length := bound ds
    _ ≤ (6 * n + 6) * n := Nat.mul_le_mul_left _ (by omega)
    _ ≤ dataLimit n := by
      unfold dataLimit; cases n <;> simp [pow_two, Nat.succ_mul]
      nlinarith

private def initLimit (n : ℕ) :=
  500 * (n ^ 2 + 1)
private theorem setup_costs (h : Header) :
    let n := (encodeHeader h).length
    let c := h.1.length
    let plen := (directives h.2.2.1).length
    let rlen := (rowTape (initialRows n h.2.2.1)).length
    (4 * n + 8 + (2 * c + 2 + 33 * (c + 1) ^ 2 + 1) + (2 * n + 2 + (n * (2 * n + 3) + 1)) +
        ((2 * n + 3) * plen + 1 + (rlen + 1))) ≤
      initLimit n := by
  obtain ⟨hc, _, hds, _, hr⟩ := input_sizes h
  dsimp only at *
  let n := (encodeHeader h).length
  calc
    _ ≤
        4 * n + 8 + (2 * n + 2 + 33 * (n + 1) ^ 2 + 1) + (2 * n + 2 + (n * (2 * n + 3) + 1)) +
          ((2 * n + 3) * n + 1 + (dataLimit n + 1)) :=
      by gcongr
    _ ≤ _ := by
      change _ ≤ initLimit n; unfold initLimit dataLimit
      have hh : n ≤ n ^ 2 + 1 := by cases n <;> simp [pow_two, Nat.succ_mul]; omega
      nlinarith

private theorem seg_mono {k : ℕ} {L V : Type} {M : L → Stmt k L V} {s b s' b' : ℕ}
    {a z : StackCfg k L V} (seq : BoundedCompiler.Segments M s b a z) (hs : s ≤ s')
    (hb : b ≤ b') : BoundedCompiler.Segments M s' b' a z := by
  induction seq with
  | stop _ h => exact .stop _ (fun i => (h i).trans hs)
  | cons h r _ ih => exact .cons (fun i => (h i).trans hs) (r.mono hb) ih

private def headroom (n : ℕ) :=
  (1000 * (maxCost + 1)) * (n ^ 2 + 1)
private theorem headroom_pos (n : ℕ) : 1 ≤ headroom n := by
  have hp (m b : ℕ) : 0 < (1000 * (m + 1)) * (b ^ 2 + 1) := by positivity
  exact hp maxCost n
private def budgetN (n : ℕ) :=
  1000 * (n ^ 2 + 1)
private theorem numeric_caps (n : ℕ) :
    n ≤ n ^ 2 + 1 ∧
      initLimit n + 2 ≤ budgetN n ∧
        loopLimit n + 2 ≤ budgetN n ∧
          n + maxCost * initLimit n + maxCost * (loopLimit n + 2) ≤ headroom n ∧
            n + maxCost * (initLimit n + 2) ≤ headroom n ∧ dataLimit n ≤ initLimit n := by
  have hh : n ≤ n ^ 2 + 1 := by cases n <;> simp [pow_two, Nat.succ_mul]; omega
  have aux (x K J : ℕ) (hx : x ≤ K) (hK : 1 ≤ K) :
    500 * K + 2 ≤ 1000 * K ∧
      200 * K + 2 ≤ 1000 * K ∧
        x + J * (500 * K) + J * (200 * K + 2) ≤ 1000 * (J + 1) * K ∧
          x + J * (500 * K + 2) ≤ 1000 * (J + 1) * K ∧ 10 * K ≤ 500 * K := by
    have hj := Nat.mul_le_mul_left J hK
    refine ⟨by omega, by omega, ?_, ?_, by omega⟩ <;>
      nlinarith only [hx, hK, hj, Nat.zero_le (J * K)]
  exact ⟨hh, aux n (n ^ 2 + 1) maxCost hh (by omega)⟩

-- A framed header either fails ROM validation or initializes the very first bounded board.
private theorem initial_trace (h : Header) :
    let x := encodeHeader h
    let n := x.length
    ∃ z : StackCfg tapeCount Label Bool,
      BoundedCompiler.Segments numbered (headroom n) (budgetN n)
          ⟨some .copyRaw, false, placed (rawStacks x)⟩ z ∧
        z.l = none ∧ ∃ b : Bool, z.stk (numbering .decision) = [b] := by
  let c := h.1
  let ps := h.2.1
  let ws := h.2.2.1
  let book := IndexedLookup.frames ps
  let ds := directives ws
  let tpl := ds.flatMap token
  let pad := h.2.2.2
  let x := encodeHeader h
  let n := x.length
  let rows := initialRows n ws
  let S := headerResult c book tpl pad
  change
    ∃ z : StackCfg tapeCount Label Bool,
      BoundedCompiler.Segments numbered (headroom n) (budgetN n)
          ⟨some .copyRaw, false, placed (rawStacks x)⟩ z ∧
        z.l = none ∧ ∃ b : Bool, z.stk (numbering .decision) = [b]
  have hn := numeric_caps n
  obtain ⟨cc, bb, dd, kk, rr⟩ := input_sizes h
  have cost := setup_costs h
  change
    4 * n + 8 + (2 * c.length + 2 + 33 * (c.length + 1) ^ 2 + 1) +
          (2 * n + 2 + (n * (2 * n + 3) + 1)) +
        ((2 * n + 3) * ds.length + 1 + ((rowTape rows).length + 1)) ≤
      initLimit n at cost
  have hraw : small (rawStacks x) n := by intro i; cases i <;> simp [rawStacks, n]
  have startHeight : ∀ i, (placed (rawStacks x) i).length ≤ headroom n := fun i =>
    (hraw (numbering.symm i)).trans (show n ≤ headroom n by omega)
  obtain ⟨v, first⟩ := header_run c book tpl pad
  change
    RunLe controller (4 * n + 8) ⟨some .copyRaw, false, rawStacks x⟩
      ⟨some .parsed, v, S⟩ at first
  obtain ⟨T, check, hfr⟩ :=
    validate_header c S v
      (by simp [S, headerResult, fieldState, fieldTarget, initialCopy, rawStacks]) rfl
      (fun _ => rfl)
  have fr (j : Slot) (hj : ∀ l, Slot.ck l ≠ j) : T j = S j := hfr j hj
  cases hc : Diag.chkFrom 0 0 c with
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at check
    have nilD : T .decision = [] := fr _ (by simp)
    let Z := update T .decision [false]
    have emit : Run controller 1 ⟨some .reject, false, T⟩ ⟨some .answered, false, Z⟩ := by
      apply Run.single; simp [controller, constJump, Z, nilD]
    have pre :=
      ((first.trans check).trans (emit.le le_rfl)).mono (show _ ≤ initLimit n + 1 by omega)
    have last : Run controller 1 ⟨some .answered, false, Z⟩ ⟨none, false, Z⟩ := Run.single rfl
    have hz : small Z (n + maxCost * (initLimit n + 2)) :=
      run_growth (pre.trans (last.le le_rfl)) hraw
    have sr :=
      ((number_run pre).trans
        ((Run.single (M := numbered) (l := .answered) (v := false) (S := placed Z) rfl).le
          (Nat.le_refl 1)))
    refine
      ⟨_,
        .cons startHeight (sr.mono (by omega))
          (.stop _ (fun i => (hz (numbering.symm i)).trans (by omega))),
        rfl, false, ?_⟩
    change placed Z (numbering .decision) = [false]
    simp [placed, Z]
  |
    true =>
    obtain ⟨d, hd⟩ :=
      Option.isSome_iff_exists.mp (by rwa [← Diag.chkFrom_zero] : (decodeCodeCells c).isSome)
    have eqCode := codeCells_of_decodeCodeCells_eq_some hd
    simp only [hc, ↓reduceIte] at check
    have boot :=
      clock_initialize x T false (fr _ (by simp)) (fr _ (by simp)) (fr _ (by simp))
        (fr _ (by simp))
    let ready := clockState T x [] (n ^ 2)
    let init := buildSlots ready x [] [] [] (rowTape rows)
    have before : ready = buildSlots ready x [] tpl [] [] := by
      funext i
      cases i with
      | template =>
        exact
          (fr _ (by simp)).trans
            (by
              simp [S, headerResult, fieldState, fieldTarget, initialCopy, rawStacks, tpl,
                buildSlots])
      | rows
      | result => exact fr _ (by simp)
      | _ => rfl
    obtain ⟨w, temp⟩ := template_ready ready x ds false
    change
      RunLe controller _ ⟨some .clockReady, false, buildSlots ready x [] tpl [] []⟩ _ at temp
    rw [← before, expanded_rows] at temp
    have prep :
      RunLe controller (initLimit n) ⟨some .copyRaw, false, rawStacks x⟩
        ⟨some .collect, w, init⟩ :=
      ((((first.trans check).trans boot).trans temp).mono cost)
    let f : Board := ⟨0, rows, ⟨[], x, false⟩, none, List.replicate (n ^ 2) false⟩
    have hf : Ready n f :=
      ⟨Nat.zero_le _, kk, rr, by simp [f, n], by simp [f, dataLimit]; omega⟩
    have hi : init = f.store init d book := by
      funext i
      cases i with
      | rom k =>
        cases k with
        | C =>
          exact
            (fr _ (by simp)).trans
              (by
                simp [S, headerResult, fieldState, fieldTarget, initialCopy, rawStacks,
                  eqCode, tableRegs, Clocked.stk, Board.store, loopBoard, banks])
        | _ => exact (fr _ (by simp)).trans rfl
      | book =>
        exact
          (fr _ (by simp)).trans
            (by
              simp [S, headerResult, fieldState, fieldTarget, initialCopy, rawStacks,
                Board.store, loopBoard, banks])
      | scanBook
      | tmpBook
      | ops
      | carry
      | inputLeft
      | atLeft
      | emitted => exact (fr _ (by simp)).trans rfl
      | _ => rfl
    have hh := run_growth prep hraw
    have cmax : 1 ≤ maxCost := by
      have h := Finset.le_sup (f := fun i : Label => stmtCost (controller i))
        (Finset.mem_univ Label.answered)
      exact h
    have room : initLimit n ≤ maxCost * initLimit n := by
      simpa using Nat.mul_le_mul_right (initLimit n) cmax
    have minimum : 1 ≤ initLimit n := by unfold initLimit; omega
    have rest :=
      finished_iteration_chain n (n + maxCost * initLimit n) init d ps f w hf rfl
        (fun j => fr _ (by simp)) (eqCode ▸ cc) bb hh (Nat.le_add_right _ _) (by omega)
        (by omega) (fr _ (by simp))
    obtain ⟨z, seq, fin⟩ := rest
    have seg := seg_mono seq (show _ ≤ headroom n by omega) (show _ ≤ budgetN n by omega)
    rw [← hi] at seg
    exact ⟨z, .cons startHeight ((number_run prep).mono (by omega)) seg, fin⟩

-- A finite-state header check rejects malformed inputs before running the simulator.
private inductive Gate (σ : Type)
  | scan (q : σ)
  | back
  | beginRun
  | inner (l : Label)
  deriving Fintype
private def sameSlots :
    SEmb (fun _ : Fin tapeCount => Bool) (fun _ : Fin tapeCount => Bool) :=
  ⟨id, Function.injective_id, fun _ => Equiv.refl _⟩
private noncomputable def gated {σ : Type} (A : DFA Bool σ) :
    Gate σ → Stmt tapeCount (Gate σ) Bool := by
  classical
    exact fun l =>
    match l with
    | .scan q =>
      .peek (numbering .raw) (fun _ o => o.isSome) <|
        .branch id
          (.pop (numbering .raw) (fun _ o => o.getD false) <|
            .push (numbering .stash) id <| .goto (fun b => .scan (A.step q b)))
          (.goto fun _ => if q ∈ A.accept then .back else .inner .reject)
    | .back => moveB (numbering .stash) (numbering .raw) some id .back .beginRun
    | .beginRun => .load (fun _ => false) (.goto (fun _ => .inner .copyRaw))
    | .inner i => mapS sameSlots Gate.inner (numbered i)

private def inside {σ : Type} (c : StackCfg tapeCount Label Bool) :
    StackCfg tapeCount (Gate σ) Bool :=
  ⟨c.l.map .inner, c.var, c.stk⟩
private theorem inner_aux {σ : Type} (s : Stmt tapeCount Label Bool) (v : Bool)
    (S : Fin tapeCount → List Bool) :
    TM2.stepAux (mapS sameSlots (Gate.inner (σ := σ)) s) v S = inside (TM2.stepAux s v S) := by
  obtain ⟨T, ht, ag, _⟩ :=
    stepAux_mapS (E := sameSlots) (Gate.inner (σ := σ)) s v S S (by simp [Agree, sameSlots])
  have he : T = (TM2.stepAux s v S).stk := by funext i; simpa [sameSlots] using ag i
  rw [ht, he]; rfl

private theorem inner_run {σ : Type} (A : DFA Bool σ) {a z : StackCfg tapeCount Label Bool}
    {n : ℕ} (hr : Run numbered n a z) : Run (gated A) n (inside a) (inside z) := by
  induction n generalizing a with
  | zero => change some a = some z at hr; cases Option.some.inj hr; exact Run.zero _
  | succ n ih =>
    unfold Run at hr; rw [Function.iterate_succ_apply] at hr
    rcases a with ⟨l, v, S⟩
    cases l with
    | none =>
      change (flip bind (TM2.step numbered))^[n] none = some z at hr
      rw [iter_none] at hr; contradiction
    | some l =>
      refine Run.head ?_ (ih (a := TM2.stepAux (numbered l) v S) hr)
      change some (TM2.stepAux (mapS sameSlots Gate.inner (numbered l)) v S) = _
      rw [inner_aux]
private theorem inner_segments {σ : Type} (A : DFA Bool σ) {s b : ℕ}
    {a z : StackCfg tapeCount Label Bool} (seq : BoundedCompiler.Segments numbered s b a z) :
    BoundedCompiler.Segments (gated A) s b (inside a) (inside z) := by
  induction seq with
  | stop _ h => exact .stop _ h
  | cons h r _ ih => obtain ⟨n, hn, hr⟩ := r; exact .cons h ⟨n, hn, inner_run A hr⟩ ih

private noncomputable def gateStore (x buf : List Bool) :=
  update (loaded (numbering .raw) x) (numbering .stash) buf
open scoped Classical in
private theorem gate_read {σ : Type} (A : DFA Bool σ) (q : σ) (x buf : List Bool) (v : Bool) :
    let finish := if A.evalFrom q x ∈ A.accept then Gate.back else Gate.inner Label.reject
    Run (gated A) (x.length + 1) ⟨some (.scan q), v, gateStore x buf⟩
      ⟨some finish, false, gateStore [] (x.reverse ++ buf)⟩ := by
  classical
  have ne : numbering Slot.raw ≠ numbering Slot.stash := numbering.injective.ne (by decide)
  induction x generalizing buf q v with
  | nil =>
    apply Run.single
    by_cases acc : q ∈ A.accept <;> simp [gated, gateStore, loaded, ne, acc]
  | cons b x ih =>
    have one :
      Run (gated A) 1 ⟨some (.scan q), v, gateStore (b :: x) buf⟩
        ⟨some (.scan (A.step q b)), b, gateStore x (b :: buf)⟩ := by
      apply Run.single
      simp only [gated, TM2.stepAux,
        show gateStore (b :: x) buf (numbering .raw) = b :: x by simp [gateStore, loaded, ne],
        List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true, Option.getD_some,
        List.tail_cons]
      congr 1; funext i
      by_cases hi : i = numbering .stash <;> by_cases hj : i = numbering .raw <;>
        simp_all [gateStore, loaded]
    by_cases final : A.evalFrom (A.step q b) x ∈ A.accept <;>
      simpa [DFA.evalFrom_cons, List.append_assoc, Nat.add_comm 1, final] using
        one.trans (ih (A.step q b) (b :: buf) b)

private theorem terminal_unique {k : ℕ} {Λ V : Type} {M : Λ → Stmt k Λ V}
    {a z z' : StackCfg k Λ V} {n m : ℕ} (r : Run M n a z) (r' : Run M m a z') (h : z.l = none)
    (h' : z'.l = none) : z = z' := by
  have order {n m} {a z z' : StackCfg k Λ V} (hn : n ≤ m) (r : Run M n a z)
    (r' : Run M m a z') (h : z.l = none) : z = z' := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
    unfold Run at r r'
    rw [Nat.add_comm, Function.iterate_add_apply, r] at r'
    cases b with
    | zero => exact Option.some.inj r'
    | succ b =>
      obtain ⟨l, v, S⟩ := z; change l = none at h; subst l
      rw [Function.iterate_succ_apply] at r'
      change (flip bind (TM2.step M))^[b] none = some z' at r'; rw [iter_none] at r'
      contradiction
  rcases le_total n m with hm | hn
  · exact order hm r r' h
  · exact (order hn r' r h').symm

private theorem seg_run {k : ℕ} {Λ V : Type} {M : Λ → Stmt k Λ V} {s b : ℕ}
    {a z : StackCfg k Λ V} (seq : BoundedCompiler.Segments M s b a z) : ∃ n, Run M n a z := by
  induction seq with
  | stop => exact ⟨0, Run.zero _⟩
  | cons _ r _ ih => obtain ⟨n, _, rn⟩ := r; obtain ⟨m, rm⟩ := ih; exact ⟨n + m, rn.trans rm⟩

-- The regular guard and the terminal decision refer to the same raw input word.
private def language : Set (List Bool) :=
  {x |
    x ∈ Ranges encodeHeader ∧
      ∃ n z,
        Run numbered n ⟨some .copyRaw, false, placed (rawStacks x)⟩ z ∧
          z.l = none ∧ z.stk (numbering .decision) = [true]}

private theorem answer_eq (h : Header) {n : ℕ} {z : StackCfg tapeCount Label Bool} {b : Bool}
    (r : Run numbered n ⟨some .copyRaw, false, placed (rawStacks (encodeHeader h))⟩ z)
    (hh : z.l = none) (out : z.stk (numbering .decision) = [b]) :
    MultiTapeTM.indicator language (encodeHeader h) = b := by
  classical
  have eq : encodeHeader h ∈ language ↔ b = true := by
    constructor
    · rintro ⟨_, m, z', r', hh', out'⟩; rw [← terminal_unique r r' hh hh', out] at out'
      simpa using out'
    · intro ht; exact ⟨⟨h, rfl⟩, n, z, r, hh, ht ▸ out⟩
  cases hb : b <;> simp [MultiTapeTM.indicator, eq, hb]

private theorem gate_sizes (x buf : List Bool) {K : ℕ} (hx : x.length ≤ K)
    (hb : buf.length ≤ K) : ∀ j, (gateStore x buf j).length ≤ K := by
  intro j
  by_cases h : j = numbering .stash <;> by_cases h' : j = numbering .raw <;>
    simp_all [gateStore, loaded]

private theorem language_quadratic :
    language ∈ Cslib.Turing.MultiTapeTM.DSPACE (fun n => n ^ 2) := by
  classical
  obtain ⟨σ, inst, A, hA⟩ := header_regular
  apply
    BoundedCompiler.quadratic_of_segments (gated A) (.scan A.start) false (numbering .raw)
      (numbering .decision) language (1000 * (maxCost + 1)) 1000
  intro x
  let n := x.length
  change
    ∃ z,
      BoundedCompiler.Segments (gated A) (headroom n) (budgetN n)
          ⟨some (.scan A.start), false, loaded (numbering .raw) x⟩ z ∧
        z.l = none ∧ z.stk (numbering .decision) = [MultiTapeTM.indicator language x]
  have ne : numbering Slot.raw ≠ numbering Slot.stash := numbering.injective.ne (by decide)
  have init : gateStore x [] = loaded (numbering .raw) x := by
    unfold gateStore
    apply update_eq_self_iff.mpr
    simp [loaded, ne.symm]
  have loadedEq : loaded (numbering .raw) x = placed (rawStacks x) := by
    funext i; obtain ⟨j, rfl⟩ := numbering.surjective i
    by_cases hj : j = .raw <;>
      simp_all [loaded, placed, rawStacks, numbering.injective.eq_iff]
  let fin := gateStore [] x.reverse
  have pre := gate_read A A.start x [] false
  simp only [init, List.append_nil] at pre
  have cap := numeric_caps n
  have size : n ≤ headroom n := by omega
  have budget : 2 * (n + 1) + 2 ≤ budgetN n := by unfold budgetN; omega
  have initH : ∀ j, ((loaded (numbering .raw) x) j).length ≤ headroom n :=
    init ▸ gate_sizes x [] size (by simp)
  have finalH : ∀ j, (fin j).length ≤ headroom n :=
    gate_sizes [] x.reverse (by simp) (by simpa using size)
  by_cases valid : x ∈ Ranges encodeHeader
  · have ha : A.evalFrom A.start x ∈ A.accept := (hA ▸ valid : x ∈ A.accepts)
    rw [ite_eq_left ha] at pre
    obtain ⟨w, r⟩ :=
      Cslib.Complexity.ClosestValidityTools.move_run (M := gated A) (a := numbering .stash)
        (b := numbering .raw) (self := Gate.back) (next := .beginRun) rfl ne.symm fin false
    have ts : fin (numbering .stash) = x.reverse := by simp [fin, gateStore]
    have tr : fin (numbering .raw) = [] := by simp [fin, gateStore, loaded, ne]
    have he :
      update (update fin (numbering .stash) []) (numbering .raw)
          ((fin (numbering .stash)).reverse ++ fin (numbering .raw)) =
        loaded (numbering .raw) x := by
      funext i
      by_cases hi : i = numbering .raw <;> by_cases hj : i = numbering .stash <;>
        simp_all [fin, gateStore, loaded]
    rw [he, ts, List.length_reverse] at r
    obtain ⟨h, eq⟩ := valid
    subst x
    obtain ⟨z, seg, hh, b, out⟩ := initial_trace h
    obtain ⟨j, hj⟩ := seg_run seg
    have ans := answer_eq h hj hh out
    have hold := inner_segments A seg
    have toStart :
      RunLe (gated A) (2 * (n + 1) + 1)
        ⟨some (.scan A.start), false, loaded (numbering .raw) (encodeHeader h)⟩
        (inside (σ := σ)
          (⟨some .copyRaw, false, placed (rawStacks (encodeHeader h))⟩ :
            StackCfg tapeCount Label Bool)) := by
      -- Reset the finite-control bit after restoring the input.
      have ret :
        Run (gated A) 1 ⟨some .beginRun, w, loaded (numbering .raw) (encodeHeader h)⟩
          (inside (σ := σ)
            (⟨some .copyRaw, false, placed (rawStacks (encodeHeader h))⟩ :
              StackCfg tapeCount Label Bool)) :=
        by rw [loadedEq]; exact Run.single rfl
      exact (((pre.le le_rfl).trans r).trans (ret.le le_rfl)).mono (by dsimp [n]; omega)
    refine
      ⟨inside (σ := σ) z, .cons initH (toStart.mono (by omega)) hold, by simp [inside, hh],
        ?_⟩
    change z.stk _ = _; rw [ans, out]
  · have ha : A.evalFrom A.start x ∉ A.accept := fun h =>
      valid (hA ▸ (show x ∈ A.accepts from h))
    rw [ite_eq_right ha] at pre
    let Z := update fin (numbering .decision) [false]
    have no : fin (numbering .decision) = [] := by
      simp [fin, gateStore, loaded, numbering.injective.eq_iff]
    have exit :
      Run (gated A) 1 ⟨some (.inner .reject), false, fin⟩
        ⟨some (.inner .answered), false, Z⟩ := by
      apply Run.single
      change TM2.stepAux (mapS sameSlots Gate.inner (numbered .reject)) false fin = _
      rw [inner_aux]
      change
        inside
            (⟨some .answered, false,
                update fin (numbering .decision) (false :: fin (numbering .decision))⟩ :
              StackCfg tapeCount Label Bool) =
          _
      rw [no]; rfl
    have last : Run (gated A) 1 ⟨some (.inner .answered), false, Z⟩ ⟨none, false, Z⟩ :=
      Run.single rfl
    have zs (i) : (Z i).length ≤ headroom n := by
      by_cases hi : i = numbering .decision
      · subst i; simp only [Z, update_self, List.length_singleton]; exact headroom_pos n
      · simpa [Z, hi] using finalH i
    have non : x ∉ language := fun h => valid h.1
    exact
      ⟨_,
        .cons initH (((pre.trans exit).trans last).le (by dsimp [n] at *; omega))
          (.stop _ zs),
        rfl, by simp [MultiTapeTM.indicator, non, Z]⟩

-- Agreement on self-encodings of deterministic linear-space machines.
namespace Separation
open Cslib.Turing.MultiTapeTM
-- The affine exponent and the polynomial prefactor both fit strictly under the clock.
private theorem clock_room (a b u v : ℕ) :
    ∃ N, ∀ n ≥ N, (n + 2) * a * 2 ^ (b * (u * n + v)) < 2 ^ (n ^ 2) := by
  refine ⟨b * u + a + b * v + 4, fun n hn => ?_⟩
  have e : n + 2 + a + b * (u * n + v) < n ^ 2 := by
    nlinarith [Nat.mul_le_mul_right n (show b * u + 2 ≤ n by omega)]
  calc
    (n + 2) * a * 2 ^ (b * (u * n + v)) ≤ 2 ^ (n + 2) * 2 ^ a * 2 ^ (b * (u * n + v)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
    _ = 2 ^ (n + 2 + a + b * (u * n + v)) := by rw [← pow_add, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) e

-- Each fixed affine-space decider has halted before the counter overflows on long words.
private theorem eventually_halted {k : ℕ} (c : Cslib.Turing.MultiTapeTM.Code k)
    {L : Set (List Bool)} {u v : ℕ} (hd : Decides c.toTM L)
    (hs : SpaceBoundedBy c.toTM (fun n => u * n + v)) :
    ∃ N,
      ∀ x : List Bool,
        N ≤ x.length →
          c.evalSteps x (2 ^ (x.length ^ 2) - 1) = some [MultiTapeTM.indicator L x] := by
  have rel := c.isRelabelling_toFinTM
  obtain ⟨a, b, htime⟩ := exists_exponential_time_bound c.toFinTM
  obtain ⟨N, hN⟩ := clock_room a b u v
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨j, hj, ho⟩ := (rel.decides_iff.mp hd) x
  have ht := htime x _ (rel.runsInSpace_iff.mp (hs x)) ⟨j, hj⟩
  have hn := hN x.length hx
  let t := 2 ^ (x.length ^ 2) - 1
  have hhalt :=
    halted_runFrom_of_runsInTime
      (rel.runsInTime_iff.mpr (ht.mono (show _ ≤ t by dsimp [t]; omega)))
  obtain ⟨j', hj', ho'⟩ := hd x
  apply (c.evalSteps_eq_some_iff _ _ _).2
  refine ⟨hhalt, ?_⟩
  rcases le_total j' t with h | h
  · rwa [MultiTapeTM.runFrom_eq_of_halt _ _ h hj']
  · rwa [← MultiTapeTM.runFrom_eq_of_halt _ _ h hhalt]

private theorem run_fits {k r : ℕ} (c : Cslib.Turing.MultiTapeTM.Code k) (x : List Bool)
    (hs : c.toTM.RunsInSpace x r) (t : ℕ) :
    (c.toTM.runFrom (c.toTM.initCfg x) t).storage.FitsIn (fun _ => r) := by
  let p := MultiTapeNTM.ComputationPath.ofDeterministic c.toTM x t
  change p.last.storage.FitsIn _
  refine Storage.FitsIn_mono ?_ p.storage_fitsIn
  intro i
  exact
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i) :
          p.spaceUsedByTape i ≤ p.space).trans
      (hs p)

private theorem output_length_mono {k : ℕ} (c : Cslib.Turing.MultiTapeTM.Code k)
    (x : List Bool) :
    Monotone (fun t => (c.toTM.runFrom (c.toTM.initCfg x) t).output.length) := by
  apply monotone_nat_of_le_succ
  intro t
  simp only [MultiTapeTM.runFrom_succ, Cslib.Turing.MultiTapeTM.Code.step_toTM]
  unfold stepWith
  split <;> simp [Action.apply]

private abbrev MCode :=
  Cslib.Turing.MultiTapeTM.Code
private abbrev MachineCfg :=
  Cslib.Turing.MultiTapeTM.Code.Config
private def cursorPos (p : Cursor) :=
  if p.wall then 0 else p.left.length + 1
private def OnInput (p : Cursor) (x : List Bool) :=
  p.left.reverse ++ p.right = x ∧ (p.wall = true → p.left = [])
private theorem move_on_input {p : Cursor} {x : List Bool} (hp : OnInput p x) (d : SignType) :
    OnInput (p.move d) x := by
  rcases p with ⟨l, r, b⟩; obtain ⟨rfl, hh⟩ := hp
  cases b <;> cases d <;> cases l <;> cases r <;>
    simp_all [Cursor.move, OnInput, List.append_assoc]
private theorem move_pos {p : Cursor} {x : List Bool} (hp : OnInput p x) (m : ℕ) :
    cursorPos (p.move (decodeMove m)) =
      Cslib.Turing.MultiTapeTM.Code.Config.moveInput x.length (cursorPos p) m := by
  rcases p with ⟨l, r, b⟩; obtain ⟨rfl, hh⟩ := hp
  cases m with
  | zero =>
    cases b <;> cases l <;> cases r <;>
      simp_all [cursorPos, Cursor.move, decodeMove,
        Cslib.Turing.MultiTapeTM.Code.Config.moveInput]
  | succ m =>
    cases m with
    | zero =>
      cases b <;>
        simp [cursorPos, Cursor.move, decodeMove,
          Cslib.Turing.MultiTapeTM.Code.Config.moveInput]
    | succ m =>
      cases b <;> cases l <;> cases r <;>
        simp_all [cursorPos, Cursor.move, decodeMove,
          Cslib.Turing.MultiTapeTM.Code.Config.moveInput]
private theorem cursor_symbol {p : Cursor} {x : List Bool} (hp : OnInput p x) :
    Cslib.Turing.MultiTapeTM.Code.Config.inputSym x (cursorPos p) = curKey p := by
  rcases p with ⟨l, r, b⟩; obtain ⟨rfl, hh⟩ := hp
  cases b <;>
    simp [Cslib.Turing.MultiTapeTM.Code.Config.inputSym, cursorPos, curKey,
      List.getElem?_append_right]
  cases r <;> simp

private def asTape (p : Parts) : Cslib.Turing.MultiTapeTM.Code.Tape :=
  (p.1.reverse, p.2.1 :: p.2.2)
private def asConfig {k : ℕ} (st : Option ℕ) (p : Cursor) (e : Option Bool)
    (ps : Fin k → Parts) : MachineCfg k :=
  ⟨st, cursorPos p, fun j => asTape (ps j), e.toList⟩
private def headLayout (R : ℕ) (z : ℤ) (p : Parts) :=
  (p.1.length : ℤ) = (R : ℤ) + z ∧ (p.2.2.length : ℤ) = (R : ℤ) - z

private theorem tape_update {p p' : Parts} (w : Option (Option Bool)) (m : ℕ)
    (hv : advanceRow (w, decodeMove m) p = some p') :
    asTape p' =
      Cslib.Turing.MultiTapeTM.Code.Tape.move m
        (Cslib.Turing.MultiTapeTM.Code.Tape.write w (asTape p)) := by
  rcases p with ⟨l, h, r⟩
  cases m with
  | zero =>
    cases l using List.reverseRecOn with
    | nil => simp [advanceRow, decodeMove] at hv
    | append_singleton l a =>
      simp [decodeMove, advanceRow] at hv; subst p'
      cases w <;>
        simp [asTape, Cslib.Turing.MultiTapeTM.Code.Tape.move,
          Cslib.Turing.MultiTapeTM.Code.Tape.write]
  | succ m =>
    cases m with
    | zero => simp [decodeMove, advanceRow] at hv; subst p'; cases w <;> rfl
    | succ m =>
      cases r with
      | nil => simp [decodeMove, advanceRow] at hv
      | cons b r =>
        simp [decodeMove, advanceRow] at hv; subst p'
        cases w <;>
          simp [asTape, Cslib.Turing.MultiTapeTM.Code.Tape.move,
            Cslib.Turing.MultiTapeTM.Code.Tape.write]

private theorem can_advance {p : Parts} {z : ℤ} {R : ℕ} (hl : headLayout R z p)
    (a : UpdateRow.Edit) (room : (z + a.2.cast).natAbs ≤ R) :
    ∃ p', advanceRow a p = some p' ∧ headLayout R (z + a.2.cast) p' := by
  rcases p with ⟨l, h, r⟩; rcases a with ⟨w, d⟩; obtain ⟨hl, hr⟩ := hl
  change (l.length : ℤ) = R + z at hl; change (r.length : ℤ) = R - z at hr
  cases d with
  | zero => refine ⟨_, rfl, ?_⟩; simpa [headLayout, SignType.cast] using And.intro hl hr
  | pos =>
    cases r with
    | nil => simp [SignType.cast] at room; simp at hr; omega
    | cons b r => refine ⟨_, rfl, ?_⟩; simp [headLayout, SignType.cast] at *; omega
  | neg =>
    cases l using List.reverseRecOn with
    | nil => simp [SignType.cast] at room; simp at hl; omega
    | append_singleton l b =>
      refine ⟨(l, b, (w.getD h) :: r), by simp [advanceRow], ?_⟩
      simp [headLayout, SignType.cast] at *; omega

private theorem cursor_actual {k : ℕ} {x : List Bool} (c : Cfg k Bool ℕ x) (p : Cursor)
    (valid : OnInput p x) (hp : c.inputPos.val = cursorPos p) : c.inputSymbol = curKey p := by
  rcases p with ⟨l, r, b⟩
  cases b with
  | true => exact inputSymbol_eq_none_of_boundary (Or.inl hp)
  | false =>
    obtain ⟨hlen, _⟩ := valid
    cases r with
    | nil =>
      apply inputSymbol_eq_none_of_boundary; right; simp [cursorPos] at hp
      simpa [← hlen] using hp
    | cons y r =>
      have hi : l.length < x.length := by rw [← hlen]; simp
      rw [inputSymbolInner l.length (by simpa [Nat.add_comm, cursorPos] using hp) hi]
      change some _ = some y
      apply congrArg some
      subst x; simp [List.getElem_append_right]

private theorem true_step {k : ℕ} {x : List Bool} (c : MCode k) (cfg : Cfg k Bool ℕ x) (q : ℕ)
    (p : Cursor) (e : Option Bool) (ps : Fin k → Parts) (valid : OnInput p x)
    (rep : Cslib.Turing.MultiTapeTM.Code.Represents (asConfig (some q) p e ps) cfg) :
    let a := c.act q (curKey p) (fun j => (ps j).2.1)
    c.toTM.step cfg = a.toAction.apply cfg := by
  have hi := cursor_actual cfg p valid rep.inputPos.symm
  have hw : cfg.workTapeSymbols = fun j => (ps j).2.1 := by
    funext j
    rw [Cfg.workTapeSymbols, rep.tapes, sub_self]; rfl
  rw [c.step_toTM]
  simp [stepWith, ← rep.state, asConfig, hi, hw, Cslib.Turing.MultiTapeTM.Code.tr]

private noncomputable def runtimeStore {k : ℕ} (c : MCode k) (aux : Slot → List Bool) (q : ℕ)
    (p : Cursor) (e : Option Bool) (ps : Fin k → Parts) (w : List Bool) :=
  loopBoard aux (Lookup.lookupCode c) (IndexedLookup.frames (actionBook c)) q (List.ofFn ps) p
    e w
private noncomputable def stage {k : ℕ} (c : MCode k) (aux : Slot → List Bool) (q : Option ℕ)
    (p : Cursor) (e : Option Bool) (ps : Fin k → Parts) (w : List Bool) : CfgS :=
  ⟨some (q.elim (if e = some false then .accept else .reject) (fun _ => .collect)), false,
    runtimeStore c aux (q.getD 0) p e ps w⟩

private theorem lookup_input {k : ℕ} (c : MCode k) (aux : Slot → List Bool)
    (q : Fin c.stateBound) (p : Cursor) (e : Option Bool) (ps : Fin k → Parts) (w : List Bool)
    (v : Bool) (hs : aux .stash = []) (hc : ∀ j, aux (.cur j) = []) :
    let h : Lookup.Heads k := (curKey p, fun j => (ps j).2.1)
    let src := tableRegs (Lookup.lookupCode c) q (Lookup.rank h)
    Reach controller ⟨some .collect, v, runtimeStore c aux q p e ps w⟩
      ⟨some (.lut .sc0), false,
        banks (metaS aux p e [] []) src (IndexedLookup.frames (actionBook c)) [] [] []
          (rowTape (List.ofFn ps)) [] w []⟩ := by
  let S := runtimeStore c aux q p e ps w
  let h : Lookup.Heads k := (curKey p, fun j => (ps j).2.1)
  let r := Lookup.rank h
  have a : ∀ j, S (curSlot j) = [] := by
    intro j
    cases j <;>
      simp [S, runtimeStore, loopBoard, banks, curSlot, metaS, hc, tableRegs, Clocked.stk,
        Lookup.query, cnt]
  have head : inputHead S = curKey p := by
    cases hp : p.wall <;>
      simp [S, inputHead, metaS, runtimeStore, loopBoard, banks, hp, curKey]
  have room := raw_entry_size (Lookup.lookupCode_entry c q h)
  have fits : Lookup.rank (inputHead S, fun j => (ps j).2.1) < (S (.rom .C)).length := by
    rw [head]; change Lookup.rank h < (Clocked.codeCells (Lookup.lookupCode c)).length; omega
  have run := (collected_for_lookup S ps v rfl hs a fits).reach
  rw [head] at run
  have eq : gs S (rowTape (List.ofFn ps)) [] [] = S := by
    funext i
    cases i with
    | cur j =>
      by_cases eq : j = BoundedBinaryCursor.keyStack <;>
        simp_all [gs, keySlot, S, runtimeStore, loopBoard, metaS, banks]
    | _ => rfl
  rw [eq] at run
  have he :
    update S (.rom .H) (List.replicate r true) =
      banks (metaS aux p e [] []) (tableRegs (Lookup.lookupCode c) q r)
        (IndexedLookup.frames (actionBook c)) [] [] [] (rowTape (List.ofFn ps)) [] w [] := by
    funext i
    cases i with
    | rom j => cases j <;> rfl
    | _ => rfl
  change
    Reach controller ⟨some .collect, v, S⟩
      ⟨some (.lut .sc0), false, update S (.rom .H) (List.replicate r true)⟩ at run
  rw [he] at run
  exact run

private theorem exact_rows {k : ℕ} (a : CodeAction k) (ps ps' : Fin k → Parts)
    (steps : ∀ j, advanceRow (editOf a j) (ps j) = some (ps' j)) :
    let js := jobsOf a (fun j => cellsOf (ps j))
    (∀ j ∈ js, (UpdateRow.sweep j.1 (.before none) j.2).1 = true) ∧
      changed js = rowTape (List.ofFn ps') := by
  have each (j) :
    UpdateRow.sweep (editOf a j) (.before none) (cellsOf (ps j)) = (true, cellsOf (ps' j)) := by
    have he := sweep_result (editOf a j) (ps j)
    rw [steps] at he
    generalize UpdateRow.sweep (editOf a j) (.before none) (cellsOf (ps j)) = z at he ⊢
    rcases z with ⟨_ | _, xs⟩ <;>
      simp only [UpdateRow.accepted, Bool.false_eq_true, ↓reduceIte, Option.map_some,
        reduceCtorEq, Option.some.injEq, Prod.mk.injEq, true_and] at he ⊢
    exact he
  constructor
  · intro z hz; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz; simp [each]
  · have ofFnFlat {α β : Type} (f : Fin k → α) (g : α → List β) :
      (List.ofFn f).flatMap g = (List.ofFn (fun j => g (f j))).flatten := by
      rw [List.flatMap_def, List.map_ofFn]; rfl
    simp only [changed, jobsOf, ofFnFlat, rowTape, each]
    rfl

private theorem faithful_cycle {k : ℕ} (c : MCode k) (aux : Slot → List Bool)
    (q : Fin c.stateBound) (p : Cursor) (e e' : Option Bool) (ps ps' : Fin k → Parts)
    (w w' : List Bool) (v : Bool) (hs : aux .stash = []) (hc : ∀ j, aux (.cur j) = [])
    (a : CodeAction k) (ha : a = c.act q (curKey p) (fun j => (ps j).2.1))
    (steps : ∀ j, advanceRow (editOf a j) (ps j) = some (ps' j))
    (output : appendBit e a.out = some e') (tick : BinaryClock.bump w = some w') :
    Reach controller ⟨some .collect, v, runtimeStore c aux q p e ps w⟩
      (stage c aux a.next (p.move (decodeMove a.inputMove)) e' ps' w') := by
  let h : Lookup.Heads k := (curKey p, fun j => (ps j).2.1)
  let d := Lookup.lookupCode c
  let sp := metaS aux p e [] []
  let book := IndexedLookup.frames (actionBook c)
  let js := jobsOf a (fun j => cellsOf (ps j))
  obtain ⟨ok, upd⟩ := exact_rows a ps ps' steps
  have one := lookup_input c aux q p e ps w v hs hc
  have two := (joined_step sp c q h (fun j => cellsOf (ps j)) w w' false (ha ▸ ok) tick).reach
  have inRows : UpdateRow.allRows js = rowTape (List.ofFn ps) := by
    simp only [UpdateRow.allRows, js, jobsOf, rowTape, List.flatMap_def, List.map_ofFn]; rfl
  change a = c.act q h.1 h.2 at ha
  rw [← ha] at two
  change
    Reach controller
      ⟨some (.lut .sc0), false,
        banks sp (tableRegs d q (Lookup.rank h)) book [] [] [] (UpdateRow.allRows js) [] w []⟩
      ⟨some .boundary, false,
        banks sp (update (tableRegs d 0 (Encodable.encode a)) .H []) book [] [] (metadata a)
          (changed js) [] w' []⟩ at two
  rw [inRows, upd] at two
  let mid := banks aux (tableRegs d 0 0) book [] [] [] (rowTape (List.ofFn ps')) [] w' []
  have me :
    banks sp (update (tableRegs d 0 (Encodable.encode a)) .H []) book [] [] (metadata a)
        (rowTape (List.ofFn ps')) [] w' [] =
      metaS mid p e (metadata a) [] := by
    funext i
    cases i with
    | rom j => cases j <;> rfl
    | _ => rfl
  rw [me] at two
  have three :=
    boundary_prefix mid p e (nextBits a.next) [] false (decodeMove a.inputMove) a.out
  have post :
    metadata a =
      [(UpdateRow.dirCode (decodeMove a.inputMove)).1,
          (UpdateRow.dirCode (decodeMove a.inputMove)).2, a.out.isSome, a.out.getD false] ++
        nextBits a.next :=
    rfl
  rw [post] at two
  simp only [emitNext, output] at three
  have four := (finish_meta mid (p.move (decodeMove a.inputMove)) e' [] false a.next).reach
  have he :
    lastMeta mid (p.move (decodeMove a.inputMove)) e' [] a.next =
      stage c aux a.next (p.move (decodeMove a.inputMove)) e' ps' w' := by
    cases hn : a.next <;>
          simp only [lastMeta, stage, Option.elim, Option.getD_none, Option.getD_some,
            List.append_nil] <;>
        congr 1 <;>
      (funext i;
        cases i with
        | rom j => cases j <;> rfl
        | _ => rfl)
  exact he ▸ (((one.trans two).trans three.reach).trans four)

private theorem rep_next {k : ℕ} {x : List Bool} (c : MCode k) (cfg : Cfg k Bool ℕ x) (q : ℕ)
    (p : Cursor) (e e' : Option Bool) (ps ps' : Fin k → Parts) (vp : OnInput p x)
    (rep : Cslib.Turing.MultiTapeTM.Code.Represents (asConfig (some q) p e ps) cfg)
    (a : CodeAction k) (act : a = c.act q (curKey p) (fun j => (ps j).2.1))
    (steps : ∀ j, advanceRow (editOf a j) (ps j) = some (ps' j))
    (out : e'.toList = e.toList ++ a.out.toList) :
    Cslib.Turing.MultiTapeTM.Code.Represents
      (asConfig a.next (p.move (decodeMove a.inputMove)) e' ps') (c.toTM.step cfg) := by
  have eq : (asConfig (some q) p e ps).step c x = (asConfig (some q) p e ps).apply x a := by
    unfold Cslib.Turing.MultiTapeTM.Code.Config.step
    change
      (asConfig (some q) p e ps).apply x
          (c.act q (Cslib.Turing.MultiTapeTM.Code.Config.inputSym x (cursorPos p))
            (fun j => (asTape (ps j)).read)) =
        _
    rw [cursor_symbol vp, act]; rfl
  have hr := rep.step c
  rw [eq] at hr
  have ht (j) := tape_update (a.work j).1 (a.work j).2 (steps j)
  have he :
    asConfig a.next (p.move (decodeMove a.inputMove)) e' ps' =
      (asConfig (some q) p e ps).apply x a := by
    unfold asConfig Cslib.Turing.MultiTapeTM.Code.Config.apply
    simp only [move_pos vp, ht, out]
  exact he ▸ hr

private noncomputable def selfHeader {k : ℕ} (c : MCode k) (m : ℕ) : Header :=
  (Clocked.codeCells (Lookup.lookupCode c), actionBook c, List.replicate k (m, m),
    List.replicate m true)
private theorem init_parts (k m n : ℕ) :
    initialRows n (List.replicate k (m, m)) =
      List.ofFn (fun _ : Fin k => ((blanks n m, none, blanks n m) : Parts)) :=
  by simp [initialRows, List.ofFn_const]

private theorem padded_blank (n m : ℕ) : blanks n m = List.replicate (m * n) none := by
  simp [blanks]

private theorem boot_header (d : Cslib.Turing.Universal.Code) (entries : List (List Bool))
    (ws : List (ℕ × ℕ)) (pad : List Bool) :
    let x := encodeHeader (Clocked.codeCells d, entries, ws, pad)
    ∃ aux v,
      aux .stash = [] ∧
        (∀ j, aux (.cur j) = []) ∧
          aux .decision = [] ∧
            Reach controller ⟨some .copyRaw, false, rawStacks x⟩
              ⟨some .collect, v,
                loopBoard aux d (IndexedLookup.frames entries) 0 (initialRows x.length ws)
                  ⟨[], x, false⟩ none (List.replicate (x.length ^ 2) false)⟩ := by
  let code := Clocked.codeCells d
  let b := IndexedLookup.frames entries
  let ds := directives ws
  let tpl := ds.flatMap token
  let x := sampleHeader code b tpl pad
  let n := x.length
  let S := headerResult code b tpl pad
  obtain ⟨v, first⟩ := header_run code b tpl pad
  change RunLe controller _ ⟨some .copyRaw, false, rawStacks x⟩ ⟨some .parsed, v, S⟩ at first
  obtain ⟨T, check, fr⟩ :=
    validate_header code S v
      (by simp [S, headerResult, fieldState, fieldTarget, initialCopy, rawStacks]) rfl
      (fun _ => rfl)
  have hc : Diag.chkFrom 0 0 code = true := by
    rw [Diag.chkFrom_zero, isSome_decodeCodeCells_iff]; exact ⟨d, rfl⟩
  simp only [hc, ↓reduceIte] at check
  have boot :=
    clock_initialize x T false (fr _ (by simp)) (fr _ (by simp)) (fr _ (by simp))
      (fr _ (by simp))
  let R := clockState T x [] (n ^ 2)
  have eqR : buildSlots R x [] tpl [] [] = R := by
    funext i
    cases i with
    | template =>
      exact
        (fr Slot.template (by simp) |>.trans
            (by
              simp [S, headerResult, fieldState, fieldTarget, initialCopy, rawStacks,
                buildSlots])).symm
    | rows => exact (fr Slot.rows (by simp)).symm
    | result => exact (fr Slot.result (by simp)).symm
    | _ => rfl
  obtain ⟨w, fill⟩ := template_ready R x ds false
  change RunLe controller _ ⟨some .clockReady, false, buildSlots R x [] tpl [] []⟩ _ at fill
  rw [eqR, expanded_rows] at fill
  let ps := initialRows n ws
  let aux := buildSlots R x [] [] [] (rowTape ps)
  have store :
    aux = loopBoard aux d b 0 ps ⟨[], x, false⟩ none (List.replicate (n ^ 2) false) := by
    funext i
    cases i with
    | rom j =>
      cases j with
      | C =>
        exact
          (fr _ (by simp)).trans
            (by
              simp [S, headerResult, fieldState, fieldTarget, initialCopy, rawStacks,
                loopBoard, banks, tableRegs, Clocked.stk, code])
      | _ => exact (fr _ (by simp)).trans rfl
    | book =>
      exact
        (fr _ (by simp)).trans
          (by
            simp [S, headerResult, fieldState, fieldTarget, initialCopy, rawStacks, loopBoard,
              banks, b])
    | scanBook
    | tmpBook
    | ops
    | carry
    | inputLeft
    | atLeft
    | emitted => exact (fr _ (by simp)).trans rfl
    | _ => rfl
  refine ⟨aux, w, rfl, fun j => fr _ (by simp), fr _ (by simp), ?_⟩
  change
    Reach controller ⟨some .copyRaw, false, rawStacks x⟩
      ⟨some .collect, w,
        loopBoard aux d b 0 ps ⟨[], x, false⟩ none (List.replicate (n ^ 2) false)⟩
  rw [← store]
  exact (((first.trans check).trans boot).trans fill).reach

private theorem begin_self {k : ℕ} (c : MCode k) (m : ℕ) :
    let h := selfHeader c m
    let x := encodeHeader h
    let n := x.length
    let ps := fun _ : Fin k => ((blanks n m, none, blanks n m) : Parts)
    ∃ aux v,
      aux .stash = [] ∧
        (∀ j, aux (.cur j) = []) ∧
          aux .decision = [] ∧
            Reach controller ⟨some .copyRaw, false, rawStacks x⟩
              ⟨some .collect, v,
                runtimeStore c aux 0 ⟨[], x, false⟩ none ps (List.replicate (n ^ 2) false)⟩ := by
  have h :=
    boot_header (Lookup.lookupCode c) (actionBook c) (List.replicate k (m, m))
      (List.replicate m true)
  dsimp only at h
  rw [init_parts] at h
  exact h

private theorem rep_init {k : ℕ} (c : MCode k) (x : List Bool) (m : ℕ) :
    let n := x.length
    let ps := fun _ : Fin k => ((blanks n m, none, blanks n m) : Parts)
    Cslib.Turing.MultiTapeTM.Code.Represents (asConfig (some 0) ⟨[], x, false⟩ none ps)
        (c.toTM.initCfg x) ∧
      ∀ j, headLayout (m * n) ((c.toTM.initCfg x).workTapePos j) (ps j) := by
  dsimp only
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · intro i z
    change none = (asTape (blanks x.length m, none, blanks x.length m)).cell (z - 0)
    rw [sub_zero, padded_blank]
    cases z with
    | ofNat j =>
      cases j <;>
        simp [asTape, Cslib.Turing.MultiTapeTM.Code.Tape.cell, List.getD_eq_getElem?_getD]
    | negSucc j =>
      simp [asTape, Cslib.Turing.MultiTapeTM.Code.Tape.cell, List.getD_eq_getElem?_getD]
  · intro j; simp [headLayout, blanks_size, Cfg.init]

private theorem next_out {e b : Option Bool} (valid : (e.toList ++ b.toList).length ≤ 1) :
    ∃ e', appendBit e b = some e' ∧ e'.toList = e.toList ++ b.toList := by
  cases e <;> cases b <;> simp_all [appendBit]

-- In addition to cell contents, keep the distance to each fence and the elapsed clock value.
-- These fields rule out both kinds of premature termination during faithful simulation.
private structure Tracks {k : ℕ} (c : MCode k) (x : List Bool) (aux : Slot → List Bool)
    (R t : ℕ) (st : Option ℕ) (p : Cursor) (e : Option Bool) (ps : Fin k → Parts)
    (w : List Bool) (v : Bool) : Prop where
  rep :
    Cslib.Turing.MultiTapeTM.Code.Represents (asConfig st p e ps)
      (c.toTM.runFrom (c.toTM.initCfg x) t)
  input : OnInput p x
  heads : ∀ i, headLayout R ((c.toTM.runFrom (c.toTM.initCfg x) t).workTapePos i) (ps i)
  clock : w.length = x.length ^ 2
  elapsed : bitsVal w ≤ t
  reachable :
    Reach controller ⟨some .copyRaw, false, rawStacks x⟩
      { stage c aux st p e ps w with var := v }

private theorem tracks_succ {k : ℕ} {c : MCode k} {x : List Bool} {R T t : ℕ}
    {aux st p e ps w v} (rep : Tracks c x aux R t st p e ps w v) (hs : aux .stash = [])
    (hc : ∀ j, aux (.cur j) = []) (room : c.toTM.RunsInSpace x R) (hlt : t < T)
    (deadline : T < 2 ^ (x.length ^ 2))
    (hout : (c.toTM.runFrom (c.toTM.initCfg x) T).output.length ≤ 1) :
    ∃ st' p' e' ps' w' v', Tracks c x aux R (t + 1) st' p' e' ps' w' v' := by
  let cfg := c.toTM.runFrom (c.toTM.initCfg x) t
  have hstate : st = cfg.state := rep.rep.state
  cases st with
  |
    none =>
    have stay : c.toTM.runFrom (c.toTM.initCfg x) (t + 1) = cfg := by
      rw [MultiTapeTM.runFrom_succ]; exact MultiTapeTM.step_of_halt hstate.symm
    exact
      ⟨none, p, e, ps, w, v, stay ▸ rep.rep, rep.input, stay ▸ rep.heads, rep.clock,
        rep.elapsed.trans (Nat.le_succ _), rep.reachable⟩
  | some q =>
    have hq : q < c.stateBound :=
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (c.state_runFrom_mem_states x t hstate.symm))
    let qf : Fin c.stateBound := ⟨q, hq⟩
    let a := c.act q (curKey p) (fun j => (ps j).2.1)
    let d := decodeMove a.inputMove
    have step : c.toTM.step cfg = a.toAction.apply cfg :=
      true_step c cfg q p e ps rep.input rep.rep
    have head j : ((a.toAction.apply cfg).workTapePos j).natAbs ≤ R := by
      have h := (run_fits c x room (t + 1)).pos_le j
      change ((c.toTM.runFrom (c.toTM.initCfg x) (t + 1)).workTapePos j).natAbs ≤ R at h
      rwa [MultiTapeTM.runFrom_succ, step] at h
    choose ps' moves frames using fun j => can_advance (rep.heads j) (editOf a j) (head j)
    have len : (c.toTM.runFrom (c.toTM.initCfg x) (t + 1)).output.length ≤ 1 :=
      (output_length_mono c x hlt).trans hout
    rw [MultiTapeTM.runFrom_succ, step, Action.apply_output] at len
    change (cfg.output ++ a.out.toList).length ≤ 1 at len
    have outOld : e.toList = cfg.output := rep.rep.output
    rw [← outOld] at len
    obtain ⟨e', he, ho⟩ := next_out len
    have spec := BinaryClock.bump_spec w
    have finish : ∃ w', BinaryClock.bump w = some w' := by
      cases h : BinaryClock.bump w with
      | some w' => exact ⟨w', rfl⟩
      | none =>
        rw [h] at spec; change bitsVal w + 1 = 2 ^ w.length at spec
        rw [rep.clock] at spec; have := rep.elapsed; omega
    obtain ⟨w', hw'⟩ := finish
    rw [hw'] at spec
    obtain ⟨hlen, ht, _⟩ := spec
    have hr := faithful_cycle c aux qf p e e' ps ps' w w' v hs hc a rfl moves he hw'
    have chain :
      Reach controller ⟨some .copyRaw, false, rawStacks x⟩
        (stage c aux a.next (p.move d) e' ps' w') :=
      rep.reachable.trans hr
    refine
      ⟨a.next, p.move d, e', ps', w', false, ?_, move_on_input rep.input _, ?_,
        hlen.trans rep.clock, ?_, ?_⟩
    · rw [MultiTapeTM.runFrom_succ]
      exact rep_next c cfg q p e e' ps ps' rep.input rep.rep a rfl moves ho
    · intro j; rw [MultiTapeTM.runFrom_succ, step]; exact frames j
    · rw [ht]; exact Nat.succ_le_succ rep.elapsed
    · exact chain

private theorem simulation_run {k : ℕ} (c : MCode k) (x : List Bool) (m : ℕ) (b : Bool)
    (T : ℕ) (clock : T < 2 ^ (x.length ^ 2)) (room : c.toTM.RunsInSpace x (m * x.length))
    (halt : c.evalSteps x T = some [b]) (aux : Slot → List Bool) (flag : Bool)
    (stash : aux .stash = []) (curs : ∀ j, aux (.cur j) = []) (he : aux .decision = [])
    (init :
      Reach controller ⟨some .copyRaw, false, rawStacks x⟩
        ⟨some .collect, flag,
          runtimeStore c aux 0 ⟨[], x, false⟩ none
            (fun _ => (blanks x.length m, none, blanks x.length m))
            (List.replicate (x.length ^ 2) false)⟩) :
    ∃ j z,
      Run numbered j ⟨some .copyRaw, false, placed (rawStacks x)⟩ z ∧
        z.l = none ∧ z.stk (numbering .decision) = [!b] := by
  let n := x.length
  let R := m * n
  have endRun := (c.evalSteps_eq_some_iff x T [b]).mp halt
  obtain ⟨r₀, frame₀⟩ := rep_init c x m
  have trace : ∀ t ≤ T, ∃ st p e ps w v, Tracks c x aux R t st p e ps w v := by
    intro t
    induction t with
    | zero =>
      intro _
      exact
        ⟨some 0, ⟨[], x, false⟩, none, fun _ => (blanks n m, none, blanks n m),
          List.replicate (n ^ 2) false, flag, r₀, ⟨rfl, by simp⟩, frame₀,
          List.length_replicate,
          (Cslib.Complexity.Karp.EmitSS.bitsVal_eq_zero
            (fun _ hb => (List.mem_replicate.mp hb).2)).le, init⟩
    | succ t ih =>
      intro ht; obtain ⟨st, p, e, ps, w, v, r⟩ := ih (by omega)
      exact tracks_succ r stash curs room ht clock (by rw [endRun.2]; rfl)
  obtain ⟨st, p, e, ps, w, v, last⟩ := trace T le_rfl
  have stop : st = none := last.rep.state.trans endRun.1
  have out : e.toList = [b] := last.rep.output.trans endRun.2
  have val : e = some b := by
    cases e with
    | none => simp at out
    | some a => exact congrArg some (List.cons.inj out).1
  rw [stop, val] at last
  let S := runtimeStore c aux 0 p (some b) ps w
  let label := if b then Label.reject else Label.accept
  have run : Reach controller ⟨some .copyRaw, false, rawStacks x⟩ ⟨some label, v, S⟩ := by
    have hr := last.reachable
    cases b <;> exact hr
  have hn : S .decision = [] := he
  have give :
    Run controller 1 ⟨some label, v, S⟩ ⟨some .answered, false, update S .decision [!b]⟩ := by
    apply Run.single; cases b <;> simp [label, controller, constJump, hn]
  obtain ⟨j, r⟩ := run.trans give.reach
  have rn := number_run (r.le le_rfl)
  have lastStep :
    Run numbered 1 ⟨some .answered, false, placed (update S .decision [!b])⟩
      ⟨none, false, placed (update S .decision [!b])⟩ :=
    Run.single rfl
  obtain ⟨_, _, rr⟩ := rn.trans (lastStep.le le_rfl)
  exact ⟨_, _, rr, rfl, by simp [placed]⟩

private theorem padded_agreement {k : ℕ} (c : MCode k) (m : ℕ) (b : Bool) (T : ℕ)
    (clock : T < 2 ^ ((encodeHeader (selfHeader c m)).length ^ 2))
    (room :
      c.toTM.RunsInSpace (encodeHeader (selfHeader c m))
        (m * (encodeHeader (selfHeader c m)).length))
    (halt : c.evalSteps (encodeHeader (selfHeader c m)) T = some [b]) :
    MultiTapeTM.indicator language (encodeHeader (selfHeader c m)) = !b := by
  obtain ⟨aux, flag, hs, hc, he, init⟩ := begin_self c m
  obtain ⟨j, z, run, done, ans⟩ :=
    simulation_run c _ m b T clock room halt aux flag hs hc he init
  exact answer_eq (selfHeader c m) run done ans

private theorem pad_le (c b t pad : List Bool) :
    pad.length ≤ (sampleHeader c b t pad).length := by
  simp only [sampleHeader, List.length_append]; omega

-- Choose the padding after the machine and its affine space constants have been fixed.
private theorem contradict_sample {k : ℕ} (c : MCode k) (u v : ℕ)
    (hd : Decides c.toTM language) (hs : SpaceBoundedBy c.toTM (fun n => u * n + v))
    (sample : ℕ → List Bool) (large : ∀ m, m ≤ (sample m).length)
    (flip_answer :
      ∀ m b T,
        T < 2 ^ ((sample m).length ^ 2) →
          c.toTM.RunsInSpace (sample m) (m * (sample m).length) →
            c.evalSteps (sample m) T = some [b] →
              MultiTapeTM.indicator language (sample m) = !b) :
    False := by
  obtain ⟨N, hN⟩ := eventually_halted c hd hs
  let m := N + u + v + 1
  let x := sample m
  let n := x.length
  have hlen : m ≤ n := large m
  have one : 1 ≤ n := by dsimp [m] at hlen; omega
  have space : u * n + v ≤ m * n := by
    have hv := Nat.mul_le_mul_left v one
    dsimp only [m]; nlinarith
  have htime := hN x (show N ≤ n by dsimp [m] at hlen; omega)
  let t := 2 ^ (n ^ 2) - 1
  have ht : t < 2 ^ (n ^ 2) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have no := flip_answer m (MultiTapeTM.indicator language x) t ht ((hs x).mono space) htime
  change MultiTapeTM.indicator language x = !(MultiTapeTM.indicator language x) at no
  generalize MultiTapeTM.indicator language x = bit at no
  cases bit <;> contradiction

private theorem language_not_linear : language ∉ DSPACE (fun n => n) := by
  intro hL
  obtain ⟨u, v, k, c, hd, hs, _⟩ := mem_DSPACE_iff_exists_code.mp hL
  apply
    contradict_sample c u v hd hs (fun m => encodeHeader (selfHeader c m)) _
      (padded_agreement c)
  intro m
  calc
    m = (List.replicate m true).length := List.length_replicate.symm
    _ ≤ _ := pad_le _ _ _ _

end Separation

/-- **Deterministic space hierarchy: quadratic versus linear space.** There is a language $L$
of bitstrings that lies in $\mathrm{DSPACE}(n^2)$ but not in $\mathrm{DSPACE}(n)$, the
deterministic space classes of multi-tape Turing machines for the space bounds $n \mapsto n^2$
and $n \mapsto n$.

Source: R. W. Stearns, J. Hartmanis, and P. M. Lewis
II, "Hierarchies of memory limited computations", Proceedings of the Sixth Annual
Symposium on Switching Circuit Theory and Logical Design (1965), 179-190. -/
public theorem space_hierarchy :
    ∃ L : Set (List Bool), L ∈ Cslib.Turing.MultiTapeTM.DSPACE (fun n => n ^ 2) ∧
      L ∉ Cslib.Turing.MultiTapeTM.DSPACE (fun n => n) :=
  ⟨language, language_quadratic, Separation.language_not_linear⟩

end MetaMathlibExt.Complexity.KeyTheorems.SpaceHierarchy
