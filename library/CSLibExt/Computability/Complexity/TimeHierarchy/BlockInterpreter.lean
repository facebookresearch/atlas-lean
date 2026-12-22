/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.Universal.Clocked
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.TuringMachine.Program
import Mathlib.Data.Fintype.OfMap
import MathlibExt.Computability.TuringMachine.StackEmbedding

/-!
# A fixed interpreter for batched prefix updates

A fixed binary stack program looks up the serialized prefixes of a variable number of words.
When the key is within the compiled table’s length bound and the reply is correctly framed, the
program returns the specified bit or reattaches the saved tails to the replacement prefixes.
-/

open MetaMathlibExt.BitstringEncoding (delimit)
open Cslib.Turing.Universal.Clocked (cell)

namespace MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy.Scan

open _root_.Turing MetaMathlibExt.TM2Program Function

private inductive Port where | src | limits | hot | cold
  deriving DecidableEq
private inductive PC where | start | hot | skip | cold | done
private abbrev Store := Port → List Bool
private abbrev Op := TM2.Stmt (fun _ : Port => Bool) PC Bool
private abbrev Cf := TM2.Cfg (fun _ : Port => Bool) PC Bool
private def store (s q h c : List Bool) : Store
  | .src => s | .limits => q | .hot => h | .cold => c
private def cfg (l : PC) (v : Bool) (s q h c : List Bool) : Cf := ⟨some l, v, store s q h c⟩
private def go (l : PC) : Op := .goto fun _ => l
private def testPop (p : Port) (yes no : Op) : Op :=
  .pop p (fun _ o => o.getD false) (.branch id yes no)
private def emit (p : Port) (l : PC) : Op := .pop .src (fun _ o => o.getD false)
  (.push p (fun _ => true) (.push p id (go l)))
private def stopField (l : PC) : Op := .push .hot (fun _ => false) (.push .cold
    (fun _ => false) (go l))
private def splitProg : PC → Op
  | .start => .peek .limits (fun _ o => o.isSome) (.branch id (go .hot) (go .done))
  | .hot => testPop .limits (testPop .src (emit .hot .hot) (stopField .skip)) (go .cold)
  | .cold => testPop .src (emit .cold .cold) (stopField .start)
  | .skip => testPop .limits (go .skip) (go .start)
  | .done => .halt

/-- Encode each payload bit as a marker followed by the bit. -/
private def payload : List Bool → List Bool
  | [] => []
  | b :: bs => true :: b :: payload bs

private theorem delimit_eq_payload (w : List Bool) : delimit w = payload w ++ [false] := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [delimit, payload, ih]

private theorem prepend_bit (b : Bool) (w : List Bool) (acc : List Bool) :
    (payload (b :: w)).reverse ++ acc = (payload w).reverse ++ b :: true :: acc := by simp [payload]

private theorem eqCfg {a b : Cf} (l : a.l = b.l) (v : a.var = b.var) (s : ∀ p,
    a.stk p = b.stk p) : a = b := by
  cases a; cases b; cases l; cases v; cases funext s; rfl

-- Each display equation below is one transition of a fixed finite program, not a list-cost model.
private theorem hot_bit (v b : Bool) (s q h c : List Bool) : Run splitProg 1
    (cfg .hot v (true :: b :: s) (true :: q) h c) (cfg .hot b s q (b :: true :: h) c) := by
  apply Run.single
  refine eqCfg rfl rfl ?_
  intro p
  cases p <;> rfl

private theorem cold_bit (v b : Bool) (s q h c : List Bool) : Run splitProg 1
    (cfg .cold v (true :: b :: s) q h c) (cfg .cold b s q h (b :: true :: c)) := by
  apply Run.single
  refine eqCfg rfl rfl ?_
  intro p
  cases p <;> rfl

private theorem start (v b : Bool) (s q h c : List Bool) : Run splitProg 1
    (cfg .start v s (b :: q) h c) (cfg .hot true s (b :: q) h c) := Run.single rfl

private theorem hot_zero (v : Bool) (s q h c : List Bool) : Run splitProg 1
    (cfg .hot v s (false :: q) h c) (cfg .cold false s q h c) := by
  apply Run.single; refine eqCfg rfl rfl ?_; intro p; cases p <;> rfl

private theorem hot_end (v : Bool) (s q h c : List Bool) : Run splitProg 1
    (cfg .hot v (false :: s) (true :: q) h c) (cfg .skip false s q (false :: h) (false :: c)) := by
  apply Run.single; refine eqCfg rfl rfl ?_; intro p; cases p <;> rfl

private theorem cold_end (v : Bool) (s q h c : List Bool) : Run splitProg 1
    (cfg .cold v (false :: s) q h c) (cfg .start false s q (false :: h) (false :: c)) := by
  apply Run.single; refine eqCfg rfl rfl ?_; intro p; cases p <;> rfl

private theorem skip_bit (v b : Bool) (s q h c : List Bool) : Run splitProg 1
    (cfg .skip v s (b :: q) h c) (cfg (if b then .skip else .start) b s q h c) := by
  cases b <;> apply Run.single <;> refine eqCfg rfl rfl ?_ <;> intro p <;> cases p <;> rfl

private theorem cold_field (v : Bool) (w s q h c : List Bool) : Run splitProg (w.length + 1)
    (cfg .cold v (delimit w ++ s) q h c)
    (cfg .start false s q (false :: h) ((delimit w).reverse ++ c)) := by
  induction w generalizing v c with
  | nil => exact cold_end ..
  | cons b w ih =>
    have z := (cold_bit v b (delimit w ++ s) q h c).trans (ih b (b :: true :: c))
    simpa [delimit, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using z

private theorem skip_quota (v : Bool) (n : ℕ) (s q h c : List Bool) : Run splitProg (n + 1)
    (cfg .skip v s (cell n ++ q) h c) (cfg .start false s q h c) := by
  induction n generalizing v with
  | zero => exact skip_bit v false ..
  | succ n ih =>
    simpa [cell, List.replicate_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (skip_bit v true s (cell n ++ q) h c).trans (ih true)

private theorem hot_field (v : Bool) (w : List Bool) (n : ℕ) (s q h c : List Bool) :
    RunLe splitProg (n + w.length + 2) (cfg .hot v (delimit w ++ s) (cell n ++ q) h c)
      (cfg .start false s q ((delimit (w.take n)).reverse ++ h) ((delimit (w.drop n)).reverse ++
        c)) := by
  induction n generalizing w h c v with
  | zero =>
    exact ((hot_zero v (delimit w ++ s) q h c).trans (cold_field false w s q h c)).le (by omega)
  | succ n ih =>
    cases w with
    | nil =>
      exact ((hot_end v s (cell n ++ q) h c).trans (skip_quota false n s q _ _)).le
        (by simp; omega)
    | cons b w =>
      have r := (hot_bit v b (delimit w ++ s) (cell n ++ q) h c).le le_rfl
      have z := r.trans (ih b w (b :: true :: h) c)
      apply RunLe.mono _ (show 1 + (n + w.length + 2) ≤ n + 1 + (b :: w).length + 2 by simp; omega)
      simpa [delimit, cell, List.replicate_succ] using z

/-- Step bound for separating the requested prefixes from the remaining data. -/
@[expose] public def bound (fields : List (ℕ × List Bool)) : ℕ :=
  (fields.map fun f => f.1 + f.2.length + 3).sum + 1

private theorem split_all (fields : List (ℕ × List Bool)) (v : Bool) (h c : List Bool) :
    RunLe splitProg (bound fields)
      (cfg .start v (fields.flatMap fun f => delimit f.2) (fields.flatMap fun f => cell f.1) h c)
      (cfg .done false [] []
        ((fields.flatMap fun f => delimit (f.2.take f.1)).reverse ++ h)
        ((fields.flatMap fun f => delimit (f.2.drop f.1)).reverse ++ c)) := by
  induction fields generalizing v h c with
  | nil => exact (Run.single rfl).le le_rfl
  | cons f fs ih =>
    obtain ⟨n, w⟩ := f
    let s := fs.flatMap fun f => delimit f.2
    let q := fs.flatMap fun f => cell f.1
    have a : Run splitProg 1 (cfg .start v (delimit w ++ s) (cell n ++ q) h c)
        (cfg .hot true (delimit w ++ s) (cell n ++ q) h c) := by
      cases n <;> exact start ..
    have r := ((a.le le_rfl).trans (hot_field true w n s q h c)).trans (ih false _ _)
    simpa [bound, s, q, List.append_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using r

private def pushBit (p : Port) (l : PC) : Op := .pop p (fun _ o => o.getD false)
  (.push .src (fun _ => true) (.push .src id (go l)))

private def joinProg : PC → Op
  | .start => .peek .hot (fun _ o => o.isSome) (.branch id (go .hot) (go .done))
  | .hot => testPop .hot (pushBit .hot .hot) (go .cold)
  | .cold => testPop .cold (pushBit .cold .cold) (.push .src (fun _ => false) (go .start))
  | _ => .halt

private theorem append_hot (w : List Bool) (v : Bool) (s q h c : List Bool) :
    Run joinProg (w.length + 1) (cfg .hot v s q (delimit w ++ h) c)
      (cfg .cold false ((payload w).reverse ++ s) q h c) := by
  induction w generalizing v s with
  | nil =>
    apply Run.single; refine eqCfg rfl rfl ?_; intro p; cases p <;> rfl
  | cons b w ih =>
    have a : Run joinProg 1 (cfg .hot v s q (delimit (b :: w) ++ h) c)
        (cfg .hot b (b :: true :: s) q (delimit w ++ h) c) := by
      apply Run.single; refine eqCfg rfl rfl ?_; intro p; cases p <;> rfl
    simpa [prepend_bit, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      a.trans (ih b (b :: true :: s))

private theorem append_cold (w : List Bool) (v : Bool) (s q h c : List Bool) :
    Run joinProg (w.length + 1) (cfg .cold v s q h (delimit w ++ c))
      (cfg .start false ((delimit w).reverse ++ s) q h c) := by
  induction w generalizing v s with
  | nil =>
    apply Run.single; refine eqCfg rfl rfl ?_; intro p; cases p <;> rfl
  | cons b w ih =>
    have a : Run joinProg 1 (cfg .cold v s q h (delimit (b :: w) ++ c))
        (cfg .cold b (b :: true :: s) q h (delimit w ++ c)) := by
      apply Run.single; refine eqCfg rfl rfl ?_; intro p; cases p <;> rfl
    simpa [delimit, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      a.trans (ih b (b :: true :: s))

private theorem delimit_append (a b : List Bool) : delimit (a ++ b) = payload a ++ delimit b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [delimit, payload, ih]

private theorem join_all (fields : List (List Bool × List Bool)) (v : Bool) (s q : List Bool) :
    Run joinProg ((fields.map fun f => f.1.length + f.2.length + 3).sum + 1)
      (cfg .start v s q (fields.flatMap fun f => delimit f.1) (fields.flatMap fun f => delimit f.2))
      (cfg .done false ((fields.flatMap fun f => delimit (f.1 ++ f.2)).reverse ++ s) q [] []) := by
  induction fields generalizing s v with
  | nil => exact Run.single rfl
  | cons f fs ih =>
    obtain ⟨a, b⟩ := f
    let h := fs.flatMap fun f => delimit f.1
    let c := fs.flatMap fun f => delimit f.2
    have z : Run joinProg 1 (cfg .start v s q (delimit a ++ h) (delimit b ++ c))
        (cfg .hot true s q (delimit a ++ h) (delimit b ++ c)) := by cases a <;> exact Run.single rfl
    have r := ((z.trans (append_hot a true s q h (delimit b ++ c))).trans
      (append_cold b false _ q h c)).trans (ih false _)
    simpa [h, c, delimit_append, List.append_assoc, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using r

end MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy.Scan
namespace MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy.Lookup

open _root_.Turing MetaMathlibExt.TM2Program

private inductive Table where
  | leaf (reply : List Bool)
  | branch (zero one : Table)

private def bytes : Table → List Bool
  | .leaf reply => false :: delimit reply
  | .branch z o => true :: (cell (bytes z).length ++ (bytes z ++ bytes o))

private inductive Path : Table → List Bool → List Bool → Prop
  | leaf (v : List Bool) : Path (.leaf v) [] v
  | zero {k v z o} : Path z k v → Path (.branch z o) (false :: k) v
  | one {k v z o} : Path o k v → Path (.branch z o) (true :: k) v

private inductive K where | table | key | counter | out
  deriving DecidableEq
private inductive L where | root | dropHeader | countHeader | skipBytes | readLeaf | done
private abbrev Op := TM2.Stmt (fun _ : K => Bool) L Bool
private abbrev Cf := TM2.Cfg (fun _ : K => Bool) L Bool
private def cfg (l : L) (v : Bool) (t k c o : List Bool) : Cf :=
  ⟨some l, v, fun | .table => t | .key => k | .counter => c | .out => o⟩
private def go (l : L) : Op := .goto fun _ => l
private def testBit (p : K) (a b : Op) : Op := .pop p (fun _ o => o.getD false) (.branch id a b)
private def prog : L → Op
  | .root => testBit .table (testBit .key (go .countHeader) (go .dropHeader)) (go .readLeaf)
  | .dropHeader => testBit .table (go .dropHeader) (go .root)
  | .countHeader =>
    testBit .table (.push .counter (fun _ => true) (go .countHeader)) (go .skipBytes)
  | .skipBytes => .pop .counter (fun _ o => o.isSome) (.branch id
      (.pop .table (fun v _ => v) (go .skipBytes)) (go .root))
  | .readLeaf =>
    testBit .table (.pop .table (fun _ o => o.getD false) (.push .out id (go .readLeaf)))
      (go .done)
  | .done => .halt

private theorem eqCfg {a b : Cf} (l : a.l = b.l) (v : a.var = b.var) (s : ∀ p,
    a.stk p = b.stk p) : a = b := by
  cases a; cases b; cases l; cases v; cases funext s; rfl

private theorem leafRun (w tail key acc : List Bool) (u : Bool) :
    Run prog (w.length + 1) (cfg .readLeaf u (delimit w ++ tail) key [] acc)
      (cfg .done false tail key [] (w.reverse ++ acc)) := by
  induction w generalizing acc u with
  | nil => apply Run.single; refine eqCfg rfl rfl ?_; intro p; cases p <;> rfl
  | cons b w ih =>
    have a : Run prog 1 (cfg .readLeaf u (delimit (b :: w) ++ tail) key [] acc)
        (cfg .readLeaf b (delimit w ++ tail) key [] (b :: acc)) := by
      apply Run.single; refine eqCfg rfl rfl ?_; intro p; cases p <;> rfl
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using a.trans (ih (b :: acc) b)

private theorem dropRun (n : ℕ) (t k o : List Bool) (u : Bool) :
    Run prog (n + 1) (cfg .dropHeader u (List.replicate n true ++ false :: t) k [] o)
      (cfg .root false t k [] o) := by
  induction n generalizing u with
  | zero => apply Run.single; refine eqCfg rfl rfl ?_; intro p; cases p <;> rfl
  | succ n ih =>
    have a : Run prog 1 (cfg .dropHeader u (List.replicate (n + 1) true ++ false :: t) k [] o)
        (cfg .dropHeader true (List.replicate n true ++ false :: t) k [] o) := by
      apply Run.single; refine eqCfg rfl rfl ?_; intro p; cases p <;> rfl
    simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using a.trans (ih true)

private theorem countRun (n m : ℕ) (t k o : List Bool) (u : Bool) :
    Run prog (n + 1) (cfg .countHeader u (List.replicate n true ++
      false :: t) k (List.replicate m true) o)
      (cfg .skipBytes false t k (List.replicate (n + m) true) o) := by
  induction n generalizing u m with
  | zero =>
    simp only [Nat.zero_add]; apply Run.single; refine eqCfg rfl rfl ?_; intro p; cases p <;> rfl
  | succ n ih =>
    have a : Run prog 1 (cfg .countHeader u (List.replicate (n + 1) true ++
      false :: t) k (List.replicate m true) o)
        (cfg .countHeader true (List.replicate n true ++
          false :: t) k (List.replicate (m + 1) true) o) := by
      apply Run.single; refine eqCfg rfl rfl ?_; intro p; cases p <;> rfl
    simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using a.trans (ih (m + 1) true)

private theorem skipRun (skip t k o : List Bool) (u : Bool) :
    Run prog (skip.length + 1) (cfg .skipBytes u (skip ++ t) k (List.replicate skip.length true) o)
      (cfg .root false t k [] o) := by
  induction skip generalizing u with
  | nil => apply Run.single; refine eqCfg rfl rfl ?_; intro p; cases p <;> rfl
  | cons b bs ih =>
    have a : Run prog 1 (cfg .skipBytes u ((b :: bs) ++
      t) k (List.replicate (b :: bs).length true) o)
        (cfg .skipBytes true (bs ++ t) k (List.replicate bs.length true) o) := by
      apply Run.single; refine eqCfg rfl rfl ?_; intro p; cases p <;> rfl
    simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using a.trans (ih true)

private theorem lookupRun {tree : Table} {key reply : List Bool} (valid : Path tree key reply)
    (tail acc : List Bool) (u : Bool) : ∃ rest,
    RunLe prog (3 * (bytes tree).length + 3) (cfg .root u (bytes tree ++ tail) key [] acc)
      (cfg .done false rest [] [] (reply.reverse ++ acc)) := by
  induction valid generalizing tail u with
  | leaf reply =>
    have a : Run prog 1 (cfg .root u (bytes (.leaf reply) ++ tail) [] [] acc)
        (cfg .readLeaf false (delimit reply ++ tail) [] [] acc) := by
      apply Run.single; refine eqCfg rfl rfl ?_; intro p; cases p <;> rfl
    exact ⟨tail, (a.trans (leafRun reply tail [] acc false)).le (by simp [bytes]; omega)⟩
  | @zero key reply z o _ ih =>
    let T := bytes z ++ (bytes o ++ tail)
    have a : Run prog 1 (cfg .root u (bytes (.branch z o) ++ tail) (false :: key) [] acc)
        (cfg .dropHeader false (List.replicate (bytes z).length true ++
          false :: T) key [] acc) := by
      apply Run.single
      refine eqCfg rfl rfl ?_
      intro p
      cases p <;> simp [T, cfg, bytes, cell, prog, testBit, TM2.stepAux, go,
        Function.update, List.append_assoc]
    obtain ⟨r, hr⟩ := ih (bytes o ++ tail) false
    have d := dropRun (bytes z).length T key acc false
    simp only [T] at d
    exact ⟨r, (((a.trans d).le le_rfl).trans hr).mono (by simp [bytes, cell]; omega)⟩
  | @one key reply z o _ ih =>
    let T := bytes z ++ (bytes o ++ tail)
    have a : Run prog 1 (cfg .root u (bytes (.branch z o) ++ tail) (true :: key) [] acc)
        (cfg .countHeader true (List.replicate (bytes z).length true ++
          false :: T) key [] acc) := by
      apply Run.single
      refine eqCfg rfl rfl ?_
      intro p
      cases p <;> simp [T, cfg, bytes, cell, prog, testBit, TM2.stepAux, go,
        Function.update, List.append_assoc]
    have d := countRun (bytes z).length 0 T key acc true
    simp only [T, Nat.add_zero] at d
    obtain ⟨r, hr⟩ := ih tail false
    have p := (a.trans d).trans (skipRun (bytes z) (bytes o ++ tail) key acc false)
    exact ⟨r, ((p.le le_rfl).trans hr).mono (by simp [bytes, cell]; omega)⟩

private def tabulate (f : List Bool → List Bool) : ℕ → List Bool → Table
  | 0, pre => .branch (.leaf (f pre.reverse)) (.leaf [])
  | r + 1, pre => .branch (.leaf (f pre.reverse))
      (.branch (tabulate f r (false :: pre)) (tabulate f r (true :: pre)))

private theorem query_path (f : List Bool →
    List Bool) (r : ℕ) (pre w : List Bool) (h : w.length ≤ r) :
    Path (tabulate f r pre) (delimit w) (f (pre.reverse ++ w)) := by
  induction r generalizing w pre with
  | zero =>
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    simpa [delimit, tabulate] using (Path.zero (o := Table.leaf []) (Path.leaf (f pre.reverse)))
  | succ r ih =>
    cases w with
    | nil => simp only [delimit, tabulate, List.append_nil]; exact .zero (.leaf _)
    | cons b w =>
      have hr : w.length ≤ r := by simpa using h
      apply Path.one
      cases b with
      | false => exact .zero (by simpa using ih (false :: pre) w hr)
      | true => exact .one (by simpa using ih (true :: pre) w hr)

end MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy.Lookup

namespace MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy.Host

open _root_.Turing MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding Function

private inductive R where
  | raw | revRaw | tmp | masterTree | masterLim | src | lim | hot | cold | cNorm | key | tree
  | cnt | answer | joined
  deriving DecidableEq
private inductive PC where
  | begin | rawBack | getTree | getLim | getTail | wrapInput | copyLim | limBack | copyTree
  | treeBack
  | split (p : Scan.PC) | wrapHot | revCold | lookup (p : Lookup.L) | unpack
  | join (p : Scan.PC) | revMain
private abbrev St := R → List Bool
private abbrev Op := TM2.Stmt (fun _ : R => Bool) PC Bool
private abbrev Cfg := TM2.Cfg (fun _ : R => Bool) PC Bool
private def atPC (l : PC) (v : Bool) (s : St) : Cfg := ⟨some l, v, s⟩
private def go (l : PC) : Op := .goto fun _ => l
private def move (r dst : R) (l next : PC) : Op :=
  .peek r (fun _ o => o.isSome) (.branch id
    (.pop r (fun _ o => o.getD false) (.push dst id (go l))) (go next))
private def dup (r a b : R) (l next : PC) : Op :=
  .peek r (fun _ o => o.isSome) (.branch id
    (.pop r (fun _ o => o.getD false) (.push a id (.push b id (go l)))) (go next))
private def wrap (r dst : R) (l next : PC) : Op :=
  .peek r (fun _ o => o.isSome) (.branch id
    (.pop r (fun _ o => o.getD false) (.push dst id (.push dst (fun _ => true) (go l)))) (go next))
private def get (r dst : R) (l : PC) (onEnd : Op) : Op :=
  .pop r (fun _ o => o.getD false) (.branch id
    (.pop r (fun _ o => o.getD false) (.push dst id (go l))) onEnd)
private def splitMap : Scan.Port → R
  | .src => .src | .limits => .lim | .hot => .hot | .cold => .cold
private def joinMap : Scan.Port → R
  | .src => .joined | .limits => .lim | .hot => .answer | .cold => .cNorm
private def lookupMap : Lookup.K → R
  | .table => .tree | .key => .key | .counter => .cnt | .out => .answer
private def splitE : SEmb (fun _ : Scan.Port => Bool) (fun _ : R => Bool) :=
  ⟨splitMap, by intro x y h; cases x <;> cases y <;> first | rfl | contradiction, fun _ => .refl _⟩
private def joinE : SEmb (fun _ : Scan.Port => Bool) (fun _ : R => Bool) :=
  ⟨joinMap, by intro x y h; cases x <;> cases y <;> first | rfl | contradiction, fun _ => .refl _⟩
private def lookupE : SEmb (fun _ : Lookup.K => Bool) (fun _ : R => Bool) :=
  ⟨lookupMap, by intro x y h; cases x <;> cases y <;> first | rfl | contradiction, fun _ => .refl _⟩

private def worker : PC → Op
  | .begin => dup .raw .revRaw .tmp .begin .rawBack
  | .rawBack => move .tmp .raw .rawBack .getTree
  | .getTree => get .raw .masterTree .getTree (go .getLim)
  | .getLim => get .raw .masterLim .getLim (go .getTail)
  | .getTail => get .raw .src .getTail (.push .src (fun _ => false) (go .wrapInput))
  | .wrapInput => wrap .revRaw .src .wrapInput .copyLim
  | .copyLim => dup .masterLim .lim .tmp .copyLim .limBack
  | .limBack => move .tmp .masterLim .limBack .copyTree
  | .copyTree => dup .masterTree .tree .tmp .copyTree .treeBack
  | .treeBack => move .tmp .masterTree .treeBack (.split .start)
  | .split .done => .push .key (fun _ => false) (go .wrapHot)
  | .split p => mapS splitE PC.split (Scan.splitProg p)
  | .wrapHot => wrap .hot .key .wrapHot .revCold
  | .revCold => move .cold .cNorm .revCold (.lookup .root)
  | .lookup .done => go .unpack
  | .lookup p => mapS lookupE PC.lookup (Lookup.prog p)
  | .unpack => .pop .answer (fun _ o => o.getD false) (.branch id
      (.pop .answer (fun _ o => o.getD false) .halt) (go (.join .start)))
  | .join .done => go .revMain
  | .join p => mapS joinE PC.join (Scan.joinProg p)
  | .revMain => move .joined .src .revMain .copyLim

private theorem embedsSplit : Embeds splitE PC.split Scan.splitProg worker := by
  intro p; cases p <;> first | exact Or.inl rfl | exact Or.inr rfl
private theorem embedsJoin : Embeds joinE PC.join Scan.joinProg worker := by
  intro p; cases p <;> first | exact Or.inl rfl | exact Or.inr rfl
private theorem embedsLookup : Embeds lookupE PC.lookup Lookup.prog worker := by
  intro p; cases p <;> first | exact Or.inl rfl | exact Or.inr rfl

end MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy.Host

namespace MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy.Host
open _root_.Turing MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding Function

private def token (tag : Bool) (b : Bool) : List Bool := if tag then [true, b] else [b]
private def putRev (tag : Bool) (w : List Bool) := w.reverse.flatMap (token tag)
private def mvEffect (S : St) (r t : R) (tag : Bool) :=
  update (update S r []) t (putRev tag (S r) ++ S t)
private def dupEffect (S : St) (r a b : R) :=
  update (update (update S r []) a ((S r).reverse ++ S a)) b ((S r).reverse ++ S b)
private def mv1 (S : St) (r t : R) (tag b : Bool) (xs : List Bool) :=
  update (update S r xs) t (token tag b ++ S t)
private def dup1 (S : St) (r a b : R) (x : Bool) (xs : List Bool) :=
  update (update (update S r xs) a (x :: S a)) b (x :: S b)

private theorem move_run (l next : PC) (r t : R) (tag : Bool) (hrt : r ≠ t)
    (hp : worker l = if tag then wrap r t l next else move r t l next) (S : St) (u : Bool) :
    Run worker ((S r).length + 1) (atPC l u S) (atPC next false (mvEffect S r t tag)) := by
  generalize hex : S r = w
  induction w generalizing S u with
  | nil =>
    have he : mvEffect S r t tag = S := by
      unfold mvEffect
      rw [hex]
      simp only [putRev, List.reverse_nil, List.flatMap_nil, List.nil_append]
      rw [← hex, update_eq_self, update_eq_self]
    rw [he]
    apply Run.single
    cases tag <;> simp [hp, move, wrap, go, TM2.stepAux, hex, atPC]
  | cons x w ih =>
    let U := mv1 S r t tag x w
    have htr := Ne.symm hrt
    have eqU : U r = w := by simp [U, mv1, hrt]
    have a : Run worker 1 (atPC l u S) (atPC l x U) := by
      apply Run.single
      cases tag <;> simp [hp, wrap, move, go, TM2.stepAux, U, mv1, token, hex, htr, atPC]
    have eq : mvEffect U r t tag = mvEffect S r t tag := by
      funext j
      by_cases h : j = t
      · subst j; simp [mvEffect, U, mv1, hex, hrt, putRev, List.append_assoc]
      · by_cases g : j = r <;> simp_all [mvEffect, U, mv1, update]
    simpa [eq, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using a.trans (ih U x eqU)

private theorem dup_run (l next : PC) (r a b : R) (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b)
    (hp : worker l = dup r a b l next) (S : St) (u : Bool) : Run worker ((S r).length + 1)
      (atPC l u S) (atPC next false (dupEffect S r a b)) := by
  generalize hex : S r = w
  induction w generalizing S u with
  | nil =>
    have he : dupEffect S r a b = S := by
      unfold dupEffect; rw [hex]; simp only [List.reverse_nil, List.nil_append]
      rw [← hex, update_eq_self, update_eq_self, update_eq_self]
    rw [he]; apply Run.single; simp [hp, dup, go, TM2.stepAux, hex, atPC]
  | cons x w ih =>
    let U := dup1 S r a b x w
    have eqU : U r = w := by simp [U, dup1, hra, hrb]
    have s : Run worker 1 (atPC l u S) (atPC l x U) := by
      apply Run.single
      simp [hp, dup, go, TM2.stepAux, U, dup1, hex, Ne.symm hra, Ne.symm hrb, Ne.symm hab, atPC]
    have eq : dupEffect U r a b = dupEffect S r a b := by
      funext j
      by_cases h : j = b
      · subst j; simp [dupEffect, hra, hrb, U, dup1, hex]
      · by_cases g : j = a
        · subst j; simp [dupEffect, hra, hrb, U, dup1, hex, hab]
        · by_cases v : j = r <;> simp_all [dupEffect, U, dup1, update]
    simpa [eq, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using s.trans (ih U x eqU)

private def getEffect (S : St) (r t : R) (w tail : List Bool) :=
  update (update S r tail) t (w.reverse ++ S t)

private theorem get_run (l : PC) (onEnd : Op) (r t : R) (hrt : r ≠ t) (hp : worker l =
    get r t l onEnd)
    (w tail : List Bool) (S : St) (u : Bool) (h : S r = delimit w ++ tail) :
    Run worker (w.length + 1) (atPC l u S) (TM2.stepAux onEnd false (getEffect S r t w tail)) := by
  induction w generalizing u S with
  | nil =>
    apply Run.single
    have eq : getEffect S r t [] tail = update S r tail := by
      simp only [getEffect, List.reverse_nil, List.nil_append]
      rw [← update_of_ne (Ne.symm hrt) tail S, update_eq_self]
    simp [hp, get, TM2.stepAux, eq, h, delimit]
  | cons b w ih =>
    let U := mv1 S r t false b (delimit w ++ tail)
    have eqU : U r = delimit w ++ tail := by simp [U, mv1, hrt]
    have a : Run worker 1 (atPC l u S) (atPC l b U) := by
      apply Run.single
      simp [hp, get, go, TM2.stepAux, atPC, h, U, mv1, token, delimit, Ne.symm hrt]
    have eq : getEffect U r t w tail = getEffect S r t (b :: w) tail := by
      funext j
      by_cases h₁ : j = t
      · subst j; simp [getEffect, U, mv1, token]
      · by_cases h₂ : j = r <;> simp_all [getEffect, U, mv1, update]
    simpa [eq, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using a.trans (ih U b eqU)

private theorem putRev_false (w : List Bool) : putRev false w = w.reverse := by
  unfold putRev
  generalize w.reverse = a
  induction a with | nil => rfl | cons b a h => simp [token, h]
private theorem trueBytes (w : List Bool) : w.flatMap (token true) = Scan.payload w := by
  induction w with | nil => rfl | cons b w h => simp [token, Scan.payload, h]
private theorem putRev_true (w : List Bool) : putRev true w = Scan.payload w.reverse := trueBytes _

private def standby (table limits work pad rest : List Bool) : St
  | .masterTree => table.reverse | .masterLim => limits.reverse | .src => work
  | .raw => pad | .tree => rest | _ => []

/-- The complete self-input, containing the table, quotas, initialization suffix and padding. -/
@[expose] public def input (table limits initial pad : List Bool) :=
  delimit table ++ (delimit limits ++ (delimit initial.reverse ++ pad))

private theorem loadInput (table limits initial pad : List Bool) :
    let w := input table limits initial pad
    Run worker (3 * w.length + table.length + limits.length + initial.length + 6)
      (atPC .begin false (update (fun _ => []) .raw w))
      (atPC .copyLim false (standby table limits (delimit w ++ initial) pad [])) := by
  intro w
  let A := update (fun _ : R => []) .raw w
  let B := dupEffect A .raw .revRaw .tmp
  let C := mvEffect B .tmp .raw false
  let r := delimit limits ++ (delimit initial.reverse ++ pad)
  let s := delimit initial.reverse ++ pad
  let D := getEffect C .raw .masterTree table r
  let E := getEffect D .raw .masterLim limits s
  let F := getEffect E .raw .src initial.reverse pad
  let G := update F R.src (false :: F .src)
  have a := dup_run .begin .rawBack .raw .revRaw .tmp (by decide) (by decide)
    (by decide) rfl A false
  have b := move_run .rawBack .getTree .tmp .raw false (by decide) rfl B false
  have hc : C .raw = delimit table ++ r := by
    simp [C, B, A, mvEffect, dupEffect, putRev_false, update, w, input, r]
  have c := get_run .getTree (go .getLim) .raw .masterTree (by decide) rfl table r C false hc
  have d := get_run .getLim (go .getTail) .raw .masterLim (by decide) rfl limits s D false
    (by simp [D, getEffect, r, s])
  have e := get_run .getTail (.push .src (fun _ => false) (go .wrapInput)) .raw .src
    (by decide) rfl initial.reverse pad E false (by simp [E, getEffect, s])
  have f := move_run .wrapInput .copyLim .revRaw .src true (by decide) rfl G false
  have eq : mvEffect G .revRaw .src true = standby table limits (delimit w ++
    initial) pad [] := by
    funext j; cases j <;> simp [standby, G, F, E, D, C, B, A, getEffect, mvEffect, dupEffect,
      putRev_false, putRev_true, update, Scan.delimit_eq_payload, List.append_assoc]
  have hab := a.trans b
  change Run worker _ _ (atPC .getLim false D) at c
  change Run worker _ _ (atPC .getTail false E) at d
  change Run worker _ _ (atPC .wrapInput false G) at e
  have run := (((hab.trans c).trans d).trans e).trans f
  rw [eq] at run
  refine run.of_eq ?_
  simp [A, B, C, D, E, F, G, update, mvEffect, dupEffect, getEffect]
  omega

end MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy.Host

namespace MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy.Host
open _root_.Turing MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding Function

private theorem localRun {I J : Type} [DecidableEq I] {P : J → TM2.Stmt (fun _ : I => Bool) J Bool}
    (E : SEmb (fun _ : I => Bool) (fun _ : R => Bool)) (label : J →
      PC) (emb : Embeds E label P worker)
    {l l' : J} {v v' : Bool} {S S' : I → List Bool} {n : ℕ} {W W' : St}
    (run : RunLe P n ⟨some l, v, S⟩ ⟨some l', v', S'⟩)
    (pre : Agree E S W) (post : Agree E S' W') (fr : Frame E W W') :
    RunLe worker n (atPC (label l) v W) (atPC (label l') v' W') := by
  obtain ⟨T, h, ha, hf⟩ := runLe_embed label emb run pre
  have eq : T = W' := by
    funext j
    by_cases h : ∃ i, E.e i = j
    · obtain ⟨i, rfl⟩ := h; exact (ha i).trans (post i).symm
    · have ne : ∀ i, E.e i ≠ j := fun i hi => h ⟨i, hi⟩
      exact (hf j ne).trans (fr j ne).symm
  exact eq ▸ h

private def splitOut (S : St) (h c : List Bool) : St
  | .src | .lim => [] | .hot => h | .cold => c | j => S j
private def joinOut (S : St) (w : List Bool) : St
  | .joined => w | .lim | .answer | .cNorm => [] | j => S j
private def lookupOut (S : St) (rest ans : List Bool) : St
  | .tree => rest | .key | .cnt => [] | .answer => ans | j => S j

/-- The serialized input segments. -/
@[expose] public def inputs (fs : List (ℕ × List Bool)) := fs.flatMap fun f => delimit f.2
/-- The serialized prefix quotas. -/
@[expose] public def limits (fs : List (ℕ × List Bool)) := fs.flatMap fun f => cell f.1
/-- The serialized prefixes cut to their quotas. -/
@[expose] public def heads (fs : List (ℕ × List Bool)) :=
  fs.flatMap fun f => delimit (f.2.take f.1)
/-- The serialized remainders after cutting the prefixes. -/
@[expose] public def tails (fs : List (ℕ × List Bool)) :=
  fs.flatMap fun f => delimit (f.2.drop f.1)
/-- The serialized segments after reattaching the suffixes. -/
@[expose] public def joined (ps : List (List Bool × List Bool)) :=
  ps.flatMap fun f => delimit (f.1 ++ f.2)
/-- The serialized new prefixes. -/
@[expose] public def joinH (ps : List (List Bool × List Bool)) := ps.flatMap fun f => delimit f.1
/-- The serialized saved suffixes. -/
@[expose] public def joinC (ps : List (List Bool × List Bool)) := ps.flatMap fun f => delimit f.2
/-- Steps for the pass that joins updated prefixes to suffixes. -/
@[expose] public def joinTime (ps : List (List Bool × List Bool)) :=
  (ps.map fun f => f.1.length + f.2.length + 3).sum + 1

private theorem doSplit (fs : List (ℕ × List Bool)) (S : St) (u : Bool)
    (hs : S .src = inputs fs) (hl : S .lim = limits fs) (hh : S .hot = []) (hc : S .cold = []) :
    RunLe worker (Scan.bound fs) (atPC (.split .start) u S)
      (atPC (.split .done) false (splitOut S (heads fs).reverse (tails fs).reverse)) := by
  have h := Scan.split_all fs u [] []
  simp only [List.append_nil] at h
  apply localRun splitE PC.split embedsSplit h
  · intro j
    cases j <;> simpa [splitE, splitMap, Scan.store, inputs,
      limits] using (by first | exact hs | exact hl | exact hh | exact hc)
  · intro j; cases j <;> simp [splitE, splitMap, splitOut, heads, tails, Scan.store]
  · intro j ne
    cases j <;> first
      | rfl
      | exact (ne .src rfl).elim
      | exact (ne .limits rfl).elim
      | exact (ne .hot rfl).elim
      | exact (ne .cold rfl).elim

private theorem doJoin (ps : List (List Bool × List Bool)) (S : St) (u : Bool)
    (hs : S .joined = []) (hl : S .lim = []) (hh : S .answer = joinH ps)
      (hc : S .cNorm = joinC ps) :
    RunLe worker (joinTime ps) (atPC (.join .start) u S) (atPC (.join .done) false
      (joinOut S (joined ps).reverse)) := by
  have h := (Scan.join_all ps u [] []).le le_rfl
  simp only [List.append_nil] at h
  apply localRun joinE PC.join embedsJoin h
  · intro j; cases j <;> simp_all [joinE, joinMap, joinH, joinC, Scan.store]
  · intro j; cases j <;> simp [joinE, joinMap, joinOut, joined, Scan.store]
  · intro j ne
    cases j <;> first
      | rfl
      | exact (ne .src rfl).elim
      | exact (ne .limits rfl).elim
      | exact (ne .hot rfl).elim
      | exact (ne .cold rfl).elim

private theorem doLookup {tree : Lookup.Table} {key reply : List Bool}
    (path : Lookup.Path tree key reply) (tail : List Bool) (S : St) (u : Bool)
    (hs : S .tree = Lookup.bytes tree ++ tail) (hk : S .key = key) (hc : S .cnt =
      []) (ha : S .answer = []) :
    ∃ rest, RunLe worker (3 * (Lookup.bytes tree).length + 3) (atPC (.lookup .root) u S)
      (atPC (.lookup .done) false (lookupOut S rest reply.reverse)) := by
  obtain ⟨rest, h⟩ := Lookup.lookupRun path tail [] u
  simp only [List.append_nil] at h
  refine ⟨rest, localRun lookupE PC.lookup embedsLookup h ?_ ?_ ?_⟩
  · intro j; cases j <;> simp_all [lookupE, lookupMap, Lookup.cfg]
  · intro j; cases j <;> simp [lookupE, lookupMap, lookupOut]
  · intro j ne
    cases j <;> first
      | rfl
      | exact (ne .table rfl).elim
      | exact (ne .key rfl).elim
      | exact (ne .counter rfl).elim
      | exact (ne .out rfl).elim

private def fetched (table lims cold ans pad rest : List Bool) : St
  | .masterTree => table.reverse | .masterLim => lims.reverse | .raw => pad
  | .tree => rest | .cNorm => cold | .answer => ans | _ => []

private def fetchCost (tree : Lookup.Table) (fs : List (ℕ × List Bool)) :=
  2 * (limits fs).length + 5 * (Lookup.bytes tree).length + Scan.bound fs +
    (heads fs).length + (tails fs).length + 11

private theorem fetch (tree : Lookup.Table) (fs : List (ℕ × List Bool)) (reply pad rest : List Bool)
    (path : Lookup.Path tree (delimit (heads fs)) reply) : ∃ tail,
    RunLe worker (fetchCost tree fs)
      (atPC .copyLim false (standby (Lookup.bytes tree) (limits fs) (inputs fs) pad rest))
      (atPC .unpack false (fetched (Lookup.bytes tree) (limits fs)
        (tails fs) reply.reverse pad tail)) := by
  let S := standby (Lookup.bytes tree) (limits fs) (inputs fs) pad rest
  let A := dupEffect S .masterLim .lim .tmp
  let B := mvEffect A .tmp .masterLim false
  let C := dupEffect B .masterTree .tree .tmp
  let D := mvEffect C .tmp .masterTree false
  let E := splitOut D (heads fs).reverse (tails fs).reverse
  let F := update E R.key (false :: E .key)
  let G := mvEffect F .hot .key true
  let H := mvEffect G .cold .cNorm false
  have a := dup_run .copyLim .limBack .masterLim .lim .tmp (by decide) (by decide)
    (by decide) rfl S false
  have b := move_run .limBack .copyTree .tmp .masterLim false (by decide) rfl A false
  have c := dup_run .copyTree .treeBack .masterTree .tree .tmp (by decide)
    (by decide) (by decide) rfl B false
  have d := move_run .treeBack (.split .start) .tmp .masterTree false (by decide) rfl C false
  have e := doSplit fs D false rfl (by simp [D, C, B, A, S, mvEffect, dupEffect,
    standby, update]) rfl rfl
  have f : Run worker 1 (atPC (.split .done) false E) (atPC .wrapHot false F) := Run.single rfl
  have g := move_run .wrapHot .revCold .hot .key true (by decide) rfl F false
  have h := move_run .revCold (.lookup .root) .cold .cNorm false (by decide) rfl G false
  obtain ⟨tail, j⟩ := doLookup path rest H false
    (by simp [H, G, F, E, D, C, B, A, S, splitOut, mvEffect, dupEffect, standby, update])
    (by simp [H, G, F, E, splitOut, mvEffect, putRev_true, update,
      Scan.delimit_eq_payload]; rfl) rfl rfl
  let J := lookupOut H tail reply.reverse
  have z : Run worker 1 (atPC (.lookup .done) false J) (atPC .unpack false J) := Run.single rfl
  have eq : J = fetched (Lookup.bytes tree) (limits fs) (tails fs) reply.reverse pad tail := by
    funext p
    cases p <;> simp [J, H, G, F, E, D, C, B, A, S, mvEffect, dupEffect, splitOut,
      lookupOut, standby, fetched, putRev_false, update]
  have left := (((a.trans b).trans c).trans d).le le_rfl
  have middle := ((f.trans g).trans h).le le_rfl
  have run := ((((left.trans e).trans middle).trans j).trans (z.le le_rfl))
  rw [eq] at run
  refine ⟨tail, run.mono ?_⟩
  simp [S, A, B, C, E, F, G, dupEffect, mvEffect, splitOut, standby, update, fetchCost]
  omega

private theorem stop (tree : Lookup.Table) (fs : List (ℕ × List Bool)) (ans : Bool)
    (pad rest : List Bool)
    (path : Lookup.Path tree (delimit (heads fs)) [ans, true]) : ∃ d : Cfg,
    RunLe worker (fetchCost tree fs + 1)
      (atPC .copyLim false (standby (Lookup.bytes tree) (limits fs) (inputs fs) pad rest)) d ∧
    d.l = none ∧ d.var = ans := by
  obtain ⟨tail, r⟩ := fetch tree fs _ pad rest path
  let S := fetched (Lookup.bytes tree) (limits fs) (tails fs) [ans, true].reverse pad tail
  let d := TM2.stepAux (worker .unpack) false S
  have one : Run worker 1 (atPC .unpack false S) d := Run.single rfl
  exact ⟨d, r.trans (one.le le_rfl), rfl, rfl⟩

private theorem again (tree : Lookup.Table) (fs : List (ℕ × List Bool))
    (ps : List (List Bool × List Bool)) (pad rest : List Bool)
    (hc : joinC ps = tails fs)
    (path : Lookup.Path tree (delimit (heads fs)) ((joinH ps).reverse ++ [false])) : ∃ tail,
    RunLe worker (fetchCost tree fs + joinTime ps + (joined ps).length + 3)
      (atPC .copyLim false (standby (Lookup.bytes tree) (limits fs) (inputs fs) pad rest))
      (atPC .copyLim false (standby (Lookup.bytes tree) (limits fs) (joined ps) pad tail)) := by
  obtain ⟨tail, r⟩ := fetch tree fs _ pad rest path
  simp only [List.reverse_append, List.reverse_reverse] at r
  let S := fetched (Lookup.bytes tree) (limits fs) (tails fs) (false :: joinH ps) pad tail
  let A := update S R.answer (joinH ps)
  let B := joinOut A (joined ps).reverse
  have a : Run worker 1 (atPC .unpack false S) (atPC (.join .start) false A) := Run.single rfl
  have b := doJoin ps A false rfl rfl (update_self ..) hc.symm
  have c : Run worker 1 (atPC (.join .done) false B) (atPC .revMain false B) := Run.single rfl
  have d := move_run .revMain .copyLim .joined .src false (by decide) rfl B false
  have eq : mvEffect B .joined .src false = standby (Lookup.bytes tree) (limits fs)
    (joined ps) pad tail := by
    funext p; cases p <;> simp [B, A, S, mvEffect, putRev_false, joinOut, fetched, standby, update]
  rw [eq] at d
  refine ⟨tail, ((((r.trans (a.le le_rfl)).trans b).trans (c.le le_rfl)).trans
    (d.le le_rfl)).mono ?_⟩
  simp [B, joinOut]; omega

end MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy.Host

namespace MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy.Host

open _root_.Turing MetaMathlibExt.TM2Program Function

private instance finitePorts : Finite R := by
  refine (Fintype.ofList [.raw, .revRaw, .tmp, .masterTree, .masterLim, .src, .lim,
    .hot, .cold, .cNorm, .key, .tree, .cnt, .answer, .joined] ?_).finite
  intro p; cases p <;> decide
private instance finiteLabels : Finite PC := by
  classical
  let ps : List PC := [.begin, .rawBack, .getTree, .getLim, .getTail, .wrapInput,
    .copyLim, .limBack, .copyTree, .treeBack,
    .split .start, .split .hot, .split .cold, .split .skip, .split .done, .wrapHot, .revCold,
    .lookup .root, .lookup .dropHeader, .lookup .countHeader, .lookup .skipBytes,
      .lookup .readLeaf, .lookup .done,
    .unpack, .join .start, .join .hot, .join .cold, .join .skip, .join .done, .revMain]
  refine (Fintype.ofList ps ?_).finite
  intro p
  cases p with
  | split j | join j => cases j <;> simp [ps]
  | lookup j => cases j <;> simp [ps]
  | _ => simp [ps]

/-- Steps for the split, table lookup and transfer phases of one batch. -/
@[expose] public def readCost (table : List Bool) (fs : List (ℕ × List Bool)) :=
  2 * (limits fs).length + 5 * table.length + Scan.bound fs + (heads fs).length +
    (tails fs).length + 11

/-- A fixed binary stack program implementing batched prefix replacements. A table compiled for
`r` key bits supplies a reply to every prefix tuple of serialized length at most `r`. -/
public structure Engine where
  /-- Stack indices. -/
  Reg : Type
  /-- Control labels. -/
  Label : Type
  /-- Equality on stack indices. -/
  [decReg : DecidableEq Reg]
  /-- There are only finitely many stacks. -/
  [finiteReg : Finite Reg]
  /-- The program has finite control. -/
  [finiteLabel : Finite Label]
  /-- The program, independent of the table and the number of simulated segments. -/
  code : Label → TM2.Stmt (fun _ : Reg => Bool) Label Bool
  /-- Entry label. -/
  entry : Label
  /-- Stack carrying the original input. -/
  port : Reg
  /-- Pack a finite table with one reply for each key up to the length bound. -/
  compileTable : ℕ → (List Bool → List Bool) → List Bool
  /-- Start of one batch, with the specified table, quotas, segments, padding and unused suffix. -/
  loop : List Bool → List Bool → List Bool → List Bool → List Bool →
    TM2.Cfg (fun _ : Reg => Bool) Label Bool
  /-- Initialization preserves the entire input, including its own table, as the first segment. -/
  load : ∀ table lim initial pad,
    let w := input table lim initial pad
    Run code (3 * w.length + table.length + lim.length + initial.length + 6)
      ⟨some entry, false, update (fun _ => []) port w⟩ (loop table lim (delimit w ++
        initial) pad [])
  /-- A terminal reply halts with the specified bit. -/
  stop : ∀ r f fs ans pad rest, (heads fs).length ≤ r → f (heads fs) = [ans, true] →
    let table := compileTable r f
    ∃ d, RunLe code (readCost table fs + 1) (loop table (limits fs) (inputs fs) pad rest) d ∧
      d.l = none ∧ d.var = ans
  /-- A continuing reply replaces the prefixes and starts the next batch, preserving the tails. -/
  again : ∀ r f fs ps pad rest, (heads fs).length ≤ r → joinC ps = tails fs →
    f (heads fs) = (joinH ps).reverse ++ [false] →
    let table := compileTable r f
    ∃ tail, RunLe code (readCost table fs + joinTime ps + (joined ps).length + 3)
      (loop table (limits fs) (inputs fs) pad rest) (loop table (limits fs) (joined ps) pad tail)

/-- The interpreter with its measured initialization, continuation and halting runs. -/
public def engine : Engine where
  Reg := R
  Label := PC
  code := worker
  entry := .begin
  port := .raw
  compileTable r f := Lookup.bytes (Lookup.tabulate f r [])
  loop table lim work pad rest := atPC .copyLim false (standby table lim work pad rest)
  load := loadInput
  stop r f fs ans pad rest hk h := by
    apply stop (Lookup.tabulate f r []) fs ans pad rest
    simpa [h] using Lookup.query_path f r [] (heads fs) hk
  again r f fs ps pad rest hk hc h := by
    apply again (Lookup.tabulate f r []) fs ps pad rest hc
    simpa [h] using Lookup.query_path f r [] (heads fs) hk

end MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy.Host
