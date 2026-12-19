/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.StackFrames
public import Mathlib.Tactic.DeriveFintype
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools

/-! # Canonical Indexed Replace -/

@[expose] public section

namespace Cslib.Complexity.CanonicalIndexedReplace

open Cslib.Complexity.Internal
open Turing Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open MetaMathlibExt.TM2Embedding PolynomialEncoding ClosestValidityTools

set_option autoImplicit false

/- Three retained inputs, four disposable scan/frame tapes, a transfer tape, and output. -/
inductive K | row | index | value | scan | fuel | payload | acc | temp | output
  deriving DecidableEq

instance : Fintype K := Fintype.ofList [.row, .index, .value, .scan, .fuel, .payload, .acc, .temp,
  .output]
  (by intro k; cases k <;> decide)

/- The selected flag distinguishes a skipped frame from the one to replace. -/
inductive Lab | copyRow | backRow | copyIndex | backIndex | loop
  | split (selected : Bool) (l : PairSplit.Lab) | emit (selected : Bool)
  | clearOld | copyValue | backValue | suffix | output | reject | done (ok : Bool)
  deriving DecidableEq, Fintype

def keys : SplitKeys K := ⟨.scan, .payload, .temp, by decide, by decide, by decide⟩

def splitLabel (selected : Bool) : PairSplit.Lab → Lab
  | .good => if selected then .clearOld else .emit false
  | .bad => .reject
  | l => .split selected l

def afterEmit (selected : Bool) : Lab := if selected then .suffix else .loop

def scratch : List K := [.scan, .fuel, .payload, .acc, .temp]

/- Traverse complete frames while spending a copy of the index; emit exactly one replacement. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copyRow => moveB .row .temp some id .copyRow .backRow
  | .backRow => splitB .temp .row .scan some id id .backRow .copyIndex
  | .copyIndex => moveB .index .temp some id .copyIndex .backIndex
  | .backIndex => splitB .temp .index .fuel some id id .backIndex .loop
  | .loop => .peek .scan (fun _ p => p.isSome) <| .branch id
      (.peek .fuel (fun _ p => p.isSome) <| .branch id
        (.pop .fuel (fun _ _ => true) <| .goto fun _ => .split false .read)
        (.goto fun _ => .split true .read))
      (.goto fun _ => .reject)
  | .split b l => mapS keys.emb (splitLabel b) (PairSplit.prog l)
  | .emit b => emitFrame .payload .acc some id (.emit b) (afterEmit b)
  | .clearOld => cleanS [.payload] .clearOld .copyValue
  | .copyValue => moveB .value .temp some id .copyValue .backValue
  | .backValue => splitB .temp .value .payload some id id .backValue (.emit true)
  | .suffix => moveB .scan .acc some id .suffix .output
  | .output => moveB .acc .output some id .output (.done true)
  | .reject => cleanS scratch .reject (.done false)
  | .done _ => .halt

private lemma embeds_split (b : Bool) : Embeds keys.emb (splitLabel b) PairSplit.prog prog := by
  intro l
  cases l with
  | good | bad => exact Or.inr rfl
  | _ => exact Or.inl rfl

/- Explicit boundary layout; the reusable transfer tape is empty at these phases. -/
def st (x v : List Bool) (i f : ℕ) (r p a o : List Bool) : K → List Bool
  | .row => x
  | .value => v
  | .index => List.replicate i true
  | .fuel => List.replicate f true
  | .scan => r
  | .payload => p
  | .acc => a
  | .output => o
  | .temp => []

/- Clean callable layout, with an optional suffix on the output stack. -/
abbrev initial (x v : List Bool) (i : ℕ) (o : List Bool) : K → List Bool := st x v i 0 [] [] [] o

variable (x w : List Bool) (i f : ℕ) (r p a o q : List Bool)

@[simp] private lemma set_scan : update (st x w i f r p a o) .scan q = st x w i f q p a o :=
  funext fun k => by cases k <;> rfl

@[simp] private lemma set_payload : update (st x w i f r p a o) .payload q = st x w i f r q a o :=
  funext fun k => by cases k <;> rfl

@[simp] private lemma set_acc : update (st x w i f r p a o) .acc q = st x w i f r p q o :=
  funext fun k => by cases k <;> rfl

@[simp] private lemma set_out : update (st x w i f r p a o) .output q = st x w i f r p a q :=
  funext fun k => by cases k <;> rfl

@[simp] private lemma set_fuel (g : ℕ) : update (st x w i f r p a o) .fuel (List.replicate g true) =
    st x w i g r p a o := funext fun k => by cases k <;> rfl

private lemma prepare (v : Bool) :
    RunLe prog (2 * x.length + 2 * i + 4) ⟨some .copyRow, v, initial x w i o⟩
      ⟨some .loop, false, st x w i i x [] [] o⟩ := by
  have hr := copy_run (M := prog) (a := K.row) (b := K.scan) (t := K.temp) (first := .copyRow)
    (second := .backRow) (next := .copyIndex) rfl rfl (by decide) (by decide) (by decide)
    (initial x w i o) v rfl
  change RunLe prog (2 * x.length + 2) _
    ⟨some .copyIndex, false, update (initial x w i o) .scan (x ++ [])⟩ at hr
  rw [List.append_nil, set_scan] at hr
  have hi := copy_run (M := prog) (a := K.index) (b := K.fuel) (t := K.temp) (first := .copyIndex)
    (second := .backIndex) (next := .loop) rfl rfl (by decide) (by decide) (by decide)
    (st x w i 0 x [] [] o) false rfl
  change RunLe prog (2 * (List.replicate i true).length + 2) _
    ⟨some .loop, false, update (st x w i 0 x [] [] o) .fuel (List.replicate i true ++ [])⟩ at hi
  rw [List.append_nil, List.length_replicate, set_fuel] at hi
  exact (hr.trans hi).mono (by omega)

private lemma split_one (sel v : Bool) :
    ∃ v', RunLe prog (2 * p.length + 2)
      ⟨some (.split sel .read), v, st x w i f (delimit p ++ r) [] a o⟩
      ⟨some (splitLabel sel .good), v', st x w i f r p a o⟩ := by
  obtain ⟨v', h⟩ := split_run keys (splitLabel sel) (embeds_split sel) p r
    (st x w i f (delimit p ++ r) [] a o) v rfl rfl
  change RunLe prog _ _ ⟨some (splitLabel sel .good), v',
    update (update (st x w i f (delimit p ++ r) [] a o) .scan r) .payload (p ++ [])⟩ at h
  rw [List.append_nil, set_scan, set_payload] at h
  exact ⟨v', h⟩

private lemma emit_one (sel v : Bool) :
    RunLe prog (p.length + 1) ⟨some (.emit sel), v, st x w i f r p a o⟩
      ⟨some (afterEmit sel), false, st x w i f r [] ((delimit p).reverse ++ a) o⟩ := by
  have h := StackFrames.emit_word (M := prog) (a := K.payload) (b := K.acc)
    (self := .emit sel) (next := afterEmit sel) rfl (by decide) (st x w i f r p a o) v
  change RunLe prog (p.length + 1) _ ⟨some (afterEmit sel), false,
    update (update (st x w i f r p a o) .payload []) .acc ((delimit p).reverse ++ a)⟩ at h
  rwa [set_payload, set_acc] at h

private lemma skip_one (v : Bool) :
    RunLe prog (4 * (delimit p).length)
      ⟨some .loop, v, st x w i (f + 1) (delimit p ++ r) [] a o⟩
      ⟨some .loop, false, st x w i f r [] ((delimit p).reverse ++ a) o⟩ := by
  have hs : RunLe prog 1 ⟨some .loop, v, st x w i (f + 1) (delimit p ++ r) [] a o⟩
      ⟨some (.split false .read), true, st x w i f (delimit p ++ r) [] a o⟩ := by
    apply (Run.single ?_).le le_rfl
    have h := set_fuel x w i (f + 1) (delimit p ++ r) [] a o f
    cases p <;> exact congrArg (fun S => (⟨some (.split false .read), true, S⟩ : TM2.Cfg _ Lab
      Bool)) h
  obtain ⟨v', h⟩ := split_one x w i f r p a o false true
  have he := emit_one x w i f r p a o false v'
  exact ((hs.trans h).trans he).mono (by rw [length_delimit]; omega)

private lemma suffix_run (v : Bool) :
    ∃ v', RunLe prog (a.length + 2 * r.length + 2)
      ⟨some .suffix, v, st x w i 0 r [] a o⟩
      ⟨some (.done true), v', initial x w i (a.reverse ++ r ++ o)⟩ := by
  obtain ⟨v₁, hr⟩ := move_run (M := prog) (a := K.scan) (b := K.acc)
    (self := .suffix) (next := .output) rfl (by decide) (st x w i 0 r [] a o) v
  change RunLe prog (r.length + 1) _ ⟨some .output, v₁,
    update (update (st x w i 0 r [] a o) .scan []) .acc (r.reverse ++ a)⟩ at hr
  rw [set_scan, set_acc] at hr
  obtain ⟨v₂, ho⟩ := move_run (M := prog) (a := K.acc) (b := K.output)
    (self := .output) (next := .done true) rfl (by decide) (st x w i 0 [] [] (r.reverse ++ a) o) v₁
  change RunLe prog ((r.reverse ++ a).length + 1) _ ⟨some (.done true), v₂,
    update (update (st x w i 0 [] [] (r.reverse ++ a) o) .acc []) .output ((r.reverse ++
      a).reverse ++ o)⟩ at ho
  rw [set_acc, set_out, List.reverse_append, List.reverse_reverse] at ho
  refine ⟨v₂, (hr.trans ho).mono ?_⟩
  simp only [List.length_append, List.length_reverse]
  omega

private lemma selected_run (v : Bool) :
    ∃ v', RunLe prog (3 * p.length + 5 * w.length + a.length + 2 * r.length + 10)
      ⟨some .loop, v, st x w i 0 (delimit p ++ r) [] a o⟩
      ⟨some (.done true), v', initial x w i (a.reverse ++ delimit w ++ r ++ o)⟩ := by
  have hs : RunLe prog 1 ⟨some .loop, v, st x w i 0 (delimit p ++ r) [] a o⟩
      ⟨some (.split true .read), false, st x w i 0 (delimit p ++ r) [] a o⟩ := by
    apply (Run.single ?_).le le_rfl
    cases p <;> rfl
  obtain ⟨v₁, hr⟩ := split_one x w i 0 r p a o true false
  have hc := clear_run (M := prog) (a := K.payload) (self := .clearOld) (next := .copyValue)
    rfl (st x w i 0 r p a o) v₁
  change RunLe prog (p.length + 1) _ ⟨some .copyValue, false, update (st x w i 0 r p a o) .payload
    []⟩ at hc
  rw [set_payload] at hc
  have hv := copy_run (M := prog) (a := K.value) (b := K.payload) (t := K.temp)
    (first := .copyValue) (second := .backValue) (next := .emit true) rfl rfl
    (by decide) (by decide) (by decide) (st x w i 0 r [] a o) false rfl
  change RunLe prog (2 * w.length + 2) _
    ⟨some (.emit true), false, update (st x w i 0 r [] a o) .payload (w ++ [])⟩ at hv
  rw [List.append_nil, set_payload] at hv
  have he := emit_one x w i 0 r w a o true false
  obtain ⟨v₂, ht⟩ := suffix_run x w i r ((delimit w).reverse ++ a) o false
  simp only [List.reverse_append, List.reverse_reverse, List.append_assoc] at ht ⊢
  refine ⟨v₂, (((((hs.trans hr).trans hc).trans hv).trans he).trans ht).mono ?_⟩
  simp only [List.length_append, List.length_reverse, length_delimit]
  omega

private lemma no_frame (v : Bool) (B F : ℕ) (ha : a.length ≤ B) (hf : f ≤ F) :
    RunLe prog (B + F + 2) ⟨some .loop, v, st x w i f [] [] a o⟩
      ⟨some (.done false), false, initial x w i o⟩ := by
  have h₁ : RunLe prog 1 ⟨some .loop, v, st x w i f [] [] a o⟩
      ⟨some .reject, false, st x w i f [] [] a o⟩ := (Run.single rfl).le le_rfl
  have h₂ := MetaMathlibExt.TM2Program.clean_run (M := prog) (ks := scratch)
    (self := .reject) (next := .done false) rfl (by decide) (B + F) false (st x w i f [] [] a o) (by
      intro k hk
      cases k <;> simp [scratch, st] at hk ⊢ <;> omega)
  have he : (fun k => if k ∈ scratch then [] else st x w i f [] [] a o k) = initial x w i o := by
    funext k; cases k <;> rfl
  rw [he] at h₂
  exact (h₁.trans h₂).mono (by omega)

private lemma code_cons (v : ℕ) (r : List ℕ) : bitEncode (v :: r) = delimit (bitEncode v) ++
  bitEncode r := rfl

/- Run the constructive replacement on a canonical tail and a reversed preserved prefix. -/
lemma loop_run (row : List ℕ) (value : ℕ) (x a o : List Bool) (i f B F : ℕ) (v : Bool)
    (hb : a.length + (bitEncode row).length ≤ B) (hf : f ≤ F) :
    let w := bitEncode value
    ∃ v', RunLe prog (4 * (bitEncode row).length + 4 * B + 6 * w.length + F + 14)
      ⟨some .loop, v, st x w i f (bitEncode row) [] a o⟩
      ⟨some (.done (decide (f < row.length))), v', initial x w i
        (if f < row.length then a.reverse ++ bitEncode (row.set f value) ++ o else o)⟩ := by
  induction row generalizing f a v with
  | nil =>
    change ∃ v', RunLe prog (4 * ([] : List Bool).length + 4 * B + 6 * (bitEncode value).length +
      F + 14)
      ⟨some .loop, v, st x (bitEncode value) i f [] [] a o⟩ _
    refine ⟨false, ?_⟩
    have h := no_frame x (bitEncode value) i f a o v B F (by omega) hf
    simpa only [List.length_nil, Nat.not_lt_zero, decide_false, ite_false] using h.mono
      (B' := 4 * ([] : List Bool).length + 4 * B + 6 * (bitEncode value).length + F + 14) (by omega)
  | cons z row ih =>
    have hl : (bitEncode (z :: row)).length = (delimit (bitEncode z)).length + (bitEncode
      row).length := by
      rw [code_cons, List.length_append]
    cases f with
    | zero =>
      obtain ⟨v', h⟩ := selected_run x (bitEncode value) i (bitEncode row) (bitEncode z) a o v
      refine ⟨v', ?_⟩
      have h' := h.mono (B' := 4 * (bitEncode (z :: row)).length + 4 * B +
        6 * (bitEncode value).length + F + 14) (by rw [hl, length_delimit]; omega)
      simpa only [code_cons, List.set_cons_zero, List.length_cons, Nat.zero_lt_succ, decide_true,
        ite_true, List.append_assoc] using h'
    | succ f =>
      let a' := (delimit (bitEncode z)).reverse ++ a
      have hb' : a'.length + (bitEncode row).length ≤ B := by
        simp only [a', List.length_append, List.length_reverse]
        omega
      have h₁ := skip_one x (bitEncode value) i f (bitEncode row) (bitEncode z) a o v
      obtain ⟨v', h₂⟩ := ih a' f false hb' (by omega)
      have hr := (h₁.trans h₂).mono (B' := 4 * (bitEncode (z :: row)).length + 4 * B +
        6 * (bitEncode value).length + F + 14) (by rw [hl]; omega)
      refine ⟨v', ?_⟩
      simpa only [a', code_cons, List.reverse_append, List.reverse_reverse, List.set_cons_succ,
        List.length_cons, Nat.succ_lt_succ_iff, List.append_assoc] using hr

/- Exact canonical indexed replacement. The source, unary index, and canonical replacement
survive. On success prepend the modified row; on out-of-bounds leave the output suffix alone. -/
theorem run (row : List ℕ) (j value : ℕ) (suffix : List Bool) (v : Bool) :
    let x := bitEncode row
    let w := bitEncode value
    ∃ v', RunLe prog (10 * x.length + 6 * w.length + 3 * j + 18)
      ⟨some .copyRow, v, initial x w j suffix⟩
      ⟨some (.done (decide (j < row.length))), v', initial x w j
        (if j < row.length then bitEncode (row.set j value) ++ suffix else suffix)⟩ := by
  let x := bitEncode row
  let w := bitEncode value
  have hp := prepare x w j suffix v
  obtain ⟨v', hr⟩ := loop_run row value x [] suffix j j x.length j false (by simp [x]) le_rfl
  simp only [List.reverse_nil, List.nil_append] at hr
  exact ⟨v', (hp.trans hr).mono (by dsimp only [x, w]; omega)⟩

/- On a supported index the canonical row code also bounds the unary cursor. -/
theorem run_in_bounds (row : List ℕ) (j value : ℕ) (suffix : List Bool) (v : Bool)
    (h : j < row.length) :
    let x := bitEncode row
    let w := bitEncode value
    ∃ v', RunLe prog (13 * x.length + 6 * w.length + 18)
      ⟨some .copyRow, v, initial x w j suffix⟩
      ⟨some (.done true), v', initial x w j (bitEncode (row.set j value) ++ suffix)⟩ := by
  have hlen := decoded_list_length_le (bitDecode_bitEncode row)
  obtain ⟨v', hr⟩ := run row j value suffix v
  simp only [h, decide_true, ite_true] at hr
  exact ⟨v', hr.mono (by omega)⟩

/- Out-of-bounds canonical inputs have a distinct exit and do not modify the suffix. -/
theorem run_out_of_bounds (row : List ℕ) (j value : ℕ) (suffix : List Bool) (v : Bool)
    (h : row.length ≤ j) :
    let x := bitEncode row
    let w := bitEncode value
    ∃ v', RunLe prog (10 * x.length + 6 * w.length + 3 * j + 18)
      ⟨some .copyRow, v, initial x w j suffix⟩
      ⟨some (.done false), v', initial x w j suffix⟩ := by
  simpa only [Nat.not_lt_of_ge h, decide_false, ite_false] using run row j value suffix v

/- Checked call in an arbitrary embedding; all unrelated caller stacks are preserved. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A) {M : A → TM2.Stmt Γ A Bool}
    (hM : Embeds E φ prog M) (row : List ℕ) (j value : ℕ) (suffix : List Bool) (v : Bool)
    (S : ∀ k, List (Γ k)) (hs : Agree E (initial (bitEncode row) (bitEncode value) j suffix) S) :
    let x := bitEncode row
    let w := bitEncode value
    ∃ v' T, RunLe M (10 * x.length + 6 * w.length + 3 * j + 18) ⟨some (φ .copyRow), v, S⟩
      ⟨some (φ (.done (decide (j < row.length)))), v', T⟩ ∧ Frame E S T ∧
      Agree E (initial x w j
        (if j < row.length then bitEncode (row.set j value) ++ suffix else suffix)) T := by
  obtain ⟨v', hr⟩ := run row j value suffix v
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed φ hM hr hs
  exact ⟨v', T, ht, hf, ha⟩

end Cslib.Complexity.CanonicalIndexedReplace
