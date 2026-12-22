/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Short moves on canonical natural-number list words -/

namespace Cslib.Complexity.ClosestShortMove

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding PolynomialEncoding ClosestValidityTools

set_option autoImplicit false

/- The three local rearrangements. Positions are zero-based. -/
inductive Choice | swap2 | left3 | right3
  deriving DecidableEq

instance : Fintype Choice :=
  Fintype.ofList [.swap2, .left3, .right3] (by intro c; cases c <;> decide)

/- Rearrange a complete leading block, or fail when too few letters remain. -/
def localMove : Choice → List ℕ → Option (List ℕ)
  | .swap2, a :: b :: r => some (b :: a :: r)
  | .left3, a :: b :: c :: r => some (b :: c :: a :: r)
  | .right3, a :: b :: c :: r => some (c :: a :: b :: r)
  | _, _ => none

/- Rearrange at an indexed position without modifying the preceding letters. -/
def moveAt (c : Choice) : ℕ → List ℕ → Option (List ℕ)
  | 0, r => localMove c r
  | _ + 1, [] => none
  | i + 1, a :: r => (moveAt c i r).map (a :: ·)

/- The decoded result is exactly the original prefix followed by the local rearrangement. -/
theorem moveAt_take_drop (c : Choice) (i : ℕ) (r : List ℕ) :
    moveAt c i r = (localMove c (r.drop i)).map ((r.take i) ++ ·) := by
  induction i generalizing r with
  | zero => simp [moveAt]
  | succ i ih =>
    cases r with
    | nil => cases c <;> rfl
    | cons a r =>
      simp only [moveAt, ih, List.take_succ_cons, List.drop_succ_cons, Option.map_map,
        Function.comp_def, List.cons_append]

/- Positions of payloads within the short block. -/
inductive Slot | a | b | c
  deriving DecidableEq

instance : Fintype Slot := Fintype.ofList [.a, .b, .c] (by intro k; cases k <;> decide)

/- The splitter is used for skipped frames and for the three possible short-block slots. -/
inductive Part | prefix | take (s : Slot)
  deriving DecidableEq, Fintype

/- Work tapes for prefix accumulation, the bounded local block, and the restored index. -/
inductive K | source | scan | index | used | acc | output | copyTmp | splitTmp | slot (s : Slot)
  deriving DecidableEq

instance : Fintype K where
  elems := {.source, .scan, .index, .used, .acc, .output, .copyTmp, .splitTmp} ∪
    Finset.univ.image K.slot
  complete k := by cases k <;> simp

/- Finite control of a local move. -/
inductive Lab | copy | back | loop | split (p : Part) (l : PairSplit.Lab)
  | emitPrefix | emit (s : Slot) | suffix | finish | reject | restore (ok : Bool) | done (ok : Bool)
  deriving DecidableEq, Fintype

def slotOf : Part → Slot
  | .prefix => .a
  | .take s => s

def keys (p : Part) : SplitKeys K :=
  ⟨.scan, .slot (slotOf p), .splitTmp,
    by simp, by decide, by simp⟩

def afterSplit (c : Choice) : Part → Lab
  | .prefix => .emitPrefix
  | .take .a => .split (.take .b) .read
  | .take .b => if c = .swap2 then .emit .b else .split (.take .c) .read
  | .take .c => if c = .right3 then .emit .c else .emit .b

def splitLabel (c : Choice) (p : Part) : PairSplit.Lab → Lab
  | .good => afterSplit c p
  | .bad => .reject
  | l => .split p l

def afterEmit : Choice → Slot → Lab
  | .swap2, .b => .emit .a
  | .left3, .b => .emit .c
  | .left3, .c => .emit .a
  | .right3, .c => .emit .a
  | .right3, .a => .emit .b
  | _, _ => .suffix

def scratch : List K := [.scan, .acc, .slot .a, .slot .b, .slot .c]

/- A homogeneous Bool-stack component for the specified move. It only spends index symbols while
there are frames available, then restores the spent symbols on either outcome. -/
def prog (c : Choice) : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copy => moveB .source .copyTmp some id .copy .back
  | .back => splitB .copyTmp .source .scan some id id .back .loop
  | .loop => .peek .index (fun _ o => o.isSome) <| .branch id
      (.peek .scan (fun _ o => o.isSome) <| .branch id
        (.pop .index (fun v _ => v) <| .push .used (fun _ => true) <|
          .goto fun _ => .split .prefix .read)
        (.goto fun _ => .reject))
      (.goto fun _ => .split (.take .a) .read)
  | .split p l => mapS (keys p).emb (splitLabel c p) (PairSplit.prog l)
  | .emitPrefix => emitFrame (.slot .a) .acc some id .emitPrefix .loop
  | .emit s => emitFrame (.slot s) .acc some id (.emit s) (afterEmit c s)
  | .suffix => moveB .scan .acc some id .suffix .finish
  | .finish => moveB .acc .output some id .finish (.restore true)
  | .reject => cleanS scratch .reject (.restore false)
  | .restore ok => moveB .used .index some id (.restore ok) (.done ok)
  | .done _ => .halt

private theorem embeds_split (c : Choice) (p : Part) :
    Embeds (keys p).emb (splitLabel c p) PairSplit.prog (prog c) := by
  intro l
  cases l with
  | read | copy => exact Or.inl rfl
  | good | bad => exact Or.inr rfl

/- The three local payload slots in their original order. -/
def slots (a b c : List Bool) : Slot → List Bool
  | .a => a
  | .b => b
  | .c => c

/- Empty local payload slots. -/
abbrev empty : Slot → List Bool := slots [] [] []

/- Exact layout of the source, working suffix, unary index and spent count, reverse accumulator,
output suffix, and short-block slots. The two copy/split buffers are empty at phase boundaries. -/
def st (x r : List Bool) (i u : ℕ) (a o : List Bool) (p : Slot → List Bool) : K → List Bool
  | .source => x
  | .scan => r
  | .index => cnt true i
  | .used => cnt true u
  | .acc => a
  | .output => o
  | .copyTmp | .splitTmp => []
  | .slot k => p k

/- Initially only the original row, unary index, and optional output suffix are populated. -/
abbrev initial (x : List Bool) (i : ℕ) (o : List Bool) : K → List Bool := st x [] i 0 [] o empty

private theorem copy_source (c : Choice) (x o : List Bool) (i : ℕ) (v : Bool) :
    RunLe (prog c) (2 * x.length + 2) ⟨some .copy, v, initial x i o⟩
      ⟨some .loop, false, st x x i 0 [] o empty⟩ := by
  have hr := copy_run (M := prog c) (a := K.source) (b := K.scan) (t := K.copyTmp)
    (first := .copy) (second := .back) (next := .loop) rfl rfl
    (by decide) (by decide) (by decide) (initial x i o) v rfl
  have he : update (initial x i o) .scan (x ++ []) = st x x i 0 [] o empty := by
    funext k
    cases k <;> simp [st]
  exact he ▸ hr

private theorem read_frame (c : Choice) (t : Part) (x p r a o : List Bool) (i u : ℕ)
    (q : Slot → List Bool) (v : Bool) :
    ∃ v', RunLe (prog c) (2 * p.length + 2)
      ⟨some (.split t .read), v, st x (delimit p ++ r) i u a o q⟩
      ⟨some (afterSplit c t), v', st x r i u a o (update q (slotOf t) (p ++ q (slotOf t)))⟩ := by
  obtain ⟨v', hr⟩ := split_run (keys t) (splitLabel c t) (embeds_split c t) p r
    (st x (delimit p ++ r) i u a o q) v rfl rfl
  have he : update (update (st x (delimit p ++ r) i u a o q) .scan r)
      (.slot (slotOf t)) (p ++ q (slotOf t)) =
        st x r i u a o (update q (slotOf t) (p ++ q (slotOf t))) := by
    funext k
    cases k with
    | slot s => by_cases h : s = slotOf t <;> simp [st, h]
    | source | scan | index | used | acc | output | copyTmp | splitTmp => simp [st]
  exact ⟨v', he ▸ hr⟩

private theorem read_empty (c : Choice) (t : Part) (x a o : List Bool) (i u : ℕ)
    (p : Slot → List Bool) (v : Bool) :
    RunLe (prog c) 1 ⟨some (.split t .read), v, st x [] i u a o p⟩
      ⟨some .reject, false, st x [] i u a o p⟩ := (Run.single rfl).le le_rfl

private theorem emit_frame (c : Choice) (s : Slot) {self next : Lab}
    (hp : prog c self = emitFrame (.slot s) .acc some id self next)
    (x r a o : List Bool) (i u : ℕ) (p : Slot → List Bool) (v : Bool) :
    RunLe (prog c) ((p s).length + 1) ⟨some self, v, st x r i u a o p⟩
      ⟨some next, false, st x r i u ((delimit (p s)).reverse ++ a) o (update p s [])⟩ := by
  obtain ⟨T, hr, hs, ht, hf⟩ := emitFrame_run hp (by simp) id (fun _ => rfl)
    (p s) [] v (st x r i u a o p) rfl (by simp [st])
  have he : T = st x r i u ((delimit (p s)).reverse ++ a) o (update p s []) := by
    funext k
    cases k with
    | slot j =>
      by_cases hj : j = s
      · subst j; simpa [st] using hs
      · simpa [st, hj] using hf (.slot j) (by simp [hj]) (by simp)
    | acc => simpa [st] using ht
    | source | scan | index | used | output | copyTmp | splitTmp => exact hf _ (by simp) (by simp)
  exact (he ▸ hr).le le_rfl

private theorem restore_run (c : Choice) (x o : List Bool) (i u : ℕ) (v ok : Bool) :
    ∃ v', RunLe (prog c) (u + 1) ⟨some (.restore ok), v, st x [] i u [] o empty⟩
      ⟨some (.done ok), v', initial x (i + u) o⟩ := by
  obtain ⟨v', hr⟩ := move_run (M := prog c) (a := K.used) (b := K.index)
    (self := .restore ok) (next := .done ok) rfl (by decide) (st x [] i u [] o empty) v
  have he : update (update (st x [] i u [] o empty) .used []) .index
      ((cnt true u).reverse ++ cnt true i) = initial x (i + u) o := by
    funext k
    cases k <;> simp [st, List.replicate_append_replicate, Nat.add_comm i u]
  have hl : (st x [] i u [] o empty .used).length = u := by simp [st]
  change RunLe (prog c) _ _
    ⟨some (.done ok), v', update (update (st x [] i u [] o empty) .used []) .index
      ((cnt true u).reverse ++ cnt true i)⟩ at hr
  rw [he, hl] at hr
  exact ⟨v', hr⟩

private theorem reject_run (c : Choice) (x r a o : List Bool) (i u B : ℕ)
    (p : Slot → List Bool) (v : Bool) (hr : r.length ≤ B) (ha : a.length ≤ B)
    (hp : ∀ j, (p j).length ≤ B) (hu : u ≤ B) :
    ∃ v', RunLe (prog c) (2 * B + 2) ⟨some .reject, v, st x r i u a o p⟩
      ⟨some (.done false), v', initial x (i + u) o⟩ := by
  have h₁ := MetaMathlibExt.TM2Program.clean_run (M := prog c) (ks := scratch)
    (self := .reject) (next := .restore false) rfl (by decide) B v (st x r i u a o p)
    (by
      intro k hk
      cases k with
      | scan => exact hr
      | acc => exact ha
      | slot j => exact hp j
      | source | index | used | output | copyTmp | splitTmp => simp [scratch] at hk)
  have he : (fun k => if k ∈ scratch then [] else st x r i u a o p k) =
      st x [] i u [] o empty := by
    funext k
    cases k with
    | slot j => cases j <;> rfl
    | _ => rfl
  rw [he] at h₁
  obtain ⟨v', h₂⟩ := restore_run c x o i u false false
  exact ⟨v', (h₁.trans h₂).mono (by omega)⟩

private theorem suffix_run (c : Choice) (x r a o : List Bool) (i u B : ℕ)
    (v : Bool) (ha : a.length + r.length ≤ B) (hu : u ≤ B) :
    ∃ v', RunLe (prog c) (3 * B + 3) ⟨some .suffix, v, st x r i u a o empty⟩
      ⟨some (.done true), v', initial x (i + u) (a.reverse ++ r ++ o)⟩ := by
  obtain ⟨v₁, hr⟩ := move_run (M := prog c) (a := K.scan) (b := K.acc)
    (self := .suffix) (next := .finish) rfl (by decide) (st x r i u a o empty) v
  have he : update (update (st x r i u a o empty) .scan []) .acc (r.reverse ++ a) =
      st x [] i u (r.reverse ++ a) o empty := by
    funext k
    cases k <;> rfl
  change RunLe (prog c) (r.length + 1) _
    ⟨some .finish, v₁, update (update (st x r i u a o empty) .scan []) .acc (r.reverse ++ a)⟩ at hr
  rw [he] at hr
  let b := r.reverse ++ a
  obtain ⟨v₂, hf⟩ := move_run (M := prog c) (a := K.acc) (b := K.output)
    (self := .finish) (next := .restore true) rfl (by decide) (st x [] i u b o empty) v₁
  have he' : update (update (st x [] i u b o empty) .acc []) .output (b.reverse ++ o) =
      st x [] i u [] (a.reverse ++ r ++ o) empty := by
    funext k
    cases k <;> simp [st, b, List.append_assoc]
  change RunLe (prog c) (b.length + 1) _
    ⟨some (.restore true), v₂, update (update (st x [] i u b o empty) .acc []) .output
      (b.reverse ++ o)⟩ at hf
  rw [he'] at hf
  obtain ⟨v', hlast⟩ := restore_run c x (a.reverse ++ r ++ o) i u v₂ true
  refine ⟨v', ((hr.trans hf).trans hlast).mono ?_⟩
  simp only [b, List.length_append, List.length_reverse]
  omega

private theorem code_cons (a : ℕ) (r : List ℕ) :
    bitEncode (a :: r) = delimit (bitEncode a) ++ bitEncode r := rfl

@[simp] private theorem slots_a (a b c : List Bool) : slots a b c .a = a := rfl
@[simp] private theorem slots_b (a b c : List Bool) : slots a b c .b = b := rfl
@[simp] private theorem slots_c (a b c : List Bool) : slots a b c .c = c := rfl

@[simp] private theorem slots_update_a (a b c p : List Bool) :
    update (slots a b c) .a p = slots p b c := by funext k; cases k <;> rfl
@[simp] private theorem slots_update_b (a b c p : List Bool) :
    update (slots a b c) .b p = slots a p c := by funext k; cases k <;> rfl
@[simp] private theorem slots_update_c (a b c p : List Bool) :
    update (slots a b c) .c p = slots a b p := by funext k; cases k <;> rfl

private theorem take_first (c : Choice) (x p r a o : List Bool) (u : ℕ) (v : Bool) :
    ∃ v', RunLe (prog c) (2 * p.length + 2)
      ⟨some (.split (.take .a) .read), v, st x (delimit p ++ r) 0 u a o empty⟩
      ⟨some (.split (.take .b) .read), v', st x r 0 u a o (slots p [] [])⟩ := by
  simpa only [slotOf, afterSplit, slots_a, List.append_nil, slots_update_a] using
    read_frame c (.take .a) x p r a o 0 u empty v

private theorem take_second (c : Choice) (x p q r a o : List Bool) (u : ℕ) (v : Bool) :
    ∃ v', RunLe (prog c) (2 * q.length + 2)
      ⟨some (.split (.take .b) .read), v, st x (delimit q ++ r) 0 u a o (slots p [] [])⟩
      ⟨some (afterSplit c (.take .b)), v', st x r 0 u a o (slots p q [])⟩ := by
  simpa only [slotOf, slots_b, List.append_nil, slots_update_b] using
    read_frame c (.take .b) x q r a o 0 u (slots p [] []) v

private theorem take_third (c : Choice) (x p q z r a o : List Bool) (u : ℕ) (v : Bool) :
    ∃ v', RunLe (prog c) (2 * z.length + 2)
      ⟨some (.split (.take .c) .read), v, st x (delimit z ++ r) 0 u a o (slots p q [])⟩
      ⟨some (afterSplit c (.take .c)), v', st x r 0 u a o (slots p q z)⟩ := by
  simpa only [slotOf, slots_c, List.append_nil, slots_update_c] using
    read_frame c (.take .c) x z r a o 0 u (slots p q []) v

private theorem reject_short (c : Choice) (t : Part) (x a o : List Bool) (u B : ℕ)
    (p : Slot → List Bool) (v : Bool) (ha : a.length ≤ B) (hp : ∀ j, (p j).length ≤ B)
    (hu : u ≤ B) :
    ∃ v', RunLe (prog c) (2 * B + 3) ⟨some (.split t .read), v, st x [] 0 u a o p⟩
      ⟨some (.done false), v', initial x u o⟩ := by
  obtain ⟨v', h⟩ := reject_run c x [] a o 0 u B p false (Nat.zero_le _) ha hp hu
  refine ⟨v', ?_⟩
  simpa only [Nat.zero_add, Nat.add_comm 1] using (read_empty c t x a o 0 u p v).trans h

private theorem emit_one (c : Choice) (s : Slot) (x r a o : List Bool) (u : ℕ)
    (p : Slot → List Bool) (v : Bool) :
    RunLe (prog c) ((p s).length + 1) ⟨some (.emit s), v, st x r 0 u a o p⟩
      ⟨some (afterEmit c s), false, st x r 0 u ((delimit (p s)).reverse ++ a) o (update p s [])⟩ :=
  emit_frame c s rfl x r a o 0 u p v

private theorem emit_pair (x p q r a o : List Bool) (u : ℕ) (v : Bool) :
    RunLe (prog .swap2) (p.length + q.length + 2)
      ⟨some (.emit .b), v, st x r 0 u a o (slots p q [])⟩
      ⟨some .suffix, false, st x r 0 u ((delimit q ++ delimit p).reverse ++ a) o empty⟩ := by
  have h₁ := emit_one .swap2 .b x r a o u (slots p q []) v
  have h₂ := emit_one .swap2 .a x r ((delimit q).reverse ++ a) o u (slots p [] []) false
  simp only [slots_a, slots_b, slots_update_a, slots_update_b, afterEmit] at h₁ h₂
  simpa only [List.reverse_append, List.append_assoc,
    show q.length + 1 + (p.length + 1) = p.length + q.length + 2 by omega] using h₁.trans h₂

def orderThree (c : Choice) (p q z : List Bool) : List Bool :=
  if c = .right3 then delimit z ++ delimit p ++ delimit q
  else delimit q ++ delimit z ++ delimit p

private theorem emit_triple (c : Choice) (hc : c ≠ .swap2) (x p q z r a o : List Bool)
    (u : ℕ) (v : Bool) :
    RunLe (prog c) (p.length + q.length + z.length + 3)
      ⟨some (afterSplit c (.take .c)), v, st x r 0 u a o (slots p q z)⟩
      ⟨some .suffix, false, st x r 0 u ((orderThree c p q z).reverse ++ a) o empty⟩ := by
  cases c with
  | swap2 => exact (hc rfl).elim
  | left3 =>
    have h₁ := emit_one .left3 .b x r a o u (slots p q z) v
    have h₂ := emit_one .left3 .c x r ((delimit q).reverse ++ a) o u (slots p [] z) false
    have h₃ := emit_one .left3 .a x r ((delimit z).reverse ++ (delimit q).reverse ++ a)
      o u (slots p [] []) false
    simp only [slots_a, slots_b, slots_c, slots_update_a, slots_update_b, slots_update_c,
      afterEmit, ← List.append_assoc] at h₁ h₂ h₃
    simpa [afterSplit, orderThree, List.reverse_append, List.append_assoc,
      show q.length + 1 + (z.length + 1) + (p.length + 1) =
        p.length + q.length + z.length + 3 by omega] using (h₁.trans h₂).trans h₃
  | right3 =>
    have h₁ := emit_one .right3 .c x r a o u (slots p q z) v
    have h₂ := emit_one .right3 .a x r ((delimit z).reverse ++ a) o u (slots p q []) false
    have h₃ := emit_one .right3 .b x r ((delimit p).reverse ++ (delimit z).reverse ++ a)
      o u (slots [] q []) false
    simp only [slots_a, slots_b, slots_c, slots_update_a, slots_update_b, slots_update_c,
      afterEmit, ← List.append_assoc] at h₁ h₂ h₃
    simpa [afterSplit, orderThree, List.reverse_append, List.append_assoc,
      show z.length + 1 + (p.length + 1) + (q.length + 1) =
        p.length + q.length + z.length + 3 by omega] using (h₁.trans h₂).trans h₃

private theorem emit_length (c : Choice) (p q z : List Bool) :
    (orderThree c p q z).length = 2 * p.length + 2 * q.length + 2 * z.length + 3 := by
  unfold orderThree
  split <;> simp only [List.length_append, length_delimit] <;> omega

private theorem code_triple (c : Choice) (hc : c ≠ .swap2) (p q z : ℕ) (rs : List ℕ) :
    (localMove c (p :: q :: z :: rs)).map bitEncode =
      some (orderThree c (bitEncode p) (bitEncode q) (bitEncode z) ++ bitEncode rs) := by
  cases c with
  | swap2 => exact (hc rfl).elim
  | left3 | right3 => simp [localMove, orderThree, code_cons, List.append_assoc]

/- On success prepend the re-encoded row to the earlier output, including the restored prefix. -/
def result (answer : Option (List ℕ)) (a o : List Bool) : List Bool :=
  answer.elim o (fun row => a.reverse ++ bitEncode row ++ o)

private theorem local_run (c : Choice) (row : List ℕ) (x a o : List Bool) (u B : ℕ)
    (v : Bool) (h : a.length + (bitEncode row).length ≤ B) (hu : u ≤ B) :
    ∃ v', RunLe (prog c) (20 * (B + 1))
      ⟨some (.split (.take .a) .read), v, st x (bitEncode row) 0 u a o empty⟩
      ⟨some (.done (localMove c row).isSome), v', initial x u (result (localMove c row) a o)⟩ := by
  cases row with
  | nil =>
    obtain ⟨v', hr⟩ := reject_short c (.take .a) x a o u B empty v (by omega)
      (by intro j; cases j <;> exact Nat.zero_le _) hu
    have he : localMove c [] = none := by cases c <;> rfl
    rw [he]
    exact ⟨v', hr.mono (by omega)⟩
  | cons i tail =>
    let p := bitEncode i
    rw [code_cons, List.length_append, length_delimit] at h
    change a.length + (2 * p.length + 1 + (bitEncode tail).length) ≤ B at h
    obtain ⟨v₁, first⟩ := take_first c x p (bitEncode tail) a o u v
    cases tail with
    | nil =>
      obtain ⟨v', hr⟩ := reject_short c (.take .b) x a o u B (slots p [] []) v₁ (by omega)
        (by intro j; cases j <;> simp [slots]; omega) hu
      have he : localMove c [i] = none := by cases c <;> rfl
      rw [he, code_cons]
      exact ⟨v', (first.trans hr).mono (by omega)⟩
    | cons j tail =>
      let q := bitEncode j
      rw [code_cons, List.length_append, length_delimit] at h
      change a.length + (2 * p.length + 1 + (2 * q.length + 1 + (bitEncode tail).length)) ≤ B at h
      obtain ⟨v₂, second⟩ := take_second c x p q (bitEncode tail) a o u v₁
      rw [code_cons] at first
      have both := first.trans second
      by_cases hc : c = .swap2
      · subst c
        have emit := emit_pair x p q (bitEncode tail) a o u v₂
        let b := (delimit q ++ delimit p).reverse ++ a
        have hb : b.length + (bitEncode tail).length ≤ B := by
          simp only [b, List.length_append, List.length_reverse, length_delimit]
          omega
        obtain ⟨v', last⟩ := suffix_run .swap2 x (bitEncode tail) b o 0 u B false hb hu
        have all := ((both.trans emit).trans last).mono (B' := 20 * (B + 1)) (by omega)
        refine ⟨v', ?_⟩
        simpa [b, p, q, code_cons, result, localMove, List.reverse_append,
          List.append_assoc] using all
      · cases tail with
        | nil =>
          obtain ⟨v', hr⟩ := reject_short c (.take .c) x a o u B (slots p q []) v₂ (by omega)
            (by intro k; cases k <;> simp [slots] <;> omega) hu
          have he : localMove c [i, j] = none := by cases c <;> simp_all [localMove]
          rw [he, code_cons, code_cons]
          simp only [afterSplit, ite_eq_right hc] at both
          exact ⟨v', (both.trans hr).mono (by omega)⟩
        | cons k tail =>
          let z := bitEncode k
          rw [code_cons, List.length_append, length_delimit] at h
          change a.length + (2 * p.length + 1 + (2 * q.length + 1 +
            (2 * z.length + 1 + (bitEncode tail).length))) ≤ B at h
          rw [code_cons] at both
          simp only [afterSplit, ite_eq_right hc] at both
          obtain ⟨v₃, third⟩ := take_third c x p q z (bitEncode tail) a o u v₂
          have emit := emit_triple c hc x p q z (bitEncode tail) a o u v₃
          let b := (orderThree c p q z).reverse ++ a
          have hb : b.length + (bitEncode tail).length ≤ B := by
            simp only [b, List.length_append, List.length_reverse, emit_length]
            omega
          obtain ⟨v', last⟩ := suffix_run c x (bitEncode tail) b o 0 u B false hb hu
          have all := ((((both.trans third).trans emit).trans last).mono
            (B' := 20 * (B + 1)) (by omega))
          have he := code_triple c hc i j k tail
          cases hn : localMove c (i :: j :: k :: tail) with
          | none => simp [hn] at he
          | some r =>
            have hw : bitEncode r = orderThree c p q z ++ bitEncode tail := by
              simpa [hn, p, q, z] using he
            refine ⟨v', ?_⟩
            simpa [hn, hw, b, p, q, z, code_cons, result, List.reverse_append,
              List.append_assoc] using all

private theorem skip_frame (c : Choice) (x p r a o : List Bool) (i u : ℕ) (v : Bool) :
    RunLe (prog c) (4 * (delimit p).length)
      ⟨some .loop, v, st x (delimit p ++ r) (i + 1) u a o empty⟩
      ⟨some .loop, false, st x r i (u + 1) ((delimit p).reverse ++ a) o empty⟩ := by
  have first : RunLe (prog c) 1 ⟨some .loop, v, st x (delimit p ++ r) (i + 1) u a o empty⟩
      ⟨some (.split .prefix .read), true, st x (delimit p ++ r) i (u + 1) a o empty⟩ := by
    apply (Run.single ?_).le le_rfl
    have he : update (update (st x (delimit p ++ r) (i + 1) u a o empty) .index (cnt true i))
          .used (true :: cnt true u) = st x (delimit p ++ r) i (u + 1) a o empty := by
      funext k
      cases k <;> rfl
    cases p <;> exact congrArg (fun s => (⟨some (Lab.split .prefix .read), true, s⟩ :
      TM2.Cfg _ Lab Bool)) he
  obtain ⟨v', frame⟩ := read_frame c .prefix x p r a o i (u + 1) empty true
  simp only [afterSplit, slotOf, slots_a, List.append_nil, slots_update_a] at frame
  have emit := emit_frame c .a (self := .emitPrefix) (next := .loop) rfl
    x r a o i (u + 1) (slots p [] []) v'
  simp only [slots_a, slots_update_a] at emit
  exact ((first.trans frame).trans emit).mono (by rw [length_delimit]; omega)

private theorem result_skip (c : Choice) (i z : ℕ) (r : List ℕ) (a o : List Bool) :
    result (moveAt c (i + 1) (z :: r)) a o =
      result (moveAt c i r) ((delimit (bitEncode z)).reverse ++ a) o := by
  rw [moveAt]
  cases moveAt c i r <;> simp [result, code_cons, List.reverse_append, List.append_assoc]

private theorem loop_run (c : Choice) (row : List ℕ) (x a o : List Bool) (i u B : ℕ)
    (v : Bool) (h : a.length + (bitEncode row).length ≤ B) (hu : u ≤ a.length) :
    ∃ v', RunLe (prog c) (4 * (bitEncode row).length + 21 * (B + 1))
      ⟨some .loop, v, st x (bitEncode row) i u a o empty⟩
      ⟨some (.done (moveAt c i row).isSome), v',
        initial x (i + u) (result (moveAt c i row) a o)⟩ := by
  induction i generalizing row a u v with
  | zero =>
    have first : RunLe (prog c) 1 ⟨some .loop, v, st x (bitEncode row) 0 u a o empty⟩
        ⟨some (.split (.take .a) .read), false, st x (bitEncode row) 0 u a o empty⟩ :=
      (Run.single rfl).le le_rfl
    obtain ⟨v', hr⟩ := local_run c row x a o u B false h (by omega)
    refine ⟨v', ?_⟩
    simpa only [moveAt, Nat.zero_add] using
      (first.trans hr).mono (B' := 4 * (bitEncode row).length + 21 * (B + 1)) (by omega)
  | succ i ih =>
    cases row with
    | nil =>
      have first : RunLe (prog c) 1 ⟨some .loop, v, st x [] (i + 1) u a o empty⟩
          ⟨some .reject, false, st x [] (i + 1) u a o empty⟩ := (Run.single rfl).le le_rfl
      obtain ⟨v', hr⟩ := reject_run c x [] a o (i + 1) u B empty false (Nat.zero_le _) (by omega)
        (by intro j; cases j <;> exact Nat.zero_le _) (by omega)
      exact ⟨v', (first.trans hr).mono (by omega)⟩
    | cons z row =>
      let p := bitEncode z
      let a' := (delimit p).reverse ++ a
      have hlen : (bitEncode (z :: row)).length = (delimit p).length + (bitEncode row).length := by
        rw [code_cons, List.length_append]
      have ha : a'.length = (delimit p).length + a.length := by
        simp only [a', List.length_append, List.length_reverse]
      have hdel : 1 ≤ (delimit p).length := by rw [length_delimit]; omega
      have first := skip_frame c x p (bitEncode row) a o i u v
      obtain ⟨v', hr⟩ := ih row a' (u + 1) false (by omega) (by omega)
      have hall := first.trans hr
      rw [← result_skip, show i + (u + 1) = i + 1 + u by omega] at hall
      refine ⟨v', ?_⟩
      have hm := hall.mono (B' := 4 * (bitEncode (z :: row)).length + 21 * (B + 1)) (by omega)
      simpa only [moveAt, Option.isSome_map, code_cons, p] using hm

private theorem code_append (a b : List ℕ) : bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  induction a with
  | nil => rfl
  | cons z a ih => simp [code_cons, ih, List.append_assoc]

/- Exact canonical binary equation: the encoded prefix is followed by the locally reordered
suffix. A missing two- or three-letter block produces no result. -/
theorem encoded_moveAt (c : Choice) (i : ℕ) (r : List ℕ) :
    (moveAt c i r).map bitEncode =
      (localMove c (r.drop i)).map (fun rest => bitEncode (r.take i) ++ bitEncode rest) := by
  rw [moveAt_take_drop, Option.map_map]
  simp only [Function.comp_def, code_append]

/- All canonical rows and all unary positions are handled in linear time in the encoded row alone.
The input and unary position are unchanged, all private tapes are cleared, and success prepends the
canonical moved row to the optional output suffix. Failure leaves that suffix unchanged. -/
theorem run (c : Choice) (row : List ℕ) (i : ℕ) (o : List Bool) (v : Bool) :
    let w := bitEncode row
    ∃ v', RunLe (prog c) (30 * (w.length + 1)) ⟨some .copy, v, initial w i o⟩
      ⟨some (.done (moveAt c i row).isSome), v', initial w i (result (moveAt c i row) [] o)⟩ := by
  let w := bitEncode row
  have first := copy_source c w o i v
  obtain ⟨v', hr⟩ := loop_run c row w [] o i 0 w.length false (by simp [w]) le_rfl
  refine ⟨v', ?_⟩
  have hm := (first.trans hr).mono (B' := 30 * (w.length + 1)) (by dsimp only [w]; omega)
  simpa only [Nat.add_zero] using hm

/- The number of consecutive frame payloads required by the move. -/
def width : Choice → ℕ
  | .swap2 => 2
  | .left3 | .right3 => 3

private theorem localMove_isSome (c : Choice) (r : List ℕ) :
    (localMove c r).isSome ↔ width c ≤ r.length := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨z, r⟩⟩⟩ <;> cases c <;>
    simp [localMove, width]

/- The move succeeds exactly when the complete block exists at the given index. -/
theorem moveAt_isSome (c : Choice) (i : ℕ) (r : List ℕ) :
    (moveAt c i r).isSome ↔ i + width c ≤ r.length := by
  rw [moveAt_take_drop, Option.isSome_map, localMove_isSome, List.length_drop]
  have h : 0 < width c := by cases c <;> decide
  omega

/- Success exposes the exact canonical moved word, with the previous output as a suffix. -/
theorem run_some (c : Choice) (row moved : List ℕ) (i : ℕ) (o : List Bool) (v : Bool)
    (h : moveAt c i row = some moved) :
    let w := bitEncode row
    ∃ v', RunLe (prog c) (30 * (w.length + 1)) ⟨some .copy, v, initial w i o⟩
      ⟨some (.done true), v', initial w i (bitEncode moved ++ o)⟩ := by
  simpa only [h, Option.isSome_some, result, Option.elim_some, List.reverse_nil, List.nil_append]
    using run c row i o v

/- An out-of-range position reaches rejection, with its entire original layout restored. -/
theorem run_out_of_range (c : Choice) (row : List ℕ) (i : ℕ) (o : List Bool) (v : Bool)
    (h : row.length < i + width c) :
    let w := bitEncode row
    ∃ v', RunLe (prog c) (30 * (w.length + 1)) ⟨some .copy, v, initial w i o⟩
      ⟨some (.done false), v', initial w i o⟩ := by
  have hn : moveAt c i row = none := by
    cases he : moveAt c i row with
    | none => rfl
    | some moved => exact (Nat.not_le.mpr h ((moveAt_isSome c i row).mp (by simp [he]))).elim
  simpa only [hn, Option.isSome_none, result, Option.elim_none] using run c row i o v

/- Embedded short moves preserve every tape outside their workspace on success and failure. -/
theorem run_embedded {J L : Type} [DecidableEq J] {Γ : J → Type}
    (c : Choice) (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → L)
    {M : L → TM2.Stmt Γ L Bool} (he : Embeds E φ (prog c) M)
    (row : List ℕ) (i : ℕ) (o : List Bool) (v : Bool) (S : ∀ k, List (Γ k))
    (hS : Agree E (initial (bitEncode row) i o) S) :
    let w := bitEncode row
    ∃ v' T, RunLe M (30 * (w.length + 1)) ⟨some (φ .copy), v, S⟩
      ⟨some (φ (.done (moveAt c i row).isSome)), v', T⟩ ∧
      Frame E S T ∧ Agree E (initial w i (result (moveAt c i row) [] o)) T := by
  obtain ⟨v', h⟩ := run c row i o v
  obtain ⟨T, hr, ha, hf⟩ := runLe_embed φ he h hS
  exact ⟨v', T, hr, hf, ha⟩

end Cslib.Complexity.ClosestShortMove
