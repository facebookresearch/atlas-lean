/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Certificate
public import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Frames
public import CSLibExt.Computability.Complexity.Host
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatMachine
public import Mathlib.Tactic.FinCases
public import MathlibExt.Computability.TuringMachine.Program

/-!
# A checked block interchange

Read five framed pieces, normalize the natural-number words, and match their concatenation
against the current row. The first and second swapped blocks must be nonempty. Reassemble the
pieces in the exchanged order.
-/

@[expose] public section

section

open Turing Function MetaMathlibExt.TM2Program

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine

section Prefix
variable {K L : Type} [DecidableEq K]

-- Consume a complete expected bit block from the front of a stream. Store it in
-- reverse order for later reassembly. The two statements are inlineable at callers' labels.
def matchRead (a : K) (pending : Bool → L) (good : L) :
    TM2.Stmt (fun _ : K => Bool) L Bool :=
  .peek a (fun _ o => o.isNone) <| .branch id
    (.goto fun _ => good)
    (.pop a (fun _ o => o.getD false) (.goto pending))

def matchBit (b rev : K) (again reject : L) (x : Bool) :
    TM2.Stmt (fun _ : K => Bool) L Bool :=
  .peek b (fun _ y => y == some x) <| .branch id
    (.pop b (fun _ _ => false) (.push rev (fun _ => x) (.goto fun _ => again)))
    (.goto fun _ => reject)

variable {M : L → TM2.Stmt (fun _ : K => Bool) L Bool}
variable {a b c : K} {start good bad : L} {pending : Bool → L}

private lemma read_nil (hr : M start = matchRead a pending good)
    (S : K → List Bool) (h : S a = []) (v : Bool) :
    Run M 1 ⟨some start, v, S⟩ ⟨some good, true, S⟩ := by
  apply Run.single
  simp [hr, matchRead, TM2.stepAux, h]

private lemma read_cons (hr : M start = matchRead a pending good)
    (S : K → List Bool) (x : Bool) (xs : List Bool) (h : S a = x :: xs) (v : Bool) :
    Run M 1 ⟨some start, v, S⟩ ⟨some (pending x), x, update S a xs⟩ := by
  apply Run.single
  simp [hr, matchRead, TM2.stepAux, h]

private lemma bit_match {x : Bool} (ht : M (pending x) = matchBit b c start bad x)
    (S : K → List Bool) (xs : List Bool) (h : S b = x :: xs) (v : Bool) :
    Run M 1 ⟨some (pending x), v, S⟩
      ⟨some start, false, update (update S b xs) c (x :: (update S b xs) c)⟩ := by
  apply Run.single
  simp [ht, matchBit, TM2.stepAux, h]

private lemma bit_mismatch {x : Bool} (ht : M (pending x) = matchBit b c start bad x)
    (S : K → List Bool) (h : (S b).head? ≠ some x) (v : Bool) :
    Run M 1 ⟨some (pending x), v, S⟩ ⟨some bad, false, S⟩ := by
  apply Run.single
  simp [ht, matchBit, TM2.stepAux, h]

lemma match_prefix_run (hr : M start = matchRead a pending good)
    (ht : ∀ x, M (pending x) = matchBit b c start bad x)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (xs ys : List Bool) (S : K → List Bool) (ha : S a = xs) (hb : S b = ys) (v : Bool) :
    ∃ v' T, RunLe M (2 * xs.length + 1) ⟨some start, v, S⟩
      ⟨some (if xs.isPrefixOf ys then good else bad), v', T⟩ ∧
      (xs.isPrefixOf ys = true → T a = [] ∧ T b = ys.drop xs.length ∧
        T c = xs.reverse ++ S c) ∧
      ∀ d, d ≠ a → d ≠ b → d ≠ c → T d = S d := by
  induction xs generalizing ys S v with
  | nil =>
    exact ⟨true, S, by simpa
      using (read_nil hr S ha v).le le_rfl, by simp [ha, hb], fun _ _ _ _ => rfl⟩
  | cons x xs ih =>
    let S₁ := update S a xs
    have hr1 : Run M 1 ⟨some start, v, S⟩ ⟨some (pending x), x, S₁⟩ :=
      read_cons hr S x xs ha v
    have h1b : S₁ b = ys := by simpa [S₁, update_of_ne hab.symm] using hb
    have reject (hxy : ys.head? ≠ some x) (hne : (x :: xs).isPrefixOf ys = false) :
        ∃ v' T, RunLe M (2 * (x :: xs).length + 1) ⟨some start, v, S⟩
          ⟨some (if (x :: xs).isPrefixOf ys then good else bad), v', T⟩ ∧
          ((x :: xs).isPrefixOf ys = true → T a = [] ∧ T b = ys.drop (x :: xs).length ∧
            T c = (x :: xs).reverse ++ S c) ∧
          ∀ d, d ≠ a → d ≠ b → d ≠ c → T d = S d := by
      have hmiss := bit_mismatch (ht x) S₁ (by simpa only [h1b] using hxy) x
      refine ⟨false, S₁, ?_, by simp [hne], fun d hd _ _ => update_of_ne hd _ _⟩
      simpa [hne] using ((hr1.trans hmiss).le (Nat.le_refl _)).mono (by simp; omega)
    cases ys with
    | nil => exact reject (by simp) (by simp)
    | cons y ys =>
      by_cases hxy : x = y
      · subst y
        let S₂ := update (update S₁ b ys) c (x :: S c)
        have hhit : Run M 1 ⟨some (pending x), x, S₁⟩ ⟨some start, false, S₂⟩ := by
          simpa only [S₂, S₁, update_of_ne hbc.symm, update_of_ne hac.symm] using
            bit_match (ht x) S₁ ys h1b x
        have h2a : S₂ a = xs := by simp [S₂, S₁, update_of_ne hac, update_of_ne hab]
        have h2b : S₂ b = ys := by simp [S₂, update_of_ne hbc]
        have h2c : S₂ c = x :: S c := by simp [S₂]
        obtain ⟨v', T, h, Tout, Tframe⟩ := ih ys S₂ h2a h2b false
        refine ⟨v', T, ?_, ?_, ?_⟩
        · have ht := ((hr1.trans hhit).le (Nat.le_refl _)).trans h
          simpa [List.isPrefixOf] using ht.mono (by simp; omega)
        · intro hp
          have hh : xs.isPrefixOf ys = true := by simpa [List.isPrefixOf] using hp
          obtain ⟨hTa, hTb, hTc⟩ := Tout hh
          exact ⟨hTa, by simpa
            using hTb, by simpa [h2c, List.reverse_cons, List.append_assoc] using hTc⟩
        · intro d hd₁ hd₂ hd₃
          rw [Tframe d hd₁ hd₂ hd₃]
          simp [S₂, S₁, update_of_ne hd₃, update_of_ne hd₂, update_of_ne hd₁]
      · exact reject (by simpa [eq_comm] using hxy) (by simp [List.isPrefixOf, hxy])

end Prefix
end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine

end

section

/- A raw block-interchange kernel. `p x m y t` are arbitrary bit lists on
separate stacks; framing is a caller concern. The two exchanged lists must be
nonempty. On success only the rewritten row remains in the local workspace. -/

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.RawBlockInterchange

open Turing Function MetaMathlibExt.TM2Program
open Cslib.Complexity

inductive Seg | p | x | m | y | t
  deriving DecidableEq

abbrev Bits := List Bool
abbrev Parts := Seg → Bits

inductive K | row | field (s : Seg) | rev (s : Seg)
  deriving DecidableEq

inductive Lab
  | start | read (s : Seg) | bit (s : Seg) (b : Bool) | endRead | put (s : Seg) | yes | no
  deriving DecidableEq

instance : Fintype Seg where
  elems := {Seg.p, .x, .m, .y, .t}
  complete s := by cases s <;> simp

instance : Fintype K where
  elems := {K.row} ∪ Finset.univ.image K.field ∪ Finset.univ.image K.rev
  complete k := by cases k <;> simp

instance : Fintype Lab where
  elems := {Lab.start, .endRead, .yes, .no} ∪ Finset.univ.image Lab.read ∪
    Finset.univ.image (fun q : Seg × Bool => Lab.bit q.1 q.2) ∪ Finset.univ.image Lab.put
  complete l := by cases l <;> simp

def readNext : Seg → Lab
  | .p => .read .x
  | .x => .read .m
  | .m => .read .y
  | .y => .read .t
  | .t => .endRead

def putNext : Seg → Lab
  | .t => .put .x
  | .x => .put .m
  | .m => .put .y
  | .y => .put .p
  | .p => .yes

def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .start => .peek (.field .x) (fun _ o => o.isNone) <| .branch id (.goto fun _ => .no) <|
      .peek (.field .y) (fun _ o => o.isNone) <| .branch id
        (.goto fun _ => .no) (.goto fun _ => .read .p)
  | .read s => matchRead (.field s) (.bit s) (readNext s)
  | .bit s b => matchBit .row (.rev s) (.read s) .no b
  | .endRead => .peek .row (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .put .t) (.goto fun _ => .no)
  | .put s => moveB (.rev s) .row some id (.put s) (putNext s)
  | .yes | .no => .halt

abbrev component : Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := [.row, .field .p, .field .x, .field .m, .field .y, .field .t,
    .rev .p, .rev .x, .rev .m, .rev .y, .rev .t]
  ks_nodup := by decide
  mem_ks k := by cases k with | row => decide | field s | rev s => cases s <;> decide

def layout (row : Bits) (segments reversed : Parts) : K → Bits
  | .row => row
  | .field s => segments s
  | .rev s => reversed s

abbrev emptyParts : Parts := fun _ => []
abbrev init (row : Bits) (segments : Parts) : K → Bits := layout row segments emptyParts

def before (f : Parts) : Bits := f .p ++ f .x ++ f .m ++ f .y ++ f .t
def after (f : Parts) : Bits := f .p ++ f .y ++ f .m ++ f .x ++ f .t

def localSize (row : Bits) (f : Parts) : Nat :=
  row.length + (f .p).length + (f .x).length + (f .m).length + (f .y).length + (f .t).length

private theorem seg_len (row : Bits) (f : Parts) (s : Seg) : (f s).length ≤ localSize row f := by
  cases s <;> unfold localSize <;> omega

def entry (label : Seg → Lab) (finish : Lab) : List Seg → Lab
  | [] => finish
  | s :: _ => label s

def linked (label : Seg → Lab) (finish : Lab) (next : Seg → Lab) : List Seg → Prop
  | [] => True
  | s :: ss => next s = entry label finish ss ∧ linked label finish next ss

def cat (f : Parts) : List Seg → Bits
  | [] => []
  | s :: ss => f s ++ cat f ss

def put (r : Parts) : List Seg → Bits → Bits
  | [], row => row
  | s :: ss, row => put r ss ((r s).reverse ++ row)

def drained (f : Parts) (ss : List Seg) : Parts := fun s => if s ∈ ss then [] else f s
def saved (f r : Parts) (ss : List Seg) : Parts :=
  fun s => if s ∈ ss then (f s).reverse ++ r s else r s

private theorem drained_cons (f : Parts) (s : Seg) (ss : List Seg) :
    drained (update f s []) ss = drained f (s :: ss) := by
  funext q
  by_cases h : q = s
  · subst q
    by_cases hq : s ∈ ss <;> simp [drained, hq]
  · simp [drained, h]

private theorem saved_cons (f r : Parts) (s : Seg) (ss : List Seg) (hs : s ∉ ss) :
    saved (update f s []) (update r s ((f s).reverse ++ r s)) ss = saved f r (s :: ss) := by
  funext q
  by_cases h : q = s
  · subst q
    simp [saved, hs]
  · simp [saved, h]

private theorem cat_congr (f g : Parts) (ss : List Seg) (h : ∀ s ∈ ss, f s = g s) :
    cat f ss = cat g ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [cat, h s (by simp), ih (fun q hq => h q (by simp [hq]))]

private theorem put_congr (f g : Parts) (ss : List Seg) (row : Bits)
    (h : ∀ s ∈ ss, f s = g s) : put f ss row = put g ss row := by
  induction ss generalizing row with
  | nil => rfl
  | cons s ss ih =>
    simp only [put, h s (by simp), ih _ (fun q hq => h q (by simp [hq]))]

private theorem untouched (f : Parts) (s : Seg) (ss : List Seg) (hs : s ∉ ss) :
    ∀ q ∈ ss, update f s [] q = f q := by
  intro q hq
  have hne : q ≠ s := by intro h; subst q; exact hs hq
  exact update_of_ne hne _ _

private theorem bound_update {N : Nat} {f : Parts} (s : Seg) (h : ∀ q, (f q).length ≤ N) :
    ∀ q, (update f s [] q).length ≤ N := by
  intro q
  by_cases he : q = s
  · subst q; simp
  · simpa only [update_of_ne he] using h q

private theorem cost_cons {step cap len : Nat} (h : step ≤ cap) :
    step + len * cap ≤ (len + 1) * cap := by
  rw [Nat.succ_mul len cap]
  omega

private theorem prefix_iff (p row : Bits) :
    p.isPrefixOf row = true ↔ ∃ t, row = p ++ t := by
  induction p generalizing row with
  | nil => simp
  | cons b p ih =>
    cases row with
    | nil => simp [List.isPrefixOf]
    | cons c row =>
      by_cases h : b = c
      · subst c; simp [List.isPrefixOf, ih]
      · simp [List.isPrefixOf, h, Ne.symm h]

private theorem prefix_cancel (p a b : Bits) :
    (p ++ a).isPrefixOf (p ++ b) = a.isPrefixOf b := by
  induction p with
  | nil => rfl
  | cons x xs ih => simpa [List.isPrefixOf] using ih

private theorem read_one (s : Seg) (row : Bits) (f r : Parts) (v : Bool) :
    ∃ w S, RunLe prog (2 * (f s).length + 1) ⟨some (.read s), v, layout row f r⟩
      ⟨some (if (f s).isPrefixOf row then readNext s else .no), w, S⟩ ∧
      ∀ tail, row = f s ++ tail →
        S = layout tail (update f s []) (update r s ((f s).reverse ++ r s)) := by
  obtain ⟨w, S, h, hout, hframe⟩ := match_prefix_run (M := prog)
    (a := .field s) (b := .row) (c := .rev s) (start := .read s)
    (good := readNext s) (bad := .no) (pending := Lab.bit s) rfl (fun _ => rfl)
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    (f s) row (layout row f r) rfl rfl v
  refine ⟨w, S, h, ?_⟩
  intro tail ht
  obtain ⟨hf, hrow, hrev⟩ := hout ((prefix_iff _ _).2 ⟨tail, ht⟩)
  funext k
  cases k with
  | row => simpa [layout, ht] using hrow
  | field q =>
    by_cases hq : q = s
    · subst q; simpa [layout] using hf
    · rw [hframe (.field q) (by simpa using hq) (by intro hh; cases hh) (by intro hh; cases hh)]
      simp [layout, update_of_ne hq]
  | rev q =>
    by_cases hq : q = s
    · subst q; simpa [layout] using hrev
    · rw [hframe (.rev q) (by intro hh; cases hh) (by intro hh; cases hh) (by simpa using hq)]
      simp [layout, update_of_ne hq]

private theorem read_all (ss : List Seg) (hlink : linked Lab.read .endRead readNext ss)
    (hnd : ss.Nodup) (N : Nat) (row : Bits) (f r : Parts) (v : Bool)
    (hN : ∀ s, (f s).length ≤ N) :
    ∃ w S, RunLe prog (ss.length * (2 * N + 1))
      ⟨some (entry Lab.read .endRead ss), v, layout row f r⟩
      ⟨some (if (cat f ss).isPrefixOf row then .endRead else .no), w, S⟩ ∧
      ∀ tail, row = cat f ss ++ tail → S = layout tail (drained f ss) (saved f r ss) := by
  induction ss generalizing row f r v with
  | nil =>
    refine ⟨v, layout row f r, ?_, ?_⟩
    · simpa [entry, cat] using RunLe.refl 0 (M := prog) ⟨some Lab.endRead, v, layout row f r⟩
    · intro tail htail
      simp only [cat, List.nil_append] at htail
      subst tail
      rfl
  | cons s ss ih =>
    obtain ⟨hs, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hn, hlink'⟩ := hlink
    obtain ⟨v₁, S₁, h₁, hS₁⟩ := read_one s row f r v
    have hc : 2 * (f s).length + 1 ≤ 2 * N + 1 := by have := hN s; omega
    cases hp : (f s).isPrefixOf row with
    | false =>
      have hbad : (cat f (s :: ss)).isPrefixOf row = false := by
        cases hall : (cat f (s :: ss)).isPrefixOf row
        · rfl
        · obtain ⟨tail, htail⟩ := (prefix_iff _ _).1 hall
          have hpre := (prefix_iff (f s) row).2
            ⟨cat f ss ++ tail, by simpa [cat, List.append_assoc] using htail⟩
          simp [hp] at hpre
      refine ⟨v₁, S₁, ?_, ?_⟩
      · have hb : 2 * (f s).length + 1 ≤ (ss.length + 1) * (2 * N + 1) := by
          rw [Nat.succ_mul ss.length (2 * N + 1)]; omega
        simpa [entry, hp, hbad] using h₁.mono hb
      · intro tail htail
        have hpre := (prefix_iff _ _).2 ⟨tail, htail⟩
        simp [hbad] at hpre
    | true =>
      obtain ⟨tail, ht⟩ := (prefix_iff _ _).1 hp
      have he := hS₁ tail ht
      let f' := update f s []
      let r' := update r s ((f s).reverse ++ r s)
      have hcat : cat f' ss = cat f ss := cat_congr _ _ _ (untouched f s ss hs)
      obtain ⟨v₂, S₂, h₂, hS₂⟩ := ih hlink' hnd' tail f' r' v₁ (bound_update s hN)
      have hright : (cat f (s :: ss)).isPrefixOf row = (cat f' ss).isPrefixOf tail := by
        rw [hcat, ht]; exact prefix_cancel _ _ _
      have h₁' : RunLe prog (2 * (f s).length + 1) ⟨some (.read s), v, layout row f r⟩
          ⟨some (entry Lab.read .endRead ss), v₁, layout tail f' r'⟩ := by
        simpa only [hp, Bool.true_eq, ite_true, hn, he] using h₁
      refine ⟨v₂, S₂, ?_, ?_⟩
      · simpa only [entry, hright, List.length_cons] using (h₁'.trans h₂).mono (cost_cons hc)
      · intro rest hrest
        have htail : tail = cat f' ss ++ rest := by
          rw [ht, cat, List.append_assoc] at hrest
          rw [hcat]
          simpa using congrArg (List.drop (f s).length) hrest
        rw [hS₂ rest htail]
        simp only [f', r', drained_cons, saved_cons f r s ss hs]

private theorem put_one (s : Seg) (row : Bits) (f r : Parts) (v : Bool) :
    ∃ w, RunLe prog ((r s).length + 1) ⟨some (.put s), v, layout row f r⟩
      ⟨some (putNext s), w, layout ((r s).reverse ++ row) f (update r s [])⟩ := by
  obtain ⟨w, S, h, hrev, hrow, hframe⟩ := moveB_run (M := prog)
    (a := .rev s) (b := .row) (d := some) (g := id) (self := .put s) (next := putNext s)
    rfl (by intro h; cases h) (r s) (r s) [] v (layout row f r) (by simp [layout]) rfl rfl
  have he : S = layout ((r s).reverse ++ row) f (update r s []) := by
    funext k
    cases k with
    | row => simpa [layout] using hrow
    | field q => exact hframe _ (by intro h; cases h) (by intro h; cases h)
    | rev q =>
      by_cases hq : q = s
      · subst q; simpa [layout] using hrev
      · rw [hframe (.rev q) (by simpa using hq) (by intro h; cases h)]
        simp [layout, update_of_ne hq]
  exact ⟨w, he ▸ h.le le_rfl⟩

private theorem put_all (ss : List Seg) (hlink : linked Lab.put .yes putNext ss) (hnd : ss.Nodup)
    (N : Nat) (row : Bits) (f r : Parts) (v : Bool) (hN : ∀ s, (r s).length ≤ N) :
    ∃ w, RunLe prog (ss.length * (N + 1))
      ⟨some (entry Lab.put .yes ss), v, layout row f r⟩
      ⟨some .yes, w, layout (put r ss row) f (drained r ss)⟩ := by
  induction ss generalizing row r v with
  | nil =>
    refine ⟨v, ?_⟩
    have hempty : drained r [] = r := rfl
    simpa only [List.length_nil, Nat.zero_mul, entry, put, hempty] using
      RunLe.refl 0 (M := prog) ⟨some Lab.yes, v, layout row f r⟩
  | cons s ss ih =>
    obtain ⟨hs, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hn, hlink'⟩ := hlink
    obtain ⟨v₁, h₁⟩ := put_one s row f r v
    let row' := (r s).reverse ++ row
    obtain ⟨v₂, h₂⟩ := ih hlink' hnd' row' (update r s []) v₁ (bound_update s hN)
    rw [hn] at h₁
    have hput := put_congr (update r s []) r ss row' (untouched r s ss hs)
    refine ⟨v₂, ?_⟩
    have h := (h₁.trans h₂).mono (cost_cons (Nat.add_le_add_right (hN s) 1) (len := ss.length))
    simpa only [entry, List.length_cons, hput, put, drained_cons] using h

private theorem gate (row : Bits) (f : Parts) (v : Bool) :
    ∃ w, Run prog 1 ⟨some .start, v, init row f⟩
      ⟨some (if f .x = [] ∨ f .y = [] then .no else .read .p), w, init row f⟩ := by
  refine ⟨if f .x = [] ∨ f .y = [] then true else false, Run.single ?_⟩
  cases hx : f .x <;> cases hy : f .y <;> simp [prog, TM2.stepAux, layout, hx, hy]

private theorem end_read (row : Bits) (f r : Parts) (v : Bool) :
    Run prog 1 ⟨some .endRead, v, layout row f r⟩
      ⟨some (if row = [] then .put .t else .no), row.isEmpty, layout row f r⟩ := by
  apply Run.single
  cases row <;> simp [prog, TM2.stepAux, layout]

/- Exact raw kernel contract, for every initial row and every choice of the
five bit lists. Rejecting stack contents are unspecified. On success the five
input and five reversal stacks are cleared and `.row` holds `after f`. -/
theorem run (row : Bits) (f : Parts) (v : Bool) :
    ∃ w S, RunLe prog (15 * localSize row f + 12) ⟨some .start, v, init row f⟩
      ⟨some (if row = before f ∧ f .x ≠ [] ∧ f .y ≠ [] then .yes else .no), w, S⟩ ∧
      (row = before f ∧ f .x ≠ [] ∧ f .y ≠ [] → S = init (after f) emptyParts) := by
  let N := localSize row f
  let rs := [Seg.p, .x, .m, .y, .t]
  let ps := [Seg.t, .x, .m, .y, .p]
  have hcat : cat f rs = before f := by simp [rs, cat, before, List.append_assoc]
  obtain ⟨v₁, hg⟩ := gate row f v
  by_cases hblank : f .x = [] ∨ f .y = []
  · have hp : ¬ (row = before f ∧ f .x ≠ [] ∧ f .y ≠ []) := by aesop
    refine ⟨v₁, init row f, ?_, fun h => (hp h).elim⟩
    simpa only [ite_eq_left hblank, ite_eq_right hp] using hg.le (show 1 ≤ 15 * N + 12 by omega)
  · have hx : f .x ≠ [] := fun h => hblank (.inl h)
    have hy : f .y ≠ [] := fun h => hblank (.inr h)
    simp only [ite_eq_right hblank] at hg
    obtain ⟨v₂, S₂, hr, hS₂⟩ := read_all rs (by simp [rs, linked, entry, readNext])
      (by decide) N row f emptyParts v₁ (seg_len row f)
    cases hp : (cat f rs).isPrefixOf row with
    | false =>
      have hne : row ≠ before f := by
        intro h
        have ht := (prefix_iff (cat f rs) row).2 ⟨[], by simpa [hcat] using h⟩
        simp [hp] at ht
      have ht := hg.le le_rfl |>.trans hr
      refine ⟨v₂, S₂, ?_, by simp [hne]⟩
      have hb : 1 + rs.length * (2 * N + 1) ≤ 15 * N + 12 := by simp [rs]; omega
      simpa [rs, entry, hp, hne] using ht.mono hb
    | true =>
      obtain ⟨tail, htail⟩ := (prefix_iff _ _).1 hp
      have hd : drained f rs = emptyParts := by funext s; cases s <;> simp [drained, rs]
      have hs : saved f emptyParts rs = (fun s => (f s).reverse) := by
        funext s; cases s <;> simp [saved, rs]
      have he := hS₂ tail htail
      have hr' : RunLe prog (rs.length * (2 * N + 1)) ⟨some (.read .p), v₁, init row f⟩
          ⟨some .endRead, v₂, layout tail emptyParts (fun s => (f s).reverse)⟩ := by
        simpa [rs, entry, hp, he, hd, hs] using hr
      have h := (hg.le le_rfl).trans (hr'.trans ((end_read tail emptyParts
        (fun s => (f s).reverse) v₂).le le_rfl))
      cases tail with
      | nil =>
        have heq : row = before f := by simpa [hcat] using htail
        obtain ⟨v₃, ho⟩ := put_all ps (by simp [ps, linked, entry, putNext]) (by decide)
          N [] emptyParts (fun s => (f s).reverse) true (by intro s; simpa using seg_len row f s)
        have hput : put (fun s => (f s).reverse) ps [] = after f := by
          simp [put, ps, after, List.append_assoc]
        have hzero : drained (fun s => (f s).reverse) ps = emptyParts := by
          funext s; cases s <;> simp [drained, ps]
        refine ⟨v₃, init (after f) emptyParts, ?_, fun _ => rfl⟩
        have hh := h.trans ho
        have hb : 1 + (rs.length * (2 * N + 1) + 1) + ps.length * (N + 1) ≤
            15 * N + 12 := by simp [rs, ps]; omega
        simpa [N, heq, hx, hy, hput, hzero] using hh.mono hb
      | cons b tail =>
        have hne : row ≠ before f := by
          intro eq
          have hh : (cat f rs ++ b :: tail).length = (cat f rs).length :=
            congrArg List.length (htail.symm.trans (eq.trans hcat.symm))
          simp at hh
        have hb : 1 + (rs.length * (2 * N + 1) + 1) ≤ 15 * N + 12 := by simp [rs]; omega
        exact ⟨false, layout (b :: tail) emptyParts (fun s => (f s).reverse),
          by simpa [hne] using h.mono hb, by simp [hne]⟩

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.RawBlockInterchange

end

section

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.FramedCNF

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.NormalizeFields

inductive K (n : ℕ) | input (i : Fin n) | output (i : Fin n) | aux (k : ListNatMachine.K)
  deriving DecidableEq

instance (n : ℕ) : Fintype (K n) where
  elems := (Finset.univ.image K.input ∪ Finset.univ.image K.output) ∪ Finset.univ.image K.aux
  complete k := by cases k <;> simp

inductive Lab (n : ℕ) | row (i : Fin n) (l : ListNatMachine.Lab) | yes | no
  deriving DecidableEq

instance (n : ℕ) : Fintype (Lab n) where
  elems := {Lab.yes, Lab.no} ∪
    Finset.univ.image (fun u : Fin n × ListNatMachine.Lab => .row u.1 u.2)
  complete l := by
    cases l with
    | row i l => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, l), by simp, rfl⟩)
    | _ => simp

def target {n : ℕ} (i : Fin n) : ListNatMachine.K → K n
  | .input => .input i
  | .output => .output i
  | k => .aux k

def emb {n : ℕ} (i : Fin n) : SEmb (fun _ : ListNatMachine.K => Bool) (fun _ : K n => Bool) where
  e := target i
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  ι _ := Equiv.refl Bool

def entry (n i : ℕ) : Lab n := if h : i < n then .row ⟨i, h⟩ .loop else .yes

def next {n : ℕ} (i : Fin n) : ListNatMachine.Lab → Lab n
  | .good => entry n (i.val + 1)
  | .bad => .no
  | l => .row i l

def prog {n : ℕ} : Lab n → TM2.Stmt (fun _ : K n => Bool) (Lab n) Bool
  | .row i l => mapS (emb i) (next i) (ListNatMachine.prog l)
  | .yes | .no => .halt

private lemma embeds_row {n : ℕ} (i : Fin n) :
    Embeds (emb i) (next i) ListNatMachine.prog prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma outside_inputs {n : ℕ} {i j : Fin n} {S T : K n → List Bool}
    (h : Frame (emb i) S T) (hn : j ≠ i) : T (.input j) = S (.input j) := by
  apply h
  intro k
  cases k <;> simp [emb, target, Ne.symm hn]

private lemma outside_outputs {n : ℕ} {i j : Fin n} {S T : K n → List Bool}
    (h : Frame (emb i) S T) (hn : j ≠ i) : T (.output j) = S (.output j) := by
  apply h
  intro k
  cases k <;> simp [emb, target, Ne.symm hn]

def CleanAux {n : ℕ} (S : K n → List Bool) : Prop :=
  ∀ k : ListNatMachine.K, S (.aux k) = []

def AllParsed {n : ℕ} (raw : Fin n → List Bool) (i : ℕ) : Prop :=
  ∀ j : Fin n, i ≤ j.val → (bitDecode (α := List ℕ) (raw j)).isSome

private theorem normalize_loop {n : ℕ} (k i B : ℕ) (hi : i + k = n)
    (raw : Fin n → List Bool) (hb : ∀ j, (raw j).length ≤ B)
    (S : K n → List Bool) (v : Bool) (hc : CleanAux S)
    (hI : ∀ j : Fin n, i ≤ j.val → S (.input j) = raw j)
    (hO : ∀ j : Fin n, i ≤ j.val → S (.output j) = []) :
    ∃ v' T l, RunLe prog (k * (11 * B + 2)) ⟨some (entry n i), v, S⟩ ⟨some l, v', T⟩ ∧
      (l = .yes ↔ AllParsed raw i) ∧ (l = .no ↔ ¬ AllParsed raw i) ∧
      (∀ j : Fin n, j.val < i → T (.input j) = S (.input j) ∧
        T (.output j) = S (.output j)) ∧
      (AllParsed raw i → CleanAux T ∧ ∀ j : Fin n, i ≤ j.val →
        T (.input j) = [] ∧ ∀ row : List ℕ, bitDecode (raw j) = some row →
          T (.output j) = bitEncode row) := by
  induction k generalizing i S v with
  | zero =>
    have hs : i = n := by omega
    subst i
    have hAll : AllParsed raw n := fun j hbad => (Nat.not_le_of_lt j.isLt hbad).elim
    refine ⟨v, S, .yes, ?_, by simp [hAll], by simp [hAll], fun _ _ => ⟨rfl, rfl⟩, ?_⟩
    · simpa [entry] using (RunLe.refl 0 ⟨some (.yes : Lab n), v, S⟩)
    · intro _
      exact ⟨hc, fun j hbad => (Nat.not_le_of_lt j.isLt hbad).elim⟩
  | succ k ih =>
    let j : Fin n := ⟨i, by omega⟩
    have hi' : i < n := j.isLt
    have hj : j.val = i := rfl
    have hentry : entry n i = .row j .loop := by simp [entry, hi', j]
    have agree : Agree (emb j)
        (ListNatMachine.st (raw j) [] [] (NormalizeMachine.st [] [] [])) S := by
      intro a
      cases a with
      | input => simpa [emb, target, ListNatMachine.st] using hI j (by rfl)
      | output => simpa [emb, target, ListNatMachine.st] using hO j (by rfl)
      | acc => simpa [emb, target, ListNatMachine.st] using hc .acc
      | nat a =>
        have hh := hc (.nat a)
        cases a <;> simpa [emb, target, ListNatMachine.st, NormalizeMachine.st] using hh
    obtain ⟨v₁, S₁, hr, hf, hout⟩ := ListNatMachine.run_embedded (emb j) (next j)
      (embeds_row j) (raw j) v S agree
    have hr_le : 11 * (raw j).length + 2 ≤ 11 * B + 2 := by have := hb j; omega
    have hprev (a : Fin n) (ha : a.val < i) : a ≠ j := by
      intro e
      exact ha.ne ((congrArg Fin.val e).trans hj)
    cases h : bitDecode (α := List ℕ) (raw j) with
    | none =>
      have hAll : ¬AllParsed raw i := by
        intro hh
        have hfalse := hh j (by rfl)
        simp [h] at hfalse
      have hmul : 11 * B + 2 ≤ (k + 1)*(11 * B + 2) := by rw [Nat.add_mul]; omega
      exact ⟨v₁, S₁, .no, by simpa [h, hentry, next] using hr.mono (hr_le.trans hmul),
        by simp [hAll], by simp [hAll], fun a ha =>
          ⟨outside_inputs hf (hprev a ha), outside_outputs hf (hprev a ha)⟩,
        fun contra => (hAll contra).elim⟩
    | some row =>
      have oh := hout row h
      have hc₁ : CleanAux S₁ := by
        intro a
        cases a with
        | input =>
          rw [hf _ (fun k h => by cases k <;> cases h)]
          exact hc .input
        | output =>
          rw [hf _ (fun k h => by cases k <;> cases h)]
          exact hc .output
        | acc => simpa [emb, target, ListNatMachine.st] using oh .acc
        | nat a =>
          have hh := oh (.nat a)
          cases a <;> simpa [emb, target, ListNatMachine.st, NormalizeMachine.st] using hh
      have hne (a : Fin n) (ha : i + 1 ≤ a.val) : a ≠ j := by
        intro e
        have he := (congrArg Fin.val e).trans hj
        omega
      have hI₁ (a : Fin n) (ha : i + 1 ≤ a.val) : S₁ (.input a) = raw a :=
        (outside_inputs hf (hne a ha)).trans (hI a (by omega))
      have hO₁ (a : Fin n) (ha : i + 1 ≤ a.val) : S₁ (.output a) = [] :=
        (outside_outputs hf (hne a ha)).trans (hO a (by omega))
      obtain ⟨v₂, S₂, l, hr₂, yes, no, hprev₂, hout₂⟩ := ih (i + 1) (by omega)
        S₁ v₁ hc₁ hI₁ hO₁
      have hAll : AllParsed raw i ↔ AllParsed raw (i + 1) := by
        refine ⟨fun u a ha => u a (by omega), ?_⟩
        intro u a ha
        by_cases hh : a.val = i
        · have ae : a = j := Fin.ext (hh.trans hj.symm)
          subst a
          simp [h]
        · exact u a (by omega)
      have hrun₁ : RunLe prog (11 * B + 2) ⟨some (entry n i), v, S⟩
          ⟨some (entry n (i + 1)), v₁, S₁⟩ := by
        simpa [h, hentry, next, j] using hr.mono hr_le
      refine ⟨v₂, S₂, l, ?_, yes.trans hAll.symm, no.trans (not_congr hAll.symm), ?_, ?_⟩
      · simpa [Nat.add_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun₁.trans hr₂
      · intro a ha
        have hh := hprev₂ a (by omega)
        exact ⟨hh.1.trans (outside_inputs hf (hprev a ha)),
          hh.2.trans (outside_outputs hf (hprev a ha))⟩
      · intro hall
        obtain ⟨hc₂, final⟩ := hout₂ (hAll.mp hall)
        refine ⟨hc₂, ?_⟩
        intro a ha
        by_cases hh : a.val = i
        · have ae : a = j := Fin.ext (hh.trans hj.symm)
          subst a
          have houtj : S₁ (.output j) = bitEncode row := by
            simpa [emb, target, ListNatMachine.st] using oh .output
          have hinputj : S₁ (.input j) = [] := by
            simpa [emb, target, ListNatMachine.st] using oh .input
          have hslots := hprev₂ j (by rw [hj]; omega)
          refine ⟨hslots.1.trans hinputj, ?_⟩
          intro row' he
          have hh' : row = row' := Option.some.inj (h.symm.trans he)
          rw [hslots.2, houtj, hh']
        · exact final a (by omega)

lemma run (n B : ℕ) (raw : Fin n → List Bool) (hb : ∀ j, (raw j).length ≤ B)
    (S : K n → List Bool) (v : Bool) (hc : CleanAux S)
    (hI : ∀ j, S (.input j) = raw j) (hO : ∀ j, S (.output j) = []) :
    ∃ v' T l, RunLe prog (n * (11 * B + 2)) ⟨some (entry n 0), v, S⟩ ⟨some l, v', T⟩ ∧
      (l = .yes ↔ AllParsed raw 0) ∧ (l = .no ↔ ¬ AllParsed raw 0) ∧
      (AllParsed raw 0 → CleanAux T ∧ ∀ j : Fin n,
        T (.input j) = [] ∧ ∀ row : List ℕ, bitDecode (raw j) = some row →
          T (.output j) = bitEncode row) := by
  obtain ⟨v', T, l, hr, hy, hn, _, ht⟩ := normalize_loop n 0 B (by omega) raw hb S v hc
    (fun j _ => hI j) (fun j _ => hO j)
  exact ⟨v', T, l, hr, hy, hn, fun hall => let h := ht hall; ⟨h.1, fun j => h.2 j (by omega)⟩⟩

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.NormalizeFields

end

section

open Turing Function MetaMathlibExt MetaMathlibExt.BitstringEncoding TM2Program TM2Embedding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.MoveRecord

open Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Witness
abbrev Bits := List Bool

def port : RawBlockInterchange.Seg → Fin 5
  | .p => 0 | .x => 1 | .m => 2 | .y => 3 | .t => 4

lemma port_injective : Function.Injective port := by
  intro i j h
  cases i <;> cases j <;> revert h <;> decide

inductive K
  | raw | parseWork | norm (k : NormalizeFields.K 5)
  | row | rev (s : RawBlockInterchange.Seg)
  deriving DecidableEq

instance : Fintype K where
  elems := {K.raw, .parseWork, .row} ∪ Finset.univ.image K.norm ∪ Finset.univ.image K.rev
  complete k := by cases k <;> simp

inductive Label
  | parse (l : FixedFrames.Lab 5) | norm (l : NormalizeFields.Lab 5)
  | move (l : RawBlockInterchange.Lab) | yes | no
  deriving DecidableEq

def fKey : FixedFrames.K 5 → K
  | .input => .raw | .work => .parseWork | .slot i => .norm (.input i)

def fEmb : SEmb (fun _ : FixedFrames.K 5 => Bool) (fun _ : K => Bool) where
  e := fKey
  inj i j h := by cases i <;> cases j <;> cases h <;> rfl
  ι _ := Equiv.refl Bool

def nEmb : SEmb (fun _ : NormalizeFields.K 5 => Bool) (fun _ : K => Bool) where
  e := .norm
  inj _ _ h := K.norm.inj h
  ι _ := Equiv.refl Bool

def mKey : RawBlockInterchange.K → K
  | .row => .row | .rev s => .rev s | .field s => .norm (.output (port s))

def mEmb : SEmb (fun _ : RawBlockInterchange.K => Bool) (fun _ : K => Bool) where
  e := mKey
  inj i j h := by
    cases i <;> cases j
    case field.field a b =>
      exact congrArg RawBlockInterchange.K.field (port_injective (by simpa [mKey] using h))
    case rev.rev a b => simpa [mKey] using h
    all_goals first | rfl | cases h
  ι _ := Equiv.refl Bool

def fLabel : FixedFrames.Lab 5 → Label
  | .yes => .norm (NormalizeFields.entry 5 0) | .no => .no | l => .parse l

def nLabel : NormalizeFields.Lab 5 → Label
  | .yes => .move .start | .no => .no | l => .norm l

def mLabel : RawBlockInterchange.Lab → Label
  | .yes => .yes | .no => .no | l => .move l

def prog : Label → TM2.Stmt (fun _ : K => Bool) Label Bool
  | .parse l => mapS fEmb fLabel (FixedFrames.prog l)
  | .norm l => mapS nEmb nLabel (NormalizeFields.prog l)
  | .move l => mapS mEmb mLabel (RawBlockInterchange.prog l)
  | .yes | .no => .halt

private lemma fOK : Embeds fEmb fLabel FixedFrames.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma nOK : Embeds nEmb nLabel NormalizeFields.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma mOK : Embeds mEmb mLabel RawBlockInterchange.prog prog := by
  intro l
  cases l <;> exact Or.inl rfl

abbrev start : Label := .parse (FixedFrames.entry 5 0)

def init (row raw : Bits) : K → Bits
  | .raw => raw | .row => row | _ => []

def rows (fs : List Bits) (i : Fin 5) : Option (List ℕ) :=
  bitDecode (fs[i.val]?.getD [])

def rowBits (fs : List Bits) (s : RawBlockInterchange.Seg) : Bits :=
  bitEncode ((rows fs (port s)).getD [])

def allDecoded (fs : List Bits) : Prop := ∀ j : Fin 5, (rows fs j).isSome

instance (fs : List Bits) : Decidable (allDecoded fs) :=
  inferInstanceAs (Decidable (∀ j : Fin 5, (rows fs j).isSome))

-- Compare canonical byte streams after exact framing and Nat normalization.
def applyMove (row raw : Bits) : Option Bits :=
  (FixedFrames.decode 5 raw).bind fun fs =>
    if allDecoded fs ∧ row = RawBlockInterchange.before (rowBits fs) ∧
        rowBits fs .x ≠ [] ∧ rowBits fs .y ≠ [] then some (RawBlockInterchange.after (rowBits
          fs)) else none

private lemma extract_slot {fs : List Bits} (h : fs.length = 5) (i : Fin 5) :
    fs[i.val]?.getD [] ∈ fs := by
  have hi : i.val < fs.length := by rw [h]; exact i.isLt
  simp only [List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem _

private lemma decoded_row_norm {fs : List Bits} (h : allDecoded fs) (i : Fin 5) :
    bitDecode (fs[i.val]?.getD []) = some ((rows fs i).getD []) := by
  have hi := h i
  cases he : rows fs i with
  | none => simp [he] at hi
  | some row => simpa [rows, Option.getD_some] using he

private lemma f_preserve {row raw : Bits} {mid : K → Bits}
    (h : Frame fEmb (init row raw) mid) :
    mid .row = row ∧ (∀ j, mid (.rev j) = []) ∧
      (∀ i, mid (.norm (.output i)) = []) ∧
      (∀ k, mid (.norm (.aux k)) = []) := by
  refine ⟨?_, fun j => ?_, fun i => ?_, fun k => ?_⟩ <;>
    apply h <;> intro a <;> cases a <;> simp [fEmb, fKey]

lemma run (row raw : Bits) (v : Bool) :
    ∃ v' T, RunLe prog (15 * row.length + 400 * raw.length + 30) ⟨some start, v, init row raw⟩
      ⟨some (if (applyMove row raw).isSome then .yes else .no), v', T⟩ ∧
      ∀ t, applyMove row raw = some t → T = init t [] := by
  let S0 : FixedFrames.K 5 → Bits := fun k => init row raw (fKey k)
  have ha : Agree fEmb S0 (init row raw) := by intro k; simp [S0, fEmb]
  obtain ⟨v₁, T₁, hf, out⟩ := FixedFrames.run 5 raw v S0 rfl rfl (fun _ => rfl)
  obtain ⟨M₁, hf', ha', hfFrame⟩ := runLe_embed fLabel fOK hf ha
  have hEntry : fLabel (FixedFrames.entry 5 0) = start := rfl
  rw [hEntry] at hf'
  have firstAgree (k : FixedFrames.K 5) : M₁ (fKey k) = T₁ k := by
    simpa [fEmb] using ha' k
  have keep := f_preserve hfFrame
  cases hfdec : FixedFrames.decode 5 raw with
  | none =>
    have hnext : applyMove row raw = none := by unfold applyMove; rw [hfdec]; rfl
    refine ⟨v₁, M₁, ?_, ?_⟩
    · simpa only [hfdec, hnext, Option.isSome_none, Bool.false_eq_true, ite_false, fLabel]
        using hf'.mono (by omega :
          5 * (raw.length + 1) + 1 ≤ 15 * row.length + 400 * raw.length + 30)
    · intro t h; rw [hnext] at h; cases h
  | some fs =>
    let atPort : Fin 5 → Bits := fun j => fs[j.val]?.getD []
    have hlen := (FixedFrames.decode_iff.mp hfdec).1
    have fl := out fs hfdec
    have hslot (j : Fin 5) : M₁ (.norm (.input j)) = atPort j := by
      have h₁ := congrArg (fun p : Option Bits => p.getD []) (fl.2.2 j)
      exact (firstAgree (.slot j)).trans h₁.symm
    have fEmpty : M₁ .raw = [] := (firstAgree .input).trans fl.1
    have wEmpty : M₁ .parseWork = [] := (firstAgree .work).trans fl.2.1
    let S1 : NormalizeFields.K 5 → Bits := fun k => M₁ (.norm k)
    have hn : Agree nEmb S1 M₁ := by intro k; simp [S1, nEmb]
    have hb (j : Fin 5) : (atPort j).length ≤ raw.length :=
      FixedFrames.frame_size_le hfdec _ (extract_slot hlen j)
    obtain ⟨v₂, T₂, l, hr, hy, hno, fields⟩ := NormalizeFields.run 5 raw.length atPort hb S1 v₁
      (fun k => keep.2.2.2 k) hslot keep.2.2.1
    obtain ⟨M₂, hr', hrAgree, hrFrame⟩ := runLe_embed nLabel nOK hr hn
    have normAgree (k : NormalizeFields.K 5) : M₂ (.norm k) = T₂ k := by
      simpa [nEmb] using hrAgree k
    have hfirst : RunLe prog (5 * (raw.length + 1)+1) ⟨some start, v, init row raw⟩
        ⟨some (nLabel (NormalizeFields.entry 5 0)), v₁, M₁⟩ := by
      simpa only [hfdec, Option.isSome_some, ite_true, fLabel,
        show nLabel (NormalizeFields.entry 5 0) = .norm (NormalizeFields.entry 5 0) from rfl]
        using hf'
    have hrow₁ : M₂ .row = row := (hrFrame .row (fun k h => by cases h)).trans keep.1
    have hrev₁ (s : RawBlockInterchange.Seg) : M₂ (.rev s) = [] :=
      (hrFrame (.rev s) (fun k h => by cases h)).trans (keep.2.1 s)
    by_cases hAll : allDecoded fs
    · have hall : NormalizeFields.AllParsed atPort 0 := fun j _ => hAll j
      have hl : l = .yes := hy.mpr hall
      have hsOut := fields hall
      let parts := rowBits fs
      have hparts (s : RawBlockInterchange.Seg) : M₂ (.norm (.output (port s))) = parts s :=
        (normAgree (.output (port s))).trans
          ((hsOut.2 (port s)).2 _ (decoded_row_norm hAll (port s)))
      have he : Agree mEmb (RawBlockInterchange.init row parts) M₂ := by
        intro k
        cases k with
        | row => simpa [mEmb, mKey, RawBlockInterchange.init, RawBlockInterchange.layout]
          using hrow₁
        | field s =>
          simpa [mEmb, mKey, RawBlockInterchange.init, RawBlockInterchange.layout] using hparts s
        | rev s =>
          simpa [mEmb, mKey, RawBlockInterchange.init, RawBlockInterchange.layout,
            RawBlockInterchange.emptyParts] using hrev₁ s
      obtain ⟨v₃, T₃, hM, post⟩ := RawBlockInterchange.run row parts v₂
      obtain ⟨M₃, hM', hMA, hMF⟩ := runLe_embed mLabel mOK hM he
      have hsecond : RunLe prog (5 * (11 * raw.length + 2))
          ⟨some (nLabel (NormalizeFields.entry 5 0)), v₁, M₁⟩
          ⟨some (.move .start), v₂, M₂⟩ := by simpa [hl, nLabel] using hr'
      have hm : RawBlockInterchange.localSize row parts ≤ row.length + 15 * raw.length := by
        have hk (s : RawBlockInterchange.Seg) : (parts s).length ≤ 3 * raw.length :=
          (decoded_list_nat_encode_length_le (decoded_row_norm hAll (port s))).trans
            (Nat.mul_le_mul_left _ (hb (port s)))
        have hp := hk .p; have hx := hk .x; have hmid := hk .m; have hy' := hk .y; have ht := hk .t
        unfold RawBlockInterchange.localSize
        omega
      have htotal : (5 * (raw.length + 1)+1 + 5 * (11 * raw.length + 2)) +
          (15 * RawBlockInterchange.localSize row parts + 12)
            ≤ 15 * row.length + 400 * raw.length + 30 := by omega
      by_cases hc : row = RawBlockInterchange.before parts ∧ parts .x ≠ [] ∧ parts .y ≠ []
      · have hnext : applyMove row raw = some (RawBlockInterchange.after parts) := by
          unfold applyMove
          rw [hfdec]
          change (if allDecoded fs ∧ row = RawBlockInterchange.before parts ∧
            parts .x ≠ [] ∧ parts .y ≠ [] then some (RawBlockInterchange.after parts) else none) = _
          exact ite_eq_left ⟨hAll, hc⟩
        have hT₃ := post hc
        refine ⟨v₃, M₃, ?_, ?_⟩
        · rw [ite_eq_left hc] at hM'
          simpa only [hnext, Option.isSome_some, ite_true, mLabel] using
            ((hfirst.trans hsecond).trans hM').mono htotal
        · intro t ht
          have hEq : RawBlockInterchange.after parts = t := Option.some.inj (hnext.symm.trans ht)
          funext k
          cases k with
          | raw =>
            rw [hMF .raw (fun a h => by cases a <;> cases h),
              hrFrame .raw (fun a h => by cases h)]
            exact fEmpty
          | parseWork =>
            rw [hMF .parseWork (fun a h => by cases a <;> cases h),
              hrFrame .parseWork (fun a h => by cases h)]
            exact wEmpty
          | row =>
            have hh := hMA .row
            simpa [hT₃, hEq, mEmb, mKey, RawBlockInterchange.init, RawBlockInterchange.layout,
              init] using hh
          | rev s =>
            have hh := hMA (.rev s)
            simpa [hT₃, mEmb, mKey, RawBlockInterchange.init, RawBlockInterchange.layout,
              RawBlockInterchange.emptyParts, init] using hh
          | norm k =>
            cases k with
            | input j =>
              rw [hMF _ (fun a h => by cases a <;> cases h)]
              exact (normAgree (.input j)).trans (hsOut.2 j).1
            | aux a =>
              rw [hMF _ (fun q h => by cases q <;> cases h)]
              exact (normAgree (.aux a)).trans (hsOut.1 a)
            | output j =>
              have hp : ∃ s, port s = j := by
                fin_cases j <;> first
                  | exact ⟨.p, rfl⟩ | exact ⟨.x, rfl⟩ | exact ⟨.m, rfl⟩
                  | exact ⟨.y, rfl⟩ | exact ⟨.t, rfl⟩
              obtain ⟨s, rfl⟩ := hp
              have hh := hMA (.field s)
              simpa [hT₃, mEmb, mKey, RawBlockInterchange.init, RawBlockInterchange.layout,
                RawBlockInterchange.emptyParts, init] using hh
      · have hnext : applyMove row raw = none := by
          unfold applyMove
          rw [hfdec]
          change (if allDecoded fs ∧ row = RawBlockInterchange.before parts ∧
            parts .x ≠ [] ∧ parts .y ≠ [] then some (RawBlockInterchange.after parts) else none) = _
          exact ite_eq_right (fun h => hc h.2)
        refine ⟨v₃, M₃, ?_, ?_⟩
        · rw [ite_eq_right hc] at hM'
          simpa only [hnext, Option.isSome_none, Bool.false_eq_true, ite_false, mLabel] using
            ((hfirst.trans hsecond).trans hM').mono htotal
        · intro t h; simp [hnext] at h
    · have hbad : ¬ NormalizeFields.AllParsed atPort 0 := fun h => hAll (fun j
      => h j (Nat.zero_le _))
      have hl : l = .no := hno.mpr hbad
      have hnext : applyMove row raw = none := by simp [applyMove, hfdec, hAll]
      have ht' : RunLe prog (5 * (11 * raw.length + 2))
          ⟨some (nLabel (NormalizeFields.entry 5 0)), v₁, M₁⟩
          ⟨some .no, v₂, M₂⟩ := by simpa [hl, nLabel] using hr'
      refine ⟨v₂, M₂, ?_, ?_⟩
      · simpa [hnext] using (hfirst.trans ht').mono (by omega :
          5 * (raw.length + 1) + 1 + 5 * (11 * raw.length + 2) ≤
            15 * row.length + 400 * raw.length + 30)
      · intro t h; simp [hnext] at h

lemma applyMove_length {row raw out : Bits} (h : applyMove row raw = some out) :
    out.length = row.length := by
  obtain ⟨fs, _, hh⟩ := Option.bind_eq_some_iff.mp h
  split at hh
  · rename_i hc
    obtain rfl := Option.some.inj hh
    rw [hc.2.1]
    simp only [RawBlockInterchange.after, RawBlockInterchange.before, List.length_append]
    omega
  · cases hh

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.MoveRecord

end
