/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Internal.Raw
import Mathlib.Tactic.Linarith

/-! # Polynomial time for the binary forest -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Construction.Raw

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.DenseSAT
open Construction.Tree

abbrev Word := List ℕ
abbrev Grove := List Word
abbrev Bell := Word × Word

def rep (t : Tree) := code t 0

def grove (ts : List Tree) := ts.map rep

def zeros (n : ℕ) := List.replicate n (0 : ℕ)

def bell (q : Tree) : Bell := (rep q, zeros (budget q))

@[simp] theorem rep_len (t : Tree) : (rep t).length = t.wt := code_length _ _

@[simp] theorem zeros_len (n : ℕ) : (zeros n).length = n := by simp [zeros]

@[simp] theorem zeros_succ (n : ℕ) : zeros (n + 1) = 0 :: zeros n := List.replicate_succ

theorem zeros_add (m n : ℕ) : zeros (m + n) = zeros m ++ zeros n := List.replicate_add m n _

@[simp] theorem zeros_bits (n : ℕ) : bits (zeros n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [zeros_succ, bits_cons, bits_nat, Nat.size_zero, ih]; omega

def tag (k : ℕ) : Word → Word
  | [] => []
  | _ :: l => k :: l

def join (a b : Word) := 0 :: (a ++ tag a.length b)

def ringBell (a : Word) (b : Bell) : Bell :=
  let c := join a b.1
  (c, zeros c.length ++ b.2)

theorem tag_rep (t : Tree) (k : ℕ) : tag k (rep t) = code t k := by cases t <;> rfl

@[simp] theorem rep_fork (a b : Tree) : rep (fork a b) = join (rep a) (rep b) := by
  simp only [join, tag_rep, rep_len]; rfl

theorem bell_fork (a b : Tree) : bell (fork a b) = ringBell (rep a) (bell b) := by
  unfold ringBell bell
  rw [budget_fork, zeros_add]
  simp only [← rep_fork, rep_len]

@[simp] theorem rep_delay (a : ℕ) (t : Tree) : rep (delay a t) = zeros a ++ rep t := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [delay, zeros_succ, List.cons_append, ← ih]
    rfl

@[simp] theorem rep_path (a : ℕ) : rep (path a) = zeros a := by
  rw [path, rep_delay, show rep nil = [] by rfl, List.append_nil]

@[simp] theorem tag_len (k : ℕ) (a : Word) : (tag k a).length = a.length := by cases a <;> rfl

@[simp] theorem join_len (a b : Word) : (join a b).length = a.length + b.length + 1 := by
  simp [join]

theorem join_bits (a b : Word) : bits (join a b) ≤ bits a + bits b + 2 * a.length + 1 := by
  have hn : a.length.size ≤ a.length := Nat.size_le.mpr Nat.lt_two_pow_self
  cases b <;> simp only [join, tag, bits_append, bits_cons, bits_nat, Nat.size_zero, bits_nil] <;>
    omega

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

theorem pzero {l : α → List β} (h : PolyRaw l) : PolyRaw (fun a => zeros (l a).length) :=
  repeats h _

theorem ptag {k : α → ℕ} {l : α → Word} (hk : PolyRaw k) (hl : PolyRaw l) :
    PolyRaw (fun a => tag (k a) (l a)) := by
  have ht : PolyRaw (fun l : Word => l.tail) := by
    refine ⟨FrameLoop.afterFrame, FrameLoop.polyAfterFrame, ?_⟩
    intro w
    cases w with
    | nil => rfl
    | cons x xs => simp only [PolyRaw.encode_cons, FrameLoop.afterFrame_delimit, List.tail_cons]
  refine (branch (hl.comp PolyRaw.length) (PolyRaw.const 0) PolyRaw.nil
    (hk.cons (hl.comp ht))).congr ?_
  intro a; cases l a <;> simp [tag]

theorem pjoin {a b : α → Word} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => join (a x) (b x)) :=
  (PolyRaw.const 0).cons (ha.append (ptag (ha.comp PolyRaw.length) hb))

theorem pbell {a : α → Word} {b : α → Bell} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => ringBell (a x) (b x)) := by
  have h := pjoin ha (hb.comp PolyRaw.fst)
  exact h.pair ((pzero h).append (hb.comp PolyRaw.snd))

theorem poly_chime : PolyRaw (fun p : Bell × Grove => p.2.foldl (fun b a => ringBell a b) p.1) := by
  refine fold (f := fun x => ringBell x.2 x.1) (pbell PolyRaw.snd PolyRaw.fst)
    (fun b => b.1.length) (fun ⟨a, b⟩ => ?_) ?_
  · simp only [bits_pair]; have := len_le a; omega
  · rintro ⟨b, c⟩ a
    have := join_bits a b
    have := len_le a
    simp only [ringBell, join_len, bits_pair, bits_append, zeros_bits]; omega

theorem poly_joinFold : PolyRaw (fun p : Word × Grove => p.2.foldl (fun b a => join a b) p.1) := by
  refine fold (f := fun x => join x.2 x.1) (pjoin PolyRaw.snd PolyRaw.fst)
    (fun _ => 0) (by simp) ?_
  intro a b; have := join_bits b a; have := len_le b; dsimp only; omega

def enum (n : ℕ) := (List.range n).map zeros

def enumStep (p : (Word × Grove) × β) := (0 :: p.1.1, p.1.2 ++ [p.1.1])

theorem pEnum {l : α → List β} (h : PolyRaw l) : PolyRaw (fun x => enum (l x).length) := by
  have hs : PolyRaw (enumStep (β := β)) := by
    have a : PolyRaw (fun p : (Word × Grove) × β => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
    exact ((PolyRaw.const 0).cons a).pair ((PolyRaw.fst.comp PolyRaw.snd).append a.singleton)
  have hfold := fold hs (fun x => bits x.1)
    (by rintro ⟨a, b⟩; have := len_le a; simp only [bits_pair]; omega)
    (by rintro ⟨a, b⟩ d; simp only [enumStep, bits_pair, bits_cons, bits_nat, Nat.size_zero,
      bits_append, bits_nil]; omega)
  have he (bs : List β) : bs.foldl (fun s b => enumStep (s, b)) ([], []) =
      (zeros bs.length, enum bs.length) := by
    induction bs using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs x ih =>
      rw [List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton, zeros_succ, enumStep, enum, List.range_succ, List.map_append]
      rfl
  exact (((PolyRaw.const ([], [])).pair h).comp hfold |>.comp PolyRaw.snd).congr
    fun x => congrArg Prod.snd (he (l x))

theorem enum_step (n : ℕ) : enum (n + 1) = enum n ++ [zeros n] := by
  simp [enum, List.range_succ]

/-! ### The successive clocks -/

def lowRep (a : Word) := (List.replicate a.length (rep leaf)).foldl
  (fun b x => ringBell x b) (bell leaf)

theorem lowRep_eq (n : ℕ) : lowRep (zeros n) = bell (low n) := by
  unfold lowRep
  rw [zeros_len]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', List.foldl_append, ih, low, bell_fork]; rfl

theorem poly_low : PolyRaw lowRep :=
  ((PolyRaw.const (bell leaf)).pair (repeats PolyRaw.id _)).comp poly_chime

def trig (k : Word) (b : Bool) :=
  join (join (0 :: k) (if b then 0 :: k else k)) (if b then [] else rep leaf)

theorem trig_eq (k : ℕ) (b : Bool) : trig (zeros k) b = rep (trigger k b) := by
  cases b <;> simp [trig, trigger, marker, show rep nil = [] by rfl]

theorem ptrig {k : α → Word} {b : α → Bool} (hk : PolyRaw k) (hb : PolyRaw b) :
    PolyRaw (fun a => trig (k a) (b a)) := by
  have s := (PolyRaw.const 0).cons hk
  exact pjoin (pjoin s (hb.ite s hk)) (hb.ite PolyRaw.nil (PolyRaw.const _))

def topRep (m k : Word) := ((enum k.length).map (fun i => m ++ trig i true)).foldl
  (fun b x => ringBell x b) (lowRep (0 :: 0 :: m))

theorem topRep_eq (m k : ℕ) : topRep (zeros m) (zeros k) = bell (top m k) := by
  unfold topRep; rw [zeros_len]
  induction k with
  | zero => exact lowRep_eq (m + 2)
  | succ k ih =>
    rw [enum_step, List.map_append, List.foldl_append, ih, top, bell_fork, rep_delay, ← trig_eq]
    rfl

theorem ptop {m k : α → Word} (hm : PolyRaw m) (hk : PolyRaw k) :
    PolyRaw (fun a => topRep (m a) (k a)) := by
  have h := map (pEnum hk) (g := fun a i => m a ++ trig i true)
    ((PolyRaw.fst.comp hm).append (ptrig PolyRaw.snd (PolyRaw.const _)))
  have h₀ := (PolyRaw.const 0).cons ((PolyRaw.const 0).cons hm)
  exact ((h₀.comp poly_low).pair h).comp poly_chime

def mainRep (m n : Word) := (List.replicate n.length (rep leaf)).foldl
  (fun b x => ringBell x b) (topRep m m)

theorem mainRep_eq (m n : ℕ) : mainRep (zeros m) (zeros n) = bell (mainClock m n) := by
  unfold mainRep; rw [zeros_len]
  induction n with
  | zero => exact topRep_eq m m
  | succ n ih => rw [List.replicate_succ', List.foldl_append, ih, mainClock, bell_fork]; rfl

theorem pmain {m n : α → Word} (hm : PolyRaw m) (hn : PolyRaw n) :
    PolyRaw (fun a => mainRep (m a) (n a)) :=
  ((ptop hm hm).pair (repeats hn _)).comp poly_chime

/-! ### Clause arms and delayed literals -/

def readSlot (c : Line) (i : Word) (b : Bool) :=
  let x := c[i.length]?.getD (false, false)
  x.1 && (x.2 == b)

def armRep (m i : Word) (b : Bool) (cs : Form) :=
  (((cs.reverse.zip (enum cs.length)).map fun x => m ++ trig x.2 (readSlot x.1 i b))).foldl
    (fun t x => join x t) (join (0 :: m) (0 :: m))

omit [BitstringEncoding α] in
theorem zip_snoc {γ : Type} (a : List α) (b : List γ) (x : α) (y : γ)
    (h : a.length = b.length) : (a ++ [x]).zip (b ++ [y]) = a.zip b ++ [(x, y)] := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons c cs ih => cases b <;> simp_all

theorem armRep_eq (m i : ℕ) (b : Bool) (cs : CNF) :
    armRep (zeros m) (zeros i) b (form cs) = rep (arms m i b cs) := by
  unfold armRep
  induction cs with
  | nil => simp [form, enum, arms]
  | cons c cs ih =>
    have he : form (c :: cs) = c.map slot :: form cs := rfl
    rw [he, List.length_cons, List.reverse_cons, enum_step, zip_snoc _ _ _ _ (by simp [enum]),
      List.map_append, List.foldl_append, ih, List.map_singleton, List.foldl_cons, List.foldl_nil]
    have hl : (form cs).length = cs.length := by simp [form]
    simp only [readSlot, zeros_len, occ_eq, hl, trig_eq, arms, rep_fork, rep_delay]

theorem parm {m i : α → Word} {cs : α → Form} (hm : PolyRaw m) (hi : PolyRaw i)
    (hc : PolyRaw cs) (b : Bool) : PolyRaw (fun a => armRep (m a) (i a) b (cs a)) := by
  have hl := ((hc.comp rev).pair (pEnum hc)).comp PolyRaw.zip
  have ht : PolyRaw (fun p : α × Line × Word => readSlot p.2.1 (i p.1) b) :=
    (PolyRaw.snd_fst.pair (((PolyRaw.fst.comp hi).comp PolyRaw.length).pair
      (PolyRaw.const b))).comp poly_occ
  have hw := map hl (g := fun a x => m a ++ trig x.2 (readSlot x.1 (i a) b))
    ((PolyRaw.fst.comp hm).append (ptrig PolyRaw.snd_snd ht))
  have h := (PolyRaw.const 0).cons hm
  exact ((pjoin h h).pair hw).comp poly_joinFold

def litRep (cs : Form) (i : Word) (b : Bool) :=
  join (i ++ armRep (zeros cs.length) i b cs) (0 :: 0 :: 0 :: i)

theorem litRep_eq (cs : CNF) (i : ℕ) (b : Bool) :
    litRep (form cs) (zeros i) b = rep (literal cs i b) := by
  rw [litRep, show (form cs).length = cs.length by simp [form], armRep_eq]
  simp [literal]

theorem plit {i : α → Word} {cs : α → Form} (hc : PolyRaw cs) (hi : PolyRaw i) (b : Bool) :
    PolyRaw (fun x => litRep (cs x) (i x) b) := by
  have z : PolyRaw (fun _ : α => (0 : ℕ)) := PolyRaw.const _
  exact pjoin (hi.append (parm (pzero hc) hi hc b)) (z.cons (z.cons (z.cons hi)))

def raise (a b : Grove) : Grove := b ++ a.map (fun w => 0 :: w)

theorem bits_raise (a b : Grove) : bits (raise a b) = bits a + bits b + 2 * a.length := by
  have he : bits (a.map (fun w => 0 :: w)) = bits a + 2 * a.length := by
    induction a with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, bits_cons, bits_nat, Nat.size_zero, ih,
        List.length_cons]; omega
  rw [raise, bits_append, he]; omega

theorem poly_raise : PolyRaw (fun p : Grove × List Grove => p.2.foldl raise p.1) := by
  have h : PolyRaw (fun x : Grove × Grove => raise x.1 x.2) :=
    PolyRaw.snd.append (map PolyRaw.fst (g := fun _ w => 0 :: w)
      ((PolyRaw.const 0).cons PolyRaw.snd))
  refine fold h List.length len_le ?_
  intro a b; dsimp only; rw [bits_raise]
  have hl : (raise a b).length = b.length + a.length := by simp [raise]
  have := len_le b; omega

theorem raise_grove (ts ys : List Tree) :
    raise (grove ts) (grove ys) = grove (ys ++ ts.map (fork nil)) := by
  simp only [raise, grove, List.map_append, List.map_map]
  rfl

def startDum (m : Word) : Grove :=
  [(lowRep (0 :: 0 :: m)).1, 0 :: (lowRep (0 :: m)).1, 0 :: 0 :: 0 :: m]

def dumRep (m k : Word) := ((enum k.length).map (fun a => [(topRep m (0 :: a)).1])).foldl
  raise (startDum m)

theorem dumRep_eq (m k : ℕ) : dumRep (zeros m) (zeros k) = grove (dummies m k) := by
  unfold dumRep
  rw [zeros_len]
  induction k with
  | zero =>
    change startDum (zeros m) = _
    rw [startDum, ← zeros_succ, ← zeros_succ, lowRep_eq, lowRep_eq]
    simp only [dummies, addSlot, grove, List.map_cons, List.map_nil, bell]
    change _ = [_, 0 :: rep (low (m + 1)), 0 :: 0 :: rep (path (m + 1))]
    rw [rep_path, zeros_succ]
  | succ k ih =>
    rw [enum_step, List.map_append, List.foldl_append, ih, List.map_singleton, List.foldl_cons,
      List.foldl_nil, ← zeros_succ, topRep_eq, dummies]
    exact raise_grove _ [top m (k + 1)]

theorem pdum {m k : α → Word} (hm : PolyRaw m) (hk : PolyRaw k) :
    PolyRaw (fun a => dumRep (m a) (k a)) := by
  have z : PolyRaw (fun _ : α => (0 : ℕ)) := PolyRaw.const _
  have h₁ := z.cons hm
  have h₂ := z.cons h₁
  have h₀ : PolyRaw (fun a => startDum (m a)) :=
    ((h₂.comp poly_low).comp PolyRaw.fst).cons
      ((z.cons ((h₁.comp poly_low).comp PolyRaw.fst)).cons (z.cons h₂).singleton)
  have hl := map (pEnum hk) (g := fun a i => [(topRep (m a) (0 :: i)).1])
    (((ptop (PolyRaw.fst.comp hm) ((PolyRaw.const 0).cons PolyRaw.snd)).comp PolyRaw.fst).singleton)
  exact (h₀.pair hl).comp poly_raise

def forestRep (cs : Form) (n : Word) :=
  ((enum n.length).map (fun i => [litRep cs i true, litRep cs i false])).foldl
    raise (dumRep (zeros cs.length) (zeros cs.length))

theorem forestRep_eq (cs : CNF) (n : ℕ) : forestRep (form cs) (zeros n) = grove (forest cs n) := by
  unfold forestRep
  rw [zeros_len, show (form cs).length = cs.length by simp [form]]
  induction n with
  | zero => exact dumRep_eq cs.length cs.length
  | succ n ih =>
    rw [enum_step, List.map_append, List.foldl_append, ih, List.map_singleton, List.foldl_cons,
      List.foldl_nil, litRep_eq, litRep_eq, forest]
    exact raise_grove _ [literal cs n true, literal cs n false]

theorem pforest {cs : α → Form} {n : α → Word} (hc : PolyRaw cs) (hn : PolyRaw n) :
    PolyRaw (fun a => forestRep (cs a) (n a)) := by
  have h := map (pEnum hn) (g := fun a i => [litRep (cs a) i true, litRep (cs a) i false])
    ((plit (PolyRaw.fst.comp hc) PolyRaw.snd true).cons
      (plit (PolyRaw.fst.comp hc) PolyRaw.snd false).singleton)
  exact ((pdum (pzero hc) (pzero hc)).pair h).comp poly_raise

end MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Construction.Raw
