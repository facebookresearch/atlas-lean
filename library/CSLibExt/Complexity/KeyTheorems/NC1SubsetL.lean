/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Machines.Turing.MultiTape.TimeFromSpace
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Data.Set.Finite.List

/-!
# NC^1 is contained in L

`nc1_subset_logspace`: the decision problems of $\mathsf{NC}^1$ are decidable in deterministic
logarithmic space.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.NC1SubsetL

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open _root_.Turing Relation

/-! ### Stack machines with a two-way input head -/

section StackMachine

private inductive Op (Γ : Type)
  | keep
  | pop
  | push (g : Γ)

private def Op.run {Γ : Type} : Op Γ → List Γ → List Γ
  | .keep, l => l
  | .pop, l => l.tail
  | .push g, l => g :: l

-- A machine move: an input head move, one operation per stack, and the next state or the answer.
private structure Move (Q I Γ : Type) where
  head : SignType := 0
  ops : I → Op Γ := fun _ => .keep
  next : Q ⊕ Bool

private structure Conf (Q I Γ : Type) (x : List Bool) where
  state : Q
  pos : Fin (x.length + 2)
  stk : I → List Γ

private def look (x : List Bool) : ℕ → Option Bool
  | 0 => none
  | p + 1 => x[p]?

private theorem look_eq {k : ℕ} {S : Type} {x : List Bool} (c : Cfg k Bool S x) :
    c.inputSymbol = look x c.inputPos.val := by
  obtain ⟨_, ⟨p, hp⟩, _, _, _⟩ := c
  cases p with
  | zero => rfl
  | succ p =>
    by_cases h : p < x.length
    · rw [inputSymbolInner p (Nat.add_comm _ _) h]
      simp [look, h]
    · rw [inputSymbol_eq_none_of_boundary (.inr (by simp; omega))]
      simp [look, Nat.le_of_not_lt h]

variable {Q I Γ : Type} (δ : Q → Option Bool → (I → Option Γ) → Move Q I Γ)

private abbrev Conf.move {x : List Bool} (c : Conf Q I Γ x) : Move Q I Γ :=
  δ c.state (look x c.pos) fun i => (c.stk i).head?

-- A step from a configuration whose stacks have height at most `H`.
private def Step (H : ℕ) {x : List Bool} (c c' : Conf Q I Γ x) : Prop :=
  (∀ i, (c.stk i).length ≤ H) ∧ (c.move δ).next = .inl c'.state ∧
    c'.pos = moveInputPos c.pos (c.move δ).head ∧ ∀ i, c'.stk i = ((c.move δ).ops i).run (c.stk i)

private abbrev TState (Q I Γ : Type) := Q ⊕ ((Q ⊕ Bool) × (I → Option Γ))

private abbrev width (I Γ : Type) [Fintype I] [Fintype Γ] := Fintype.card (I × Γ)

private noncomputable def idx [Fintype I] [Fintype Γ] : Fin (width I Γ) ≃ I × Γ :=
  (Fintype.equivFin _).symm

-- Each stack is kept on one Boolean tape per symbol of its alphabet.
open scoped Classical in
private noncomputable def mark (a : Option Γ) (g : Γ) : Option Bool :=
  if a = some g then some true else none

open scoped Classical in
private noncomputable def readTop (w : Γ → Option Bool) : Option Γ :=
  if h : ∃ g, w g = some true then some h.choose else none

private theorem readTop_mark (a : Option Γ) : readTop (mark a) = a := by
  unfold readTop
  split_ifs with h
  · have := h.choose_spec
    unfold mark at this
    split_ifs at this with ha
    exact ha.symm
  · cases a with
    | none => rfl
    | some g => exact (h ⟨g, by simp [mark]⟩).elim

-- A stack ends at cell `-1`, with its top under the head.
private def stackTape (l : List Γ) (z : ℤ) : Option Γ := tapeOfList l (z + l.length)

private theorem stackTape_top (l : List Γ) : stackTape l (-(l.length : ℤ)) = l.head? := by
  rw [stackTape, neg_add_cancel, tapeOfList_zero]

private theorem tapeOfList_cons (g : Γ) (l : List Γ) (z : ℤ) (hz : z ≠ 0) :
    tapeOfList (g :: l) z = tapeOfList l (z - 1) := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [(tapeOfList_eq_none_iff _ _).mpr (.inl h),
      (tapeOfList_eq_none_iff _ _).mpr (.inl (by omega))]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = (n + 1 : ℕ) := ⟨(z - 1).toNat, by omega⟩
    rw [tapeOfList_ofNat, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℕ) by omega, tapeOfList_ofNat]
    rfl

private theorem stackTape_cons (g : Γ) (l : List Γ) :
    stackTape (g :: l) = Function.update (stackTape l) (-(l.length : ℤ) - 1) (some g) := by
  funext z
  by_cases hz : z = -(l.length : ℤ) - 1
  · subst hz
    simp [stackTape, tapeOfList_zero]
  · rw [Function.update_of_ne hz, stackTape, stackTape, tapeOfList_cons _ _ _ (by simp; omega)]
    congr 1
    simp only [List.length_cons]
    omega

private theorem stackTape_tail (g : Γ) (l : List Γ) :
    Function.update (stackTape (g :: l)) (-((g :: l).length : ℤ)) none = stackTape l := by
  have h : -((g :: l).length : ℤ) = -(l.length : ℤ) - 1 := by simp; omega
  rw [stackTape_cons, h, Function.update_idem]
  funext z
  by_cases hz : z = -(l.length : ℤ) - 1
  · subst hz
    rw [Function.update_self, stackTape, (tapeOfList_eq_none_iff _ _).mpr (.inl (by omega))]
  · rw [Function.update_of_ne hz]

variable [Fintype I] [Fintype Γ]

private noncomputable def act (write : I → Option (Option Γ)) (dir : I → SignType)
    (head : SignType) (out : Option Bool) (s : Option (TState Q I Γ)) :
    Action (width I Γ) Bool (TState Q I Γ) :=
  ⟨head, fun t => ((write (idx t).1).map fun a => mark a (idx t).2, dir (idx t).1), out, s⟩

private noncomputable def cfgOf {x : List Bool} (s : Option (TState Q I Γ))
    (p : Fin (x.length + 2)) (f : I → ℤ → Option Γ) (h : I → ℤ) (o : List Bool) :
    Cfg (width I Γ) Bool (TState Q I Γ) x :=
  ⟨s, p, fun t z => mark (f (idx t).1 z) (idx t).2, fun t => h (idx t).1, o⟩

private theorem act_apply {x : List Bool} (write : I → Option (Option Γ)) (dir : I → SignType)
    (head : SignType) (out : Option Bool) (s s' : Option (TState Q I Γ))
    (p : Fin (x.length + 2)) (f : I → ℤ → Option Γ) (h : I → ℤ) (o : List Bool) :
    (act write dir head out s').apply (cfgOf s p f h o) =
      cfgOf s' (moveInputPos p head)
        (fun i => (write i).elim (f i) fun a => Function.update (f i) (h i) a)
        (fun i => h i + (dir i : ℤ)) (o ++ out.toList) := by
  refine Cfg.ext rfl rfl ?_ rfl rfl
  funext t z
  simp only [Action.apply, act, cfgOf]
  cases write (idx t).1 with
  | none => rfl
  | some a =>
    simp only [Option.map_some, Option.elim_some, Function.update_apply]
    split_ifs <;> rfl

private theorem read_cfgOf {x : List Bool} (s : Option (TState Q I Γ))
    (p : Fin (x.length + 2)) (f : I → ℤ → Option Γ) (h : I → ℤ) (o : List Bool) (i : I) :
    readTop (fun g => (cfgOf s p f h o).workTapeSymbols (idx.symm (i, g))) = f i (h i) := by
  simp only [Cfg.workTapeSymbols, cfgOf, Equiv.apply_symm_apply]
  exact readTop_mark _

-- The first of two tape steps per move pops and makes room, the second one writes.
private noncomputable def tapeTr : TState Q I Γ → Option Bool →
    (Fin (width I Γ) → Option Bool) → Action (width I Γ) Bool (TState Q I Γ)
  | .inl q, s, w =>
    let top i := readTop fun g => w (idx.symm (i, g))
    let m := δ q s top
    act (fun i => match m.ops i with
        | .pop => (top i).map fun _ => none
        | _ => none)
      (fun i => match m.ops i with
        | .keep => 0
        | .pop => (top i).elim 0 fun _ => 1
        | .push _ => -1)
      m.head none
      (some (.inr (m.next, fun i => match m.ops i with
        | .push g => some g
        | _ => none)))
  | .inr (n, u), _, _ =>
    act (fun i => (u i).map some) (fun _ => 0) 0 (n.elim (fun _ => none) some)
      (n.elim (fun q => some (.inl q)) fun _ => none)

private noncomputable def machine (q₀ : Q) : MultiTapeTM (width I Γ) Bool (TState Q I Γ) :=
  MultiTapeTM.ofTr (.inl q₀) (tapeTr δ)

private noncomputable def enc {x : List Bool} (s : Option (TState Q I Γ))
    (p : Fin (x.length + 2)) (σ : I → List Γ) (o : List Bool) :
    Cfg (width I Γ) Bool (TState Q I Γ) x :=
  cfgOf s p (fun i => stackTape (σ i)) (fun i => -((σ i).length : ℤ)) o

variable {x : List Bool}

-- Runs whose work heads stay in the cells `-(H + 1), …, 0`.
private def TReach (tm : MultiTapeTM (width I Γ) Bool (TState Q I Γ)) (H : ℕ)
    (c c' : Cfg (width I Γ) Bool (TState Q I Γ) x) : Prop :=
  ∃ p : tm.RunPath x, p.head = c ∧ p.last = c' ∧
    ∀ d ∈ p, ∀ t, d.workTapePos t ∈ Finset.Icc (-(H + 1 : ℤ)) 0

private theorem TReach.trans {tm : MultiTapeTM (width I Γ) Bool (TState Q I Γ)} {H : ℕ}
    {a b c : Cfg (width I Γ) Bool (TState Q I Γ) x} (h : TReach tm H a b) (h' : TReach tm H b c) :
    TReach tm H a c := by
  obtain ⟨p, rfl, rfl, hp⟩ := h
  obtain ⟨q, hq, rfl, hq'⟩ := h'
  exact ⟨p.smash q hq.symm, by simp, by simp, fun d hd =>
    (RelSeries.mem_or_mem_of_mem_smash hd).elim (hp d) (hq' d)⟩

private theorem TReach.step {tm : MultiTapeTM (width I Γ) Bool (TState Q I Γ)} {H : ℕ}
    {a : Cfg (width I Γ) Bool (TState Q I Γ) x}
    (h : ∀ t, a.workTapePos t ∈ Finset.Icc (-(H + 1 : ℤ)) 0)
    (h' : ∀ t, (tm.step a).workTapePos t ∈ Finset.Icc (-(H + 1 : ℤ)) 0) :
    TReach tm H a (tm.step a) := by
  refine ⟨(RelSeries.singleton _ a).snoc (tm.step a) (MultiTapeTM.step_iff.mpr rfl), by simp,
    by simp, fun d hd => ?_⟩
  rcases RelSeries.mem_snoc.mp hd with hd | rfl
  · obtain ⟨_, rfl⟩ := hd
    exact h
  · exact h'

private theorem two_steps (q₀ : Q) {H : ℕ} (c : Conf Q I Γ x)
    (hc : ∀ i, (c.stk i).length ≤ H) (o : List Bool) :
    TReach (machine δ q₀) H (enc (some (.inl c.state)) c.pos c.stk o)
      (enc ((c.move δ).next.elim (fun q => some (.inl q)) fun _ => none)
        (moveInputPos c.pos (c.move δ).head) (fun i => ((c.move δ).ops i).run (c.stk i))
        (o ++ ((c.move δ).next.elim (fun _ => none) some).toList)) := by
  set m := c.move δ with hm
  let a := enc (some (.inl c.state)) c.pos c.stk o
  let f i := match m.ops i with
    | .pop => stackTape (c.stk i).tail
    | _ => stackTape (c.stk i)
  let h i : ℤ := match m.ops i with
    | .keep => -((c.stk i).length : ℤ)
    | .pop => -((c.stk i).tail.length : ℤ)
    | .push _ => -((c.stk i).length : ℤ) - 1
  let u i := match m.ops i with
    | .push g => some g
    | _ => none
  let b := cfgOf (x := x) (some (.inr (m.next, u))) (moveInputPos c.pos m.head) f h o
  have hab : (machine δ q₀).step a = b := by
    have hs : a.state = some (.inl c.state) := rfl
    rw [machine, MultiTapeTM.step_of_state hs, MultiTapeTM.tr_ofTr, look_eq]
    have htop : (fun i => readTop fun g => a.workTapeSymbols (idx.symm (i, g))) =
        fun i => (c.stk i).head? := by
      funext i
      exact (read_cfgOf _ _ _ _ _ i).trans (stackTape_top _)
    simp only [tapeTr]
    rw [htop]
    change (act _ _ m.head none (some (.inr (m.next, u)))).apply (cfgOf _ _ _ _ _) = _
    rw [act_apply]
    simp only [b, Option.toList_none, List.append_nil]
    congr 1
    · funext i
      simp only [congrFun htop i, f]
      change Option.elim (match m.ops i with | .pop => _ | _ => _) _ _ = _
      cases m.ops i with
      | keep => rfl
      | push g => rfl
      | pop =>
        cases hl : c.stk i with
        | nil => rfl
        | cons g l => simpa using stackTape_tail g l
    · funext i
      simp only [congrFun htop i, h]
      change _ + SignType.cast (match m.ops i with | .keep => _ | .pop => _ | .push _ => _) = _
      cases m.ops i with
      | keep => simp
      | push g => simp [sub_eq_add_neg]
      | pop =>
        cases hl : c.stk i with
        | nil => simp
        | cons g l => simp
  have hbc : (machine δ q₀).step b = enc (m.next.elim (fun q => some (.inl q)) fun _ => none)
      (moveInputPos c.pos m.head) (fun i => (m.ops i).run (c.stk i))
      (o ++ (m.next.elim (fun _ => none) some).toList) := by
    have hs : b.state = some (.inr (m.next, u)) := rfl
    rw [machine, MultiTapeTM.step_of_state hs, MultiTapeTM.tr_ofTr]
    simp only [tapeTr]
    rw [act_apply, moveInputPos_zero, enc]
    congr 1
    · funext i
      simp only [u, f, h]
      cases m.ops i with
      | keep => rfl
      | pop => rfl
      | push g => simpa [Op.run] using (stackTape_cons g (c.stk i)).symm
    · funext i
      simp only [h]
      cases m.ops i with
      | keep => simp [Op.run]
      | pop => simp [Op.run]
      | push g => simp [Op.run]; omega
  have ha (t) : a.workTapePos t ∈ Finset.Icc (-(H + 1 : ℤ)) 0 := by
    have := hc (idx t).1
    simp only [a, enc, cfgOf, Finset.mem_Icc]
    omega
  have hb (t) : b.workTapePos t ∈ Finset.Icc (-(H + 1 : ℤ)) 0 := by
    have := hc (idx t).1
    simp only [b, cfgOf, h, Finset.mem_Icc]
    cases m.ops (idx t).1 <;> simp <;> omega
  have hc' (t) : ((machine δ q₀).step b).workTapePos t ∈ Finset.Icc (-(H + 1 : ℤ)) 0 := by
    have := hc (idx t).1
    rw [hbc]
    simp only [enc, cfgOf, Finset.mem_Icc]
    cases m.ops (idx t).1 <;> simp [Op.run] <;> omega
  rw [← hbc, ← hab]
  exact (TReach.step ha (hab ▸ hb)).trans (TReach.step (hab ▸ hb) (hab ▸ hc'))

private theorem reach_tape (q₀ : Q) {H : ℕ} {c c' : Conf Q I Γ x}
    (h : ReflTransGen (Step δ H) c c') (hc : ∀ i, (c'.stk i).length ≤ H) :
    TReach (machine δ q₀) H (enc (some (.inl c.state)) c.pos c.stk [])
      (enc (some (.inl c'.state)) c'.pos c'.stk []) := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨RelSeries.singleton _ _, rfl, rfl, ?_⟩
    rintro _ ⟨_, rfl⟩ t
    have := hc (idx t).1
    simp only [RelSeries.singleton, Finset.mem_Icc]
    omega
  | @head a b hab _ ih =>
    obtain ⟨ha, hn, hp, hs⟩ := hab
    have := two_steps δ q₀ a ha []
    rw [hn, ← hp, ← funext hs] at this
    exact this.trans ih

private theorem simulate (q₀ : Q) {H : ℕ} {c : Conf Q I Γ x} {v : Bool}
    (h : ReflTransGen (Step δ H) ⟨q₀, 1, fun _ => []⟩ c) (hc : ∀ i, (c.stk i).length ≤ H)
    (hv : (c.move δ).next = .inr v) :
    ∃ t, (machine δ q₀).ComputesInTimeAndSpace x [v] t (width I Γ * (H + 2)) := by
  have h₁ := (reach_tape δ q₀ h hc).trans (two_steps δ q₀ c hc [])
  rw [hv] at h₁
  obtain ⟨p, hp, hl, hw⟩ := h₁
  refine ⟨p.length, MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath.mpr
    ⟨p, hp.trans ?_, by rw [hl]; rfl, by rw [hl]; rfl, le_rfl, ?_⟩⟩
  · refine Cfg.ext rfl rfl ?_ ?_ rfl
    · funext t z
      simp [enc, cfgOf, stackTape, mark]
    · funext t
      simp [enc, cfgOf]
  · refine (p.space_le_sum_card hw).trans (le_of_eq ?_)
    simp
    omega

end StackMachine

/-! ### The depth-first evaluator -/

section Evaluator

open Computability
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

-- Stack symbols: tape cells and binary digits, and the gates entered so far. `arg b u` stands for
-- the argument `b` of a conjunction (`u = true`) or of a disjunction (`u = false`).
private inductive Sym
  | cell (a : Option Bool)
  | neg
  | arg (b u : Bool)
  deriving Fintype

private abbrev digit (b : Bool) : Sym := .cell (some b)

-- `path` holds the arguments entered so far, the last one on top, and `todo` those that have to be
-- entered again; `num` and `aux` hold a binary counter, and `ref b` the argument `b` of the last
-- gate read; `left i` and `right i` hold the cells beside the `i`-th work head of the generator.
private inductive Stk (k : ℕ)
  | path
  | todo
  | num
  | aux
  | ref (b : Bool)
  | left (i : Fin k)
  | right (i : Fin k)
  deriving Fintype

private instance instFiniteKind : Finite {l : List Bool // l.length ≤ 3} :=
  (List.finite_length_le Bool 3).to_subtype

-- The binary kind of the last gate read, and one more than its number of arguments.
private abbrev Info := {l : List Bool // l.length ≤ 3} × Fin 4

private def noInfo : Info := (⟨[], by simp⟩, 0)

-- The state of the generator of the circuit, and the symbols under its work heads.
private abbrev Gen (k : ℕ) (S : Type) := Option S × (Fin k → Option Bool)

-- The position in the description of the circuit: between two gates, before the marker of a bit,
-- or before a bit, which is a digit or the marker of a digit.
private inductive Phase
  | idle
  | flag (isDigit : Bool)
  | data (isDigit : Bool)
  deriving Fintype

-- `down` moves the path to `todo`, and `next` enters the next argument again or opens the gate.
-- `carry` moves an argument to the counter, `rew` and `scan` rewind the input, and `clr` restarts
-- the generator. `pull` runs the generator up to its next output bit, which `feed` reads.
-- `wipe` starts a gate; the gate sought is the last one if `root`, and the current one if `fin`.
-- `dec`, `redo` and `zero` count down once per gate or, for `none`, once per input symbol.
-- `up` returns a value, and `snd` goes on to a second argument.
private inductive Ctl (k : ℕ) (S : Type)
  | down
  | next (i : Info)
  | carry (b : Bool) (g : Option Bool)
  | rew (g : Option Bool)
  | scan (g : Option Bool)
  | clr (root : Bool)
  | pull (root fin : Bool) (p : Phase) (i : Info) (d : Gen k S)
  | feed (root fin : Bool) (p : Phase) (i : Info) (b : Bool) (d : Gen k S)
  | wipe (root fin : Bool) (d : Gen k S)
  | dec (r : Option (Gen k S))
  | redo (r : Option (Gen k S))
  | zero (r : Option (Gen k S))
  | up (v : Bool)
  | snd (u : Bool)

set_option synthInstance.maxSize 1000 in
private instance instFiniteCtl {k : ℕ} {S : Type} [Finite S] : Finite (Ctl k S) :=
  .of_equiv _ (proxy_equiv% (Ctl k S))

variable {k : ℕ} {S : Type}

private structure Ops (k : ℕ) where
  path : Op Sym := .keep
  todo : Op Sym := .keep
  num : Op Sym := .keep
  aux : Op Sym := .keep
  ref : Bool → Op Sym := fun _ => .keep
  left : Fin k → Op Sym := fun _ => .keep
  right : Fin k → Op Sym := fun _ => .keep

private def Ops.on (o : Ops k) : Stk k → Op Sym
  | .path => o.path
  | .todo => o.todo
  | .num => o.num
  | .aux => o.aux
  | .ref b => o.ref b
  | .left i => o.left i
  | .right i => o.right i

private def child : Sym → Bool
  | .arg b _ => b
  | _ => false

private def unit : Sym → Bool
  | .arg _ u => u
  | _ => false

private def unmark : Option Sym → Option Bool
  | some (.cell a) => a
  | _ => none

-- A head over the symbol `v` moves away from the cells on a stack, or towards them.
private def shift (v : Option Bool) : SignType → Op Sym
  | .zero => .keep
  | .pos => .push (.cell v)
  | .neg => .pop

-- The symbol under a head after a move, from the old symbol and the tops of its two stacks.
private def under (v : Option Bool) (l r : Option Sym) : SignType → Option Bool
  | .zero => v
  | .pos => unmark r
  | .neg => unmark l

-- The argument to which the next digit belongs, if any.
private def slot (i : Info) : Option Bool :=
  match i.2.val with
  | 1 => some false
  | 2 => some true
  | _ => none

open scoped Classical in
private noncomputable def refDigit (i : Info) (b c : Bool) : Op Sym :=
  if slot i = some c then .push (digit b) else .keep

-- `Computability.decodeNat` reads a number that ends with the digit `0` as if a `1` followed.
open scoped Classical in
private noncomputable def refEnd (i : Info) (top : Bool → Option Sym) (c : Bool) : Op Sym :=
  if slot i = some c ∧ top c = some (digit false) then .push (digit true) else .keep

private def addDigit (i : Info) (b : Bool) : Info :=
  if h : i.2 = 0 ∧ i.1.1.length < 3 then (⟨i.1.1 ++ [b], by simp; omega⟩, i.2) else i

open scoped Classical in
private noncomputable def prog (D : MultiTapeTM k Bool S) :
    Ctl k S → Option Bool → (Stk k → Option Sym) → Move (Ctl k S) (Stk k) Sym
  | .down, _, τ =>
    match τ .path with
    | some s => ⟨0, Ops.on { path := .pop, todo := .push s }, .inl .down⟩
    | none => ⟨0, Ops.on {}, .inl (.rew (some true))⟩
  | .next i, _, τ =>
    match τ .todo with
    | some s => ⟨0, Ops.on { todo := .pop, path := .push s }, .inl
        (if (child s).toNat + 1 < i.2.val then .carry (child s) (some false) else .up (unit s))⟩
    | none =>
      match i.2.val, decodeNat i.1.val with
      | 0, _ => ⟨0, Ops.on {}, .inr false⟩
      | _, 0 => ⟨0, Ops.on {}, .inl (.carry false none)⟩
      | _, 1 => ⟨0, Ops.on {}, .inl (.up (τ (.ref false)).isSome)⟩
      | _, 2 => ⟨0, Ops.on { path := .push .neg }, .inl .down⟩
      | _, 3 => ⟨0, Ops.on { path := .push (.arg false true) }, .inl .down⟩
      | _, _ => ⟨0, Ops.on { path := .push (.arg false false) }, .inl .down⟩
  | .carry b g, _, τ =>
    match τ (.ref b) with
    | some s => ⟨0, Ops.on { ref := fun c => if c = b then .pop else .keep, num := .push s },
        .inl (.carry b g)⟩
    | none => ⟨0, Ops.on {}, .inl (.rew g)⟩
  | .rew g, _, _ => ⟨-1, Ops.on {}, .inl (.scan g)⟩
  | .scan g, some _, _ => ⟨-1, Ops.on {}, .inl (.scan g)⟩
  | .scan g, none, _ => ⟨1, Ops.on {}, .inl (g.elim (.dec none) .clr)⟩
  | .clr root, _, τ =>
    if ∀ i, τ (.left i) = none ∧ τ (.right i) = none then
      ⟨0, Ops.on {}, .inl (.pull root false .idle noInfo (some D.q₀, fun _ => none))⟩
    else ⟨0, Ops.on { left := fun _ => .pop, right := fun _ => .pop }, .inl (.clr root)⟩
  | .pull _ _ _ i (none, _), _, _ => ⟨0, Ops.on {}, .inl (.next i)⟩
  | .pull root fin p i (some q, cur), s, τ =>
    let a := D.tr q (s.map fun _ => true) cur
    let w j := (a.workTapes j).1.getD (cur j)
    let d : Gen k S :=
      (a.state, fun j => under (w j) (τ (.left j)) (τ (.right j)) (a.workTapes j).2)
    ⟨a.inputTape, Ops.on
      { left := fun j => shift (w j) (a.workTapes j).2
        right := fun j => shift (w j) (-(a.workTapes j).2) },
      .inl (a.output.elim (.pull root fin p i d) fun b => .feed root fin p i b d)⟩
  | .feed root _ .idle _ _ d, _, _ =>
    ⟨0, Ops.on {}, .inl (bif root then .wipe true false d else .dec (some d))⟩
  | .feed root fin (.flag g) i true d, _, _ =>
    ⟨0, Ops.on {}, .inl (.pull root fin (.data g) i d)⟩
  | .feed root fin (.flag _) i false d, _, _ =>
    ⟨0, Ops.on {}, .inl (bif fin then .next i else .pull root false .idle i d)⟩
  | .feed root fin (.data true) i b d, _, _ =>
    ⟨0, Ops.on { ref := refDigit i b }, .inl (.pull root fin (.flag false) (addDigit i b) d)⟩
  | .feed root fin (.data false) i true d, _, _ =>
    ⟨0, Ops.on {}, .inl (.pull root fin (.flag true) i d)⟩
  | .feed root fin (.data false) i false d, _, τ =>
    ⟨0, Ops.on { ref := refEnd i fun c => τ (.ref c) },
      .inl (.pull root fin (.flag false) (i.1, i.2 + 1) d)⟩
  | .wipe root fin d, _, τ =>
    if ∀ b, τ (.ref b) = none then
      ⟨0, Ops.on {}, .inl (.feed root fin (.flag false) noInfo true d)⟩
    else ⟨0, Ops.on { ref := fun _ => .pop }, .inl (.wipe root fin d)⟩
  | .dec r, _, τ =>
    match τ .num with
    | some (.cell (some false)) =>
      ⟨0, Ops.on { num := .pop, aux := .push (digit false) }, .inl (.dec r)⟩
    | some _ => ⟨0, Ops.on { num := .pop, aux := .push (.cell none) }, .inl (.redo r)⟩
    | none => ⟨0, Ops.on {}, .inl (.zero r)⟩
  | .redo r, _, τ =>
    match τ .aux with
    | some (.cell none) =>
      ⟨0, Ops.on { aux := .pop, num := .push (digit false) }, .inl (.redo r)⟩
    | some _ => ⟨0, Ops.on { aux := .pop, num := .push (digit true) }, .inl (.redo r)⟩
    | none => ⟨r.elim 1 fun _ => 0, Ops.on {}, .inl (r.elim (.dec none) (.wipe false false))⟩
  | .zero r, s, τ =>
    match τ .aux with
    | some _ => ⟨0, Ops.on { aux := .pop }, .inl (.zero r)⟩
    | none => ⟨0, Ops.on {}, .inl (r.elim (.up (s == some true)) (.wipe false true))⟩
  | .up v, _, τ =>
    match τ .path with
    | some (.arg false u) =>
      ⟨0, Ops.on { path := .pop }, .inl (bif v == u then .snd u else .up v)⟩
    | some .neg => ⟨0, Ops.on { path := .pop }, .inl (.up !v)⟩
    | some _ => ⟨0, Ops.on { path := .pop }, .inl (.up v)⟩
    | none => ⟨0, Ops.on {}, .inr v⟩
  | .snd u, _, _ => ⟨0, Ops.on { path := .push (.arg true u) }, .inl .down⟩

-- The contents of the stacks that do not belong to the generator.
private structure Store where
  path : List Sym := []
  todo : List Sym := []
  num : List Sym := []
  aux : List Sym := []
  ref : Bool → List Sym := fun _ => []

private def Store.fill (t : Store) (l r : Fin k → List Sym) : Stk k → List Sym
  | .path => t.path
  | .todo => t.todo
  | .num => t.num
  | .aux => t.aux
  | .ref b => t.ref b
  | .left i => l i
  | .right i => r i

private def Store.run (t : Store) (o : Ops k) : Store :=
  ⟨o.path.run t.path, o.todo.run t.todo, o.num.run t.num, o.aux.run t.aux,
    fun b => (o.ref b).run (t.ref b)⟩

private def Store.Good (H : ℕ) (t : Store) : Prop :=
  t.path.length + t.todo.length ≤ H ∧ t.num.length + t.aux.length ≤ H ∧
    ∀ b, (t.ref b).length ≤ H

variable (D : MultiTapeTM k Bool S) (H : ℕ) {x : List Bool}

private abbrev Reach (c c' : Conf (Ctl k S) (Stk k) Sym x) : Prop :=
  ReflTransGen (Step (prog D) H) c c'

variable {H}

private theorem fill_le {t : Store} (ht : t.Good H) {l r : Fin k → List Sym}
    (hl : ∀ i, (l i).length ≤ H) (hr : ∀ i, (r i).length ≤ H) (j : Stk k) :
    (t.fill l r j).length ≤ H := by
  obtain ⟨h₁, h₂, h₃⟩ := ht
  cases j with
  | ref b => exact h₃ b
  | left i => exact hl i
  | right i => exact hr i
  | _ => simp only [Store.fill]; omega

private theorem step_one {q q' : Ctl k S} {t : Store} (ht : t.Good H) {l r : Fin k → List Sym}
    (hl : ∀ i, (l i).length ≤ H) (hr : ∀ i, (r i).length ≤ H) {p : Fin (x.length + 2)}
    {m : SignType} (o : Ops k)
    (h : prog D q (look x p) (fun j => (t.fill l r j).head?) = ⟨m, o.on, .inl q'⟩) :
    Step (prog D) H ⟨q, p, t.fill l r⟩ ⟨q', moveInputPos p m,
      (t.run o).fill (fun i => (o.left i).run (l i)) fun i => (o.right i).run (r i)⟩ := by
  refine ⟨fill_le ht hl hr, ?_, ?_, ?_⟩
  · exact congrArg Move.next h
  · exact congrArg (moveInputPos p) (congrArg Move.head h).symm
  · intro j
    have := congrFun (congrArg Move.ops h) j
    change _ = ((prog D q (look x p) (fun j => (t.fill l r j).head?)).ops j).run _
    rw [this]
    cases j <;> rfl

-- Runs that neither move the input head nor touch the stacks of the generator.
variable (x) (H) in
private def Raw (q : Ctl k S) (t : Store) (q' : Ctl k S) (t' : Store) : Prop :=
  ∀ (p : Fin (x.length + 2)) (l r : Fin k → List Sym), (∀ i, (l i).length ≤ H) →
    (∀ i, (r i).length ≤ H) → Reach D H ⟨q, p, t.fill l r⟩ ⟨q', p, t'.fill l r⟩

variable {D}

private theorem Raw.refl (q : Ctl k S) (t : Store) : Raw D H x q t q t :=
  fun _ _ _ _ _ => .refl

private theorem Raw.trans {q q' q'' : Ctl k S} {t t' t'' : Store} (h : Raw D H x q t q' t')
    (h' : Raw D H x q' t' q'' t'') : Raw D H x q t q'' t'' :=
  fun p l r hl hr => (h p l r hl hr).trans (h' p l r hl hr)

private theorem Raw.one {q q' : Ctl k S} {t : Store} (o : Ops k) (ht : t.Good H)
    (h : ∀ s l r, prog D q s (fun j => (t.fill l r j).head?) = ⟨0, o.on, .inl q'⟩)
    (hl : o.left = fun _ => .keep := by rfl) (hr : o.right = fun _ => .keep := by rfl) :
    Raw D H x q t q' (t.run o) := by
  intro p l r hl' hr'
  have := step_one D ht hl' hr' (p := p) o (h _ l r)
  rw [moveInputPos_zero, hl, hr] at this
  exact .single this

variable {P T n a : List Sym} {f : Bool → List Sym}

-- A bound on the heights of the stacks that follows from an earlier one.
local macro "good" : tactic => `(tactic| grind [Store.Good, Store.run, Op.run])

private theorem down_loop (h : Store.Good H ⟨P, T, n, a, f⟩) :
    Raw D H x .down ⟨P, T, n, a, f⟩ (.rew (some true)) ⟨[], P.reverse ++ T, n, a, f⟩ := by
  induction P generalizing T with
  | nil => exact .one {} h fun _ _ _ => rfl
  | cons s P ih =>
    rw [List.reverse_cons, List.append_assoc]
    exact (Raw.one { path := .pop, todo := .push s } h fun _ _ _ => rfl).trans (ih (by good))

private theorem carry_loop (b : Bool) (g : Option Bool) {l : List Sym} (hl : f b = l)
    (h : Store.Good H ⟨P, T, n, a, f⟩) (hs : l.length + n.length + a.length ≤ H) :
    Raw D H x (.carry b g) ⟨P, T, n, a, f⟩ (.rew g)
      ⟨P, T, l.reverse ++ n, a, Function.update f b []⟩ := by
  induction l generalizing n f with
  | nil =>
    have hf : Function.update f b [] = f := by rw [← hl, Function.update_eq_self]
    rw [hf]
    refine .one {} h fun _ _ _ => ?_
    simp only [prog, Store.fill, hl]
    rfl
  | cons s l ih =>
    have h₁ := Raw.one (D := D) (x := x) (q := .carry b g) (q' := .carry b g)
      { ref := fun c => if c = b then .pop else .keep, num := .push s } h (by
        intro _ _ _
        simp only [prog, Store.fill, hl]
        rfl)
    have h₂ : Store.run (k := k) ⟨P, T, n, a, f⟩
        { ref := fun c => if c = b then .pop else .keep, num := .push s } =
          ⟨P, T, s :: n, a, Function.update f b l⟩ := by
      simp only [Store.run, Op.run, Store.mk.injEq, true_and]
      funext c
      by_cases hc : c = b
      · subst hc
        simp [hl]
      · simp [hc]
    rw [h₂] at h₁
    simpa using h₁.trans (ih (n := s :: n) (f := Function.update f b l) (by simp) (by good)
      (by simp only [List.length_cons] at hs ⊢; omega))

private theorem wipe_loop (root fin : Bool) (d : Gen k S) (h : Store.Good H ⟨P, T, n, a, f⟩) :
    Raw D H x (.wipe root fin d) ⟨P, T, n, a, f⟩ (.feed root fin (.flag false) noInfo true d)
      ⟨P, T, n, a, fun _ => []⟩ := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ b, (f b).length ≤ m := ⟨H, h.2.2⟩
  induction m generalizing f with
  | zero =>
    obtain rfl : f = fun _ => [] := funext fun b => List.length_eq_zero_iff.mp (by simpa using hm b)
    exact .one {} h fun _ _ _ => by simp [prog, Store.fill]
  | succ m ih =>
    by_cases hf : ∀ b, (f b).head? = none
    · obtain rfl : f = fun _ => [] := funext fun b => List.head?_eq_none_iff.mp (hf b)
      exact .one {} h fun _ _ _ => by simp [prog, Store.fill]
    · exact (Raw.one { ref := fun _ => .pop } h fun _ _ _ => by exact ite_eq_right hf).trans
        (ih (f := fun b => (f b).tail) (by good) (by grind))

private theorem zero_loop (r : Option (Gen k S)) (h : Store.Good H ⟨P, T, n, a, f⟩) :
    Raw D H x (.zero r) ⟨P, T, n, a, f⟩ (.zero r) ⟨P, T, n, [], f⟩ := by
  induction a with
  | nil => exact .refl _ _
  | cons s a ih => exact (Raw.one { aux := .pop } h fun _ _ _ => rfl).trans (ih (by good))

private theorem dec_zero (r : Option (Gen k S)) {u : List Bool} (hu : bitsVal u = 0)
    (h : Store.Good H ⟨P, T, u.map digit, a, f⟩) :
    Raw D H x (.dec r) ⟨P, T, u.map digit, a, f⟩ (.zero r) ⟨P, T, [], [], f⟩ := by
  induction u generalizing a with
  | nil => exact (Raw.one {} h fun _ _ _ => rfl).trans (zero_loop r h)
  | cons b u ih =>
    obtain ⟨rfl, hu'⟩ : b = false ∧ bitsVal u = 0 := by
      cases b <;> simp_all [bitsVal]
    exact (Raw.one { num := .pop, aux := .push (digit false) } h fun _ _ _ => rfl).trans
      (ih hu' (by good))

private theorem dec_succ {u : List Bool} (hu : bitsVal u ≠ 0) :
    ∃ u' : List Bool, u'.length = u.length ∧ bitsVal u' + 1 = bitsVal u ∧
      ∀ (r : Option (Gen k S)) a, Store.Good H ⟨P, T, u.map digit, a, f⟩ →
        Raw D H x (.dec r) ⟨P, T, u.map digit, a, f⟩ (.redo r) ⟨P, T, u'.map digit, a, f⟩ := by
  induction u with
  | nil => exact (hu rfl).elim
  | cons b u ih =>
    cases b with
    | false =>
      obtain ⟨u', hl, hv, hr⟩ := ih (by simpa [bitsVal] using hu)
      refine ⟨true :: u', by simp [hl], by simp [bitsVal] at hv ⊢; omega, fun r a h => ?_⟩
      exact ((Raw.one { num := .pop, aux := .push (digit false) } h fun _ _ _ => rfl).trans
        (hr r _ (by good))).trans
          (Raw.one { aux := .pop, num := .push (digit true) } (by good) fun _ _ _ => rfl)
    | true =>
      refine ⟨false :: u, by simp, by simp [bitsVal], fun r a h => ?_⟩
      exact (Raw.one { num := .pop, aux := .push (.cell none) } h fun _ _ _ => rfl).trans
        (Raw.one (t := ⟨P, T, u.map digit, .cell none :: a, f⟩)
          { aux := .pop, num := .push (digit false) } (by good) fun _ _ _ => rfl)

/-! ### Running the generator -/

-- The run of `D` from `c` halts, appends `w` to the output, and keeps the work heads in `[-s, s]`.
private inductive Emits (D : MultiTapeTM k Bool S) (s : ℕ) {y : List Bool} :
    Cfg k Bool S y → List Bool → Prop
  | halt {c : Cfg k Bool S y} (h : c.state = none) : Emits D s c []
  | step {c : Cfg k Bool S y} {q : S} {w : List Bool} (h : c.state = some q)
      (hs : ∀ i, ((D.step c).workTapePos i).natAbs ≤ s) (h' : Emits D s (D.step c) w) :
      Emits D s c ((D.tr q c.inputSymbol c.workTapeSymbols).output.toList ++ w)

private theorem emits_of_halted {s : ℕ} {y : List Bool} {c : Cfg k Bool S y} {u : ℕ}
    (hs : ∀ u i, ((D.runFrom c u).workTapePos i).natAbs ≤ s) (hu : (D.runFrom c u).Halted) :
    ∃ w, Emits D s c w ∧ (D.runFrom c u).output = c.output ++ w := by
  induction u generalizing c with
  | zero => exact ⟨[], .halt hu, by simp [Cslib.Turing.MultiTapeTM.runFrom_zero]⟩
  | succ u ih =>
    cases hq : c.state with
    | none =>
      exact ⟨[], .halt hq, by rw [Cslib.Turing.MultiTapeTM.runFrom_of_halted hq]; simp⟩
    | some q =>
      rw [Cslib.Turing.MultiTapeTM.runFrom_succ'] at hu ⊢
      obtain ⟨w, hw, ho⟩ := ih (fun u i => by
        simpa only [Cslib.Turing.MultiTapeTM.runFrom_succ'] using hs (u + 1) i) hu
      refine ⟨_, .step hq (hs 1) hw, ?_⟩
      rw [ho, MultiTapeTM.step_of_state hq, Action.apply_output, List.append_assoc]

-- The stacks `l` and `r` hold the cells of the tape `f` to the left and right of the head at `h`.
private structure Rep (s : ℕ) (f : ℤ → Option Bool) (h : ℤ) (l r : List Sym) : Prop where
  left : ∀ j : ℕ, unmark l[j]? = f (h - 1 - j)
  right : ∀ j : ℕ, unmark r[j]? = f (h + 1 + j)
  lenl : (l.length : ℤ) ≤ h + s
  lenr : (r.length : ℤ) ≤ s - h

private theorem Rep.step {s : ℕ} {f f' : ℤ → Option Bool} {h : ℤ} {l r : List Sym}
    (hr : Rep s f h l r) {v : Option Bool} (hv : f' h = v) (hf : ∀ z ≠ h, f' z = f z) (m : SignType)
    (hs : (h + (m : ℤ)).natAbs ≤ s) :
    Rep s f' (h + (m : ℤ)) ((shift v m).run l) ((shift v (-m)).run r) ∧
      under v l.head? r.head? m = f' (h + (m : ℤ)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hr
  cases m with
  | zero =>
    have : h + ((SignType.zero : SignType) : ℤ) = h := by simp [SignType.cast]
    rw [this]
    exact ⟨⟨fun j => (h₁ j).trans (hf _ (by omega)).symm,
      fun j => (h₂ j).trans (hf _ (by omega)).symm, h₃, h₄⟩, hv.symm⟩
  | pos =>
    have : h + ((SignType.pos : SignType) : ℤ) = h + 1 := by simp [SignType.cast]
    rw [this] at hs ⊢
    refine ⟨⟨fun j => ?_, fun j => ?_, ?_, ?_⟩, ?_⟩
    · cases j with
      | zero => simp [shift, Op.run, unmark, ← hv]
      | succ j =>
        exact (h₁ j).trans ((congrArg f (by omega)).trans (hf _ (by omega)).symm)
    · change unmark r.tail[j]? = _
      rw [List.getElem?_tail, h₂, hf _ (by omega)]
      congr 1
      omega
    · change ((Sym.cell v :: l).length : ℤ) ≤ _
      simp only [List.length_cons]
      omega
    · change (r.tail.length : ℤ) ≤ _
      simp only [List.length_tail]
      omega
    · rw [hf _ (by omega), under, List.head?_eq_getElem?, h₂]
      simp
  | neg =>
    have : h + ((SignType.neg : SignType) : ℤ) = h - 1 := by simp [SignType.cast]; omega
    rw [this] at hs ⊢
    refine ⟨⟨fun j => ?_, fun j => ?_, ?_, ?_⟩, ?_⟩
    · change unmark l.tail[j]? = _
      rw [List.getElem?_tail, h₁, hf _ (by omega)]
      congr 1
      omega
    · cases j with
      | zero => simp [shift, Op.run, unmark, ← hv]
      | succ j =>
        exact (h₂ j).trans ((congrArg f (by omega)).trans (hf _ (by omega)).symm)
    · change (l.tail.length : ℤ) ≤ _
      simp only [List.length_tail]
      omega
    · change ((Sym.cell v :: r).length : ℤ) ≤ _
      simp only [List.length_cons]
      omega
    · rw [hf _ (by omega), under, List.head?_eq_getElem?, h₁]
      simp

private theorem look_replicate (p : ℕ) :
    look (List.replicate x.length true) p = (look x p).map fun _ => true := by
  cases p with
  | zero => rfl
  | succ p =>
    simp only [look, List.getElem?_replicate]
    split_ifs with h
    · simp [h]
    · simp [Nat.le_of_not_lt h]

variable (D) (H) in
private def Leads (A B : Conf (Ctl k S) (Stk k) Sym x → Prop) : Prop :=
  ∀ c, A c → ∃ c', Reach D H c c' ∧ B c'

private theorem Leads.trans {A B C : Conf (Ctl k S) (Stk k) Sym x → Prop} (h : Leads D H A B)
    (h' : Leads D H B C) : Leads D H A C := fun c hc =>
  let ⟨c', h₁, hc'⟩ := h c hc
  let ⟨c'', h₂, hc''⟩ := h' c' hc'
  ⟨c'', h₁.trans h₂, hc''⟩

private theorem Leads.refl (A : Conf (Ctl k S) (Stk k) Sym x → Prop) : Leads D H A A :=
  fun c hc => ⟨c, .refl, hc⟩

variable (D) (H) in
-- The generator, run on `|x|` ones, has yet to output `w`.
private def At (s : ℕ) (w : List Bool) (q : Gen k S → Ctl k S) (t : Store)
    (c : Conf (Ctl k S) (Stk k) Sym x) : Prop :=
  t.Good H ∧ ∃ (d : Cfg k Bool S (List.replicate x.length true)) (l r : Fin k → List Sym),
    Emits D s d w ∧ (∀ i, Rep s (d.workTapes i) (d.workTapePos i) (l i) (r i)) ∧
      d.inputPos.val = c.pos.val ∧ c.state = q (d.state, d.workTapeSymbols) ∧ c.stk = t.fill l r

variable (H) in
-- The generator does not matter.
private def Rest (q : Ctl k S) (t : Store) (c : Conf (Ctl k S) (Stk k) Sym x) : Prop :=
  t.Good H ∧ ∃ l r : Fin k → List Sym, (∀ i, (l i).length ≤ H) ∧ (∀ i, (r i).length ≤ H) ∧
    c.state = q ∧ c.stk = t.fill l r

private theorem Rep.le {s : ℕ} (hs : 2 * s ≤ H) {f : ℤ → Option Bool} {h : ℤ} {l r : List Sym}
    (hr : Rep s f h l r) : l.length ≤ H ∧ r.length ≤ H := by
  have := hr.lenl
  have := hr.lenr
  omega

private theorem Raw.at {s : ℕ} (hs : 2 * s ≤ H) {w : List Bool} {q q' : Gen k S → Ctl k S}
    {t t' : Store} (h : ∀ d, Raw D H x (q d) t (q' d) t') (ht : t'.Good H) :
    Leads D H (x := x) (At D H s w q t) (At D H s w q' t') := by
  rintro ⟨_, p, _⟩ ⟨_, d, l, r, he, hr, hp, rfl, rfl⟩
  exact ⟨_, h _ p l r (fun i => ((hr i).le hs).1) fun i => ((hr i).le hs).2,
    ht, d, l, r, he, hr, hp, rfl, rfl⟩

private theorem Raw.rest {q q' : Ctl k S} {t t' : Store} (h : Raw D H x q t q' t')
    (ht : t'.Good H) : Leads D H (x := x) (Rest H q t) (Rest H q' t') := by
  rintro ⟨_, p, _⟩ ⟨_, l, r, hl, hr, rfl, rfl⟩
  exact ⟨_, h p l r hl hr, ht, l, r, hl, hr, rfl, rfl⟩

private theorem at_rest {s : ℕ} (hs : 2 * s ≤ H) {w : List Bool} {q : Ctl k S} {t : Store} :
    Leads D H (x := x) (At D H s w (fun _ => q) t) (Rest H q t) := by
  rintro ⟨_, p, _⟩ ⟨ht, d, l, r, he, hr, hp, rfl, rfl⟩
  exact ⟨_, .refl, ht, l, r, fun i => ((hr i).le hs).1, fun i => ((hr i).le hs).2, rfl, rfl⟩

private theorem gen_step {s : ℕ} (hs : 2 * s ≤ H) (root fin : Bool) (p : Phase) (i : Info)
    {t : Store} (ht : t.Good H) {d : Cfg k Bool S (List.replicate x.length true)} {q : S}
    (hq : d.state = some q) (hd : ∀ i, ((D.step d).workTapePos i).natAbs ≤ s)
    {l r : Fin k → List Sym} (hr : ∀ i, Rep s (d.workTapes i) (d.workTapePos i) (l i) (r i))
    {n : Fin (x.length + 2)} (hn : d.inputPos.val = n.val) :
    ∃ (n' : Fin (x.length + 2)) (l' r' : Fin k → List Sym),
      (∀ i, Rep s ((D.step d).workTapes i) ((D.step d).workTapePos i) (l' i) (r' i)) ∧
      (D.step d).inputPos.val = n'.val ∧
      Step (prog D) H ⟨.pull root fin p i (d.state, d.workTapeSymbols), n, t.fill l r⟩
        ⟨(D.tr q d.inputSymbol d.workTapeSymbols).output.elim
          (.pull root fin p i ((D.step d).state, (D.step d).workTapeSymbols))
          fun b => .feed root fin p i b ((D.step d).state, (D.step d).workTapeSymbols),
        n', t.fill l' r'⟩ := by
  have hsym : (look x n).map (fun _ => true) = d.inputSymbol := by
    rw [look_eq, hn, look_replicate]
  rw [MultiTapeTM.step_of_state hq] at hd ⊢
  set a := D.tr q d.inputSymbol d.workTapeSymbols with ha
  have hrep (j : Fin k) := (hr j).step (f' := (a.apply d).workTapes j)
    (v := (a.workTapes j).1.getD (d.workTapeSymbols j)) (by
      simp only [Action.apply]
      cases (a.workTapes j).1 with
      | none => rfl
      | some b => simp) (by
      intro z hz
      simp only [Action.apply]
      cases (a.workTapes j).1 with
      | none => rfl
      | some b => simp [hz]) (a.workTapes j).2 (hd j)
  refine ⟨moveInputPos n a.inputTape, _, _, fun j => (hrep j).1, ?_, ?_⟩
  · have h₁ := val_moveInputPos_eq d.inputPos a.inputTape
    have h₂ := val_moveInputPos_eq n a.inputTape
    simp only [List.length_replicate] at h₁
    simp only [Action.apply]
    omega
  · refine step_one D ht (fun j => ((hr j).le hs).1) (fun j => ((hr j).le hs).2)
      { left := fun j => shift ((a.workTapes j).1.getD (d.workTapeSymbols j)) (a.workTapes j).2
        right := fun j =>
          shift ((a.workTapes j).1.getD (d.workTapeSymbols j)) (-(a.workTapes j).2) } ?_
    rw [hq]
    simp only [prog, hsym, ← ha, Store.fill]
    have hw : (fun j => under ((a.workTapes j).1.getD (d.workTapeSymbols j)) (l j).head?
        (r j).head? (a.workTapes j).2) = (a.apply d).workTapeSymbols :=
      funext fun j => (hrep j).2
    rw [hw]
    rfl

-- The generator runs until its next output bit or until it halts.
private theorem advance {s : ℕ} (hs : 2 * s ≤ H) (root fin : Bool) (p : Phase) (i : Info)
    (w : List Bool) (t : Store) :
    Leads D H (x := x) (At D H s w (.pull root fin p i) t) (match w with
      | [] => Rest H (.next i) t
      | b :: w => At D H s w (.feed root fin p i b) t) := by
  rintro ⟨_, n, _⟩ ⟨ht, d, l, r, he, hr, hn, rfl, rfl⟩
  induction he generalizing n l r with
  | @halt d hd =>
    have h := step_one D ht (fun j => ((hr j).le hs).1) (fun j => ((hr j).le hs).2) (p := n)
      (q := .pull root fin p i (d.state, d.workTapeSymbols)) (q' := .next i) (m := 0) {}
      (by rw [hd]; rfl)
    exact ⟨_, .single h, ht, l, r, fun j => ((hr j).le hs).1, fun j => ((hr j).le hs).2, rfl, rfl⟩
  | @step d q w hq hd he ih =>
    obtain ⟨n', l', r', hr', hn', hstep⟩ := gen_step hs root fin p i ht hq hd hr hn
    cases ho : (D.tr q d.inputSymbol d.workTapeSymbols).output with
    | none =>
      rw [ho] at hstep
      obtain ⟨c, hc, h⟩ := ih n' l' r' hr' hn'
      exact ⟨c, .head hstep hc, h⟩
    | some b =>
      rw [ho] at hstep
      exact ⟨_, .single hstep, ht, _, l', r', he, hr', hn', rfl, rfl⟩

private theorem pull {s : ℕ} (hs : 2 * s ≤ H) (root fin : Bool) (p : Phase) (i : Info) (b : Bool)
    (w : List Bool) (t : Store) :
    Leads D H (x := x) (At D H s (b :: w) (.pull root fin p i) t)
      (At D H s w (.feed root fin p i b) t) :=
  advance hs root fin p i (b :: w) t

private theorem scan_left (g : Option Bool) {t : Store} (ht : t.Good H) {l r : Fin k → List Sym}
    (hl : ∀ i, (l i).length ≤ H) (hr : ∀ i, (r i).length ≤ H) (n : Fin (x.length + 2))
    (hn : n.val ≤ x.length) :
    Reach D H ⟨.scan g, n, t.fill l r⟩ ⟨g.elim (.dec none) .clr, 1, t.fill l r⟩ := by
  generalize hm : n.val = m at hn
  induction m generalizing n with
  | zero =>
    have h := step_one D ht hl hr (p := n) (q := .scan g) (q' := g.elim (.dec none) .clr) (m := 1)
      {} (by rw [hm]; rfl)
    have hp : moveInputPos n 1 = 1 := by
      have := val_moveInputPos_eq n 1
      simp only [hm, SignType.coe_one, Nat.cast_zero] at this
      exact Fin.ext (by simp; omega)
    rw [hp] at h
    exact .single h
  | succ m ih =>
    have h := step_one D ht hl hr (p := n) (q := .scan g) (q' := .scan g) (m := -1)
      {} (by rw [hm, look, List.getElem?_eq_getElem (by omega)]; rfl)
    have hp : (moveInputPos n (-1)).val = m := by
      have := val_moveInputPos_eq n (-1)
      simp only [hm, SignType.coe_neg_one] at this
      omega
    exact .head h (ih _ hp (by omega))

private theorem rewind (g : Option Bool) {t : Store} (ht : t.Good H) {l r : Fin k → List Sym}
    (hl : ∀ i, (l i).length ≤ H) (hr : ∀ i, (r i).length ≤ H) (n : Fin (x.length + 2)) :
    Reach D H ⟨.rew g, n, t.fill l r⟩ ⟨g.elim (.dec none) .clr, 1, t.fill l r⟩ := by
  refine .head (step_one D ht hl hr (p := n) (q := .rew g) (q' := .scan g) (m := -1) {} rfl)
    (scan_left g ht hl hr _ ?_)
  have := val_moveInputPos_eq n (-1)
  have := n.isLt
  simp only [SignType.coe_neg_one] at *
  omega

private theorem clear_gen (root : Bool) {t : Store} (ht : t.Good H) {l r : Fin k → List Sym}
    (hl : ∀ i, (l i).length ≤ H) (hr : ∀ i, (r i).length ≤ H) (n : Fin (x.length + 2)) :
    Reach D H ⟨.clr root, n, t.fill l r⟩
      ⟨.pull root false .idle noInfo (some D.q₀, fun _ => none), n,
        t.fill (fun _ => []) fun _ => []⟩ := by
  have hbase : Reach D H ⟨.clr root, n, t.fill (fun _ => []) fun _ => []⟩
      ⟨.pull root false .idle noInfo (some D.q₀, fun _ => none), n,
        t.fill (fun _ => []) fun _ => []⟩ := by
    have h := step_one D ht (l := fun _ => []) (r := fun _ => []) (by simp) (by simp) (p := n)
      (q := .clr root) (q' := .pull root false .idle noInfo (some D.q₀, fun _ => none)) (m := 0) {}
      (by simp [prog, Store.fill])
    rw [moveInputPos_zero] at h
    exact .single h
  obtain ⟨m, hm⟩ : ∃ m, ∀ i, (l i).length ≤ m ∧ (r i).length ≤ m := ⟨H, fun i => ⟨hl i, hr i⟩⟩
  induction m generalizing l r with
  | zero =>
    obtain rfl : l = fun _ => [] := funext fun i => List.length_eq_zero_iff.mp (by grind)
    obtain rfl : r = fun _ => [] := funext fun i => List.length_eq_zero_iff.mp (by grind)
    exact hbase
  | succ m ih =>
    by_cases h : ∀ i, (l i).head? = none ∧ (r i).head? = none
    · obtain rfl : l = fun _ => [] := funext fun i => List.head?_eq_none_iff.mp (h i).1
      obtain rfl : r = fun _ => [] := funext fun i => List.head?_eq_none_iff.mp (h i).2
      exact hbase
    · have hs := step_one D ht hl hr (p := n) (q := .clr root) (q' := .clr root) (m := 0)
        { left := fun _ => .pop, right := fun _ => .pop } (ite_eq_right h)
      rw [moveInputPos_zero] at hs
      exact .head hs (ih (l := fun i => (l i).tail) (r := fun i => (r i).tail) (by grind) (by grind)
        (by grind))

private theorem start {s : ℕ} {w : List Bool}
    (hw : Emits D s (D.initCfg (List.replicate x.length true)) w) (root : Bool) (t : Store) :
    Leads D H (x := x) (Rest H (.rew (some root)) t)
      (At D H s w (.pull root false .idle noInfo) t) := by
  rintro ⟨_, n, _⟩ ⟨ht, l, r, hl, hr, rfl, rfl⟩
  refine ⟨_, (rewind (some root) ht hl hr n).trans (clear_gen root ht hl hr 1), ht, _, _, _, hw,
    fun i => ⟨?_, ?_, ?_, ?_⟩, ?_, rfl, rfl⟩ <;> simp [unmark]

/-! ### Reading a gate -/

-- The effect of a digit, and of the end of a number, on what is known of the current gate.
private noncomputable def readDigit (z : Info × (Bool → List Sym)) (b : Bool) :
    Info × (Bool → List Sym) :=
  (addDigit z.1 b, fun c => (refDigit z.1 b c).run (z.2 c))

private noncomputable def readEnd (z : Info × (Bool → List Sym)) : Info × (Bool → List Sym) :=
  ((z.1.1, z.1.2 + 1), fun c => (refEnd z.1 (fun c => (z.2 c).head?) c).run (z.2 c))

private theorem length_readDigit (z : Info × (Bool → List Sym)) (b c : Bool) :
    ((readDigit z b).2 c).length ≤ (z.2 c).length + 1 := by
  simp only [readDigit, refDigit]
  split_ifs <;> simp [Op.run]

private theorem length_readEnd (z : Info × (Bool → List Sym)) (c : Bool) :
    ((readEnd z).2 c).length ≤ (z.2 c).length + 1 := by
  simp only [readEnd, refEnd]
  split_ifs <;> simp [Op.run]

private theorem foldl_kind (w : List Bool) (i : Info) (f : Bool → List Sym) (hi : i.2 = 0)
    (hw : i.1.1.length + w.length ≤ 3) :
    ∃ j : Info, w.foldl readDigit (i, f) = (j, f) ∧ j.2 = 0 ∧ j.1.1 = i.1.1 ++ w := by
  induction w generalizing i with
  | nil => exact ⟨i, rfl, hi, by simp⟩
  | cons b w ih =>
    simp only [List.length_cons] at hw
    have ha : addDigit i b = (⟨i.1.1 ++ [b], by simp; omega⟩, i.2) :=
      dite_eq_left ⟨hi, by omega⟩
    have hd : readDigit (i, f) b = (addDigit i b, f) := by
      simp [readDigit, refDigit, slot, hi, Op.run]
    obtain ⟨j, h₁, h₂, h₃⟩ := ih (addDigit i b) (by rw [ha]; exact hi) (by rw [ha]; simp; omega)
    exact ⟨j, by rw [List.foldl_cons, hd, h₁], h₂, by rw [h₃, ha]; simp⟩

private theorem readEnd_kind (w : List Bool) (hw : w.length ≤ 3) :
    readEnd (w.foldl readDigit (noInfo, fun _ => [])) = ((⟨w, hw⟩, 1), fun _ => []) := by
  obtain ⟨j, h₁, h₂, h₃⟩ := foldl_kind w noInfo (fun _ => []) rfl (by simpa [noInfo] using hw)
  rw [h₁]
  refine Prod.ext (Prod.ext (Subtype.ext (h₃.trans (by simp [noInfo]))) ?_) (funext fun e => ?_)
  · simp [readEnd, h₂]
  · simp [readEnd, refEnd, slot, h₂, Op.run]

private theorem foldl_arg (w : List Bool) (i : Info) (f : Bool → List Sym) {c : Bool}
    (hi : slot i = some c) :
    w.foldl readDigit (i, f) = (i, Function.update f c ((w.map digit).reverse ++ f c)) := by
  induction w generalizing f with
  | nil => simp
  | cons b w ih =>
    have h0 : i.2 ≠ 0 := fun h => by simp [slot, h] at hi
    have hd : readDigit (i, f) b = (i, Function.update f c (digit b :: f c)) := by
      refine Prod.ext (dite_eq_right fun h => h0 h.1) (funext fun e => ?_)
      by_cases he : e = c
      · subst he
        simp [readDigit, refDigit, hi, Op.run]
      · simp [readDigit, refDigit, hi, Op.run, he, Ne.symm he]
    rw [List.foldl_cons, hd, ih]
    simp

private theorem readEnd_arg (w : List Bool) (i : Info) (f : Bool → List Sym) {c : Bool}
    (hi : slot i = some c) (hf : f c = []) :
    readEnd (w.foldl readDigit (i, f)) =
      ((i.1, i.2 + 1), Function.update f c ((normalizeNat w).map digit).reverse) := by
  rw [foldl_arg w i f hi]
  refine Prod.ext rfl (funext fun e => ?_)
  by_cases he : e = c
  · subst he
    by_cases hw : w.getLast? = some false <;>
      simp [readEnd, refEnd, hi, hf, normalizeNat, hw, Op.run]
  · simp [readEnd, refEnd, hi, he, Ne.symm he, Op.run]

-- A gate is described by the binary words for its kind and for its arguments.
private abbrev Words := List Bool × List (List Bool)

variable (H) in
-- The words of a gate of fan-in at most two fit on the stacks.
private def Words.Ok (g : Words) : Prop :=
  4 ≤ H ∧ g.1.length ≤ 3 ∧ g.2.length ≤ 2 ∧ ∀ w ∈ g.2, 2 * w.length + 4 ≤ H

-- What is known of a gate once it has been read, and the stacks of its two arguments.
private def info (g : Words) : Info :=
  (⟨g.1.take 3, by simp⟩, ⟨min (g.2.length + 1) 3, by omega⟩)

private def refs (g : Words) (b : Bool) : List Sym :=
  ((normalizeNat ((g.2[b.toNat]?).getD [])).map digit).reverse

private theorem info_num {g : Words} (hg : g.Ok H) : (info g).2.val = g.2.length + 1 := by
  have := hg.2.2.1
  simp only [info]
  omega

private theorem info_kind {g : Words} (hg : g.Ok H) : (info g).1.1 = g.1 :=
  List.take_of_length_le hg.2.1

private theorem refs_good {g : Words} (hg : g.Ok H) (h : P.length + T.length ≤ H)
    (h' : n.length + a.length ≤ H) : Store.Good H ⟨P, T, n, a, refs g⟩ := by
  refine ⟨h, h', fun b => ?_⟩
  change (refs g b).length ≤ H
  rw [refs, List.length_reverse, List.length_map]
  cases hb : g.2[b.toNat]? with
  | none => simp [normalizeNat]
  | some w =>
    have := hg.2.2.2 w (List.mem_of_getElem? hb)
    have := length_normalizeNat_le w
    simp only [Option.getD_some]
    omega

-- The description of a number inside a gate, of a gate, and of a circuit, followed by `v`.
private def numCode (w v : List Bool) : List Bool :=
  w.flatMap (fun b => [true, true, true, b]) ++ true :: false :: v

private def gateCode (g : Words) (v : List Bool) : List Bool :=
  numCode g.1 (g.2.foldr numCode (false :: v))

private def code (gs : List Words) : List Bool := gs.foldr gateCode []

private theorem numCode_eq (w v : List Bool) : numCode w v = true :: (numCode w v).tail := by
  cases w <;> rfl

private theorem gateCode_eq (g : Words) (v : List Bool) :
    gateCode g v = true :: (gateCode g v).tail := numCode_eq _ _

variable {s : ℕ} (hs : 2 * s ≤ H) (root fin : Bool)
include hs

-- One step of the reader, and then the next bit of the description.
private theorem tick {q : Gen k S → Ctl k S} {p : Phase} {i : Info} {b : Bool} {w : List Bool}
    {t : Store} (ht : t.Good H) (h : ∀ d s l r, prog D (q d) s (fun j => (t.fill l r j).head?) =
      ⟨0, Ops.on {}, .inl (.pull root fin p i d)⟩) :
    Leads D H (x := x) (At D H s (b :: w) q t) (At D H s w (.feed root fin p i b) t) :=
  (Raw.at hs (fun d => .one {} ht (h d)) ht).trans (pull hs root fin p i b w t)

private theorem read_word {w : List Bool} {z : Info × (Bool → List Sym)} (v : List Bool)
    (h : P.length + T.length ≤ H ∧ n.length + a.length ≤ H)
    (hz : ∀ b, (z.2 b).length + w.length < H) :
    Leads D H (x := x)
      (At D H s (numCode w v).tail (.feed root fin (.flag false) z.1 true) ⟨P, T, n, a, z.2⟩)
      (At D H s v (.pull root fin (.flag false) (readEnd (w.foldl readDigit z)).1)
        ⟨P, T, n, a, (readEnd (w.foldl readDigit z)).2⟩) := by
  have hg : Store.Good H ⟨P, T, n, a, z.2⟩ :=
    ⟨h.1, h.2, fun b => show (z.2 b).length ≤ H by have := hz b; omega⟩
  induction w generalizing z with
  | nil =>
    have hg' : Store.Good H ⟨P, T, n, a, (readEnd z).2⟩ :=
      ⟨h.1, h.2, fun b => (length_readEnd z b).trans (hz b)⟩
    exact (tick hs root fin (p := .data false) hg fun _ _ _ _ => rfl).trans
      (Raw.at hs (fun d => .one { ref := refEnd z.1 fun c => (z.2 c).head? } hg
        fun _ _ _ => rfl) hg')
  | cons b w ih =>
    have hz' (c) : ((readDigit z b).2 c).length + w.length < H := by
      have := hz c
      have := length_readDigit z b c
      simp only [List.length_cons] at *
      omega
    have hg' : Store.Good H ⟨P, T, n, a, (readDigit z b).2⟩ :=
      ⟨h.1, h.2, fun c => show ((readDigit z b).2 c).length ≤ H by have := hz' c; omega⟩
    refine Leads.trans ?_ (ih hz' hg')
    refine (tick hs root fin (p := .data false) hg fun _ _ _ _ => rfl).trans
      ((tick hs root fin (p := .flag true) hg fun _ _ _ _ => rfl).trans
        ((tick hs root fin (p := .data true) hg fun _ _ _ _ => rfl).trans
          ((Raw.at hs (q' := .pull root fin (.flag false) (readDigit z b).1)
            (fun d => .one { ref := refDigit z.1 b } hg fun _ _ _ => rfl) hg').trans ?_)))
    change Leads D H (At D H s (numCode w v) _ _) _
    rw [numCode_eq]
    exact pull hs root fin _ _ _ _ _

private theorem read_arg {w : List Bool} {i : Info} {c : Bool} (hi : slot i = some c)
    (hf : f c = []) (v : List Bool) (h : P.length + T.length ≤ H ∧ n.length + a.length ≤ H)
    (hz : ∀ b, (f b).length + w.length < H) :
    Leads D H (x := x) (At D H s (numCode w v) (.pull root fin (.flag false) i) ⟨P, T, n, a, f⟩)
      (At D H s v (.pull root fin (.flag false) (i.1, i.2 + 1))
        ⟨P, T, n, a, Function.update f c ((normalizeNat w).map digit).reverse⟩) := by
  have := read_word (D := D) (x := x) hs root fin (w := w) (z := (i, f)) v h hz
  rw [readEnd_arg w i f hi hf] at this
  rw [numCode_eq]
  exact (pull hs root fin _ _ _ _ _).trans this

private theorem read_gate {g : Words} (hg : g.Ok H) (v : List Bool)
    (h : P.length + T.length ≤ H ∧ n.length + a.length ≤ H) :
    Leads D H (x := x)
      (At D H s (gateCode g v).tail (.feed root fin (.flag false) noInfo true)
        ⟨P, T, n, a, fun _ => []⟩)
      (At D H s v (.feed root fin (.flag false) (info g) false) ⟨P, T, n, a, refs g⟩) := by
  have hi : info g = (⟨g.1, hg.2.1⟩, ⟨g.2.length + 1, by have := hg.2.2.1; omega⟩) :=
    Prod.ext (Subtype.ext (info_kind hg)) (Fin.ext (info_num hg))
  obtain ⟨kw, rs⟩ := g
  obtain ⟨hH, hk, hl, hw⟩ := hg
  simp only at hk hl hw hi
  have h₁ := read_word (D := D) (x := x) hs root fin (w := kw) (z := (noInfo, fun _ => []))
    (rs.foldr numCode (false :: v)) h (by simp only [List.length_nil]; omega)
  rw [readEnd_kind kw hk] at h₁
  rw [hi]
  refine h₁.trans ?_
  rcases rs with _ | ⟨r, _ | ⟨r', _ | ⟨_, _⟩⟩⟩
  · have e : refs (kw, []) = fun _ => [] := funext fun b => by simp [refs, normalizeNat]
    rw [e]
    exact pull hs root fin _ _ false v _
  · have e : refs (kw, [r]) =
        Function.update (fun _ => []) false ((normalizeNat r).map digit).reverse :=
      funext fun b => by cases b <;> simp [refs, normalizeNat]
    rw [e]
    have := hw r (by simp)
    exact (read_arg hs root fin (i := (⟨kw, hk⟩, 1)) rfl rfl (false :: v) h
      (by simp only [List.length_nil]; omega)).trans (pull hs root fin _ _ false v _)
  · have e : refs (kw, [r, r']) = Function.update (Function.update (fun _ => []) false
        ((normalizeNat r).map digit).reverse) true ((normalizeNat r').map digit).reverse :=
      funext fun b => by cases b <;> simp [refs]
    rw [e]
    have := hw r (by simp)
    have := hw r' (by simp)
    have := length_normalizeNat_le r
    exact (read_arg hs root fin (i := (⟨kw, hk⟩, 1)) rfl rfl (numCode r' (false :: v)) h
      (by simp only [List.length_nil]; omega)).trans
        ((read_arg hs root fin (i := (⟨kw, hk⟩, 1 + 1)) (c := true) rfl (by simp) (false :: v) h
          (by intro b; cases b <;> simp <;> omega)).trans (pull hs root fin _ _ false v _))
  · simp at hl

private theorem next_gate {g : Words} (hg : g.Ok H) (v : List Bool)
    (h : Store.Good H ⟨P, T, n, a, f⟩) :
    Leads D H (x := x) (At D H s (gateCode g v).tail (.wipe root fin) ⟨P, T, n, a, f⟩)
      (At D H s v (fun d => bif fin then .next (info g) else .pull root false .idle (info g) d)
        ⟨P, T, n, a, refs g⟩) := by
  have hr := refs_good hg h.1 h.2.1
  exact (Raw.at hs (fun d => wipe_loop root fin d h) ⟨h.1, h.2.1, fun _ => Nat.zero_le _⟩).trans
    ((read_gate hs root fin hg v ⟨h.1, h.2.1⟩).trans
      (Raw.at hs (fun d => .one {} hr fun _ _ _ => rfl) hr))

private theorem read_last {gs : List Words} (hgs : ∀ g ∈ gs, g.Ok H) (i : Info)
    (h : Store.Good H ⟨P, T, n, a, f⟩) :
    Leads D H (x := x) (At D H s (code gs) (.pull true false .idle i) ⟨P, T, n, a, f⟩)
      (Rest H (.next (gs.foldl (fun _ g => info g) i))
        ⟨P, T, n, a, gs.foldl (fun _ g => refs g) f⟩) := by
  induction gs generalizing i f with
  | nil => exact advance hs true false .idle i [] _
  | cons g gs ih =>
    have hg := hgs g (by simp)
    rw [show code (g :: gs) = true :: (gateCode g (code gs)).tail from gateCode_eq g _]
    exact (pull hs true false .idle i true _ _).trans ((Raw.at hs (q' := .wipe true false)
      (fun d => .one {} h fun _ _ _ => rfl) h).trans ((next_gate hs true false hg _ h).trans
        (ih (fun g hg => hgs g (List.mem_cons_of_mem _ hg)) (info g)
          (refs_good hg h.1 h.2.1))))

private theorem read_index {gs : List Words} (hgs : ∀ g ∈ gs, g.Ok H) (i : Info)
    {u : List Bool} {g : Words} (hu : gs[bitsVal u]? = some g)
    (h : Store.Good H ⟨P, T, u.map digit, [], f⟩) :
    Leads D H (x := x)
      (At D H s (code gs) (.pull false false .idle i) ⟨P, T, u.map digit, [], f⟩)
      (Rest H (.next (info g)) ⟨P, T, [], [], refs g⟩) := by
  induction gs generalizing i f u with
  | nil => simp at hu
  | cons g' gs ih =>
    have hg := hgs g' (by simp)
    rw [show code (g' :: gs) = true :: (gateCode g' (code gs)).tail from gateCode_eq g' _]
    refine (pull hs false false .idle i true _ _).trans ((Raw.at hs (q' := fun d => .dec (some d))
      (fun d => .one {} h fun _ _ _ => rfl) h).trans ?_)
    by_cases h0 : bitsVal u = 0
    · obtain rfl : g' = g := by simpa [h0] using hu
      have h' : Store.Good H ⟨P, T, [], [], f⟩ := by good
      exact (Raw.at hs (q' := .wipe false true) (fun d => (dec_zero (some d) h0 h).trans
        (.one {} h' fun _ _ _ => rfl)) h').trans
          ((next_gate hs false true hg _ h').trans (at_rest hs))
    · obtain ⟨u', hl, hv, hd⟩ := dec_succ (D := D) (x := x) (H := H) (P := P) (T := T) (f := f) h0
      have h' : Store.Good H ⟨P, T, u'.map digit, [], f⟩ := by good
      exact (Raw.at hs (q' := .wipe false false) (fun d => (hd (some d) [] h).trans
        (.one {} h' fun _ _ _ => rfl)) h').trans ((next_gate hs false false hg _ h').trans
          (ih (fun g hg => hgs g (List.mem_cons_of_mem _ hg)) (info g')
            (by rw [← hv] at hu; simpa using hu) (refs_good hg h'.1 h'.2.1)))

omit hs

/-! ### Finding the current gate -/

private theorem bitsVal_normalizeNat (w : List Bool) : bitsVal (normalizeNat w) = decodeNat w := by
  rw [normalizeNat_eq_encode_decode, bitsVal_encodeNat]

-- The gate reached from the last one by entering the arguments on the stack `P`.
private def gateAt (gs : List Words) : List Sym → Option Words
  | [] => gs.getLast?
  | c :: P => (gateAt gs P).bind fun g => (g.2[(child c).toNat]?).bind fun r => gs[decodeNat r]?

variable {gs : List Words}

private theorem gateAt_append {Q R : List Sym} {g : Words} (h : gateAt gs (Q ++ R) = some g) :
    ∃ g', gateAt gs R = some g' := by
  induction Q generalizing g with
  | nil => exact ⟨g, h⟩
  | cons c Q ih =>
    obtain ⟨g', h', _⟩ := Option.bind_eq_some_iff.mp h
    exact ih h'

private theorem gateAt_mem {Q : List Sym} {g : Words} (h : gateAt gs Q = some g) : g ∈ gs := by
  cases Q with
  | nil => exact List.mem_of_getLast? h
  | cons c Q =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact List.mem_of_getElem? h

variable (hgs : ∀ g ∈ gs, g.Ok H)
  (hw : Emits D s (D.initCfg (List.replicate x.length true)) (code gs))

private theorem carry_refs {g : Words} (hg : g.Ok H) {b : Bool} {r : List Bool}
    (hr : g.2[b.toNat]? = some r) (h : P.length + T.length ≤ H) (o : Option Bool) :
    Store.Good H ⟨P, T, (normalizeNat r).map digit, [], Function.update (refs g) b []⟩ ∧
      Raw D H x (.carry b o) ⟨P, T, [], [], refs g⟩ (.rew o)
        ⟨P, T, (normalizeNat r).map digit, [], Function.update (refs g) b []⟩ := by
  have hG : Store.Good H ⟨P, T, [], [], refs g⟩ := refs_good hg h (Nat.zero_le _)
  have hc : (refs g b).reverse ++ [] = (normalizeNat r).map digit := by simp [refs, hr]
  have hl : (refs g b).length ≤ H := hG.2.2 b
  rw [← hc]
  refine ⟨⟨h, by simpa using hl, fun c => ?_⟩, carry_loop b o rfl hG (by simpa using hl)⟩
  change (Function.update (refs g) b [] c).length ≤ H
  by_cases hb : c = b
  · simp [hb]
  · rw [Function.update_of_ne hb]
    exact hG.2.2 c

include hs hgs hw

private theorem enter {g g' : Words} {c : Sym} {r : List Bool} (hg : g.Ok H)
    (hr : g.2[(child c).toNat]? = some r) (hg' : gs[decodeNat r]? = some g')
    (h : (c :: P).length + T.length ≤ H) :
    Leads D H (x := x) (Rest H (.next (info g)) ⟨P, c :: T, [], [], refs g⟩)
      (Rest H (.next (info g')) ⟨c :: P, T, [], [], refs g'⟩) := by
  have h₀ : Store.Good H ⟨P, c :: T, [], [], refs g⟩ :=
    refs_good hg (by simp only [List.length_cons] at h ⊢; omega) (Nat.zero_le _)
  have hlt : (child c).toNat + 1 < (info g).2.val := by
    rw [info_num hg]
    have := (List.getElem?_eq_some_iff.mp hr).1
    omega
  obtain ⟨h₁, h₂⟩ := carry_refs (D := D) (x := x) hg hr h (some false)
  have h₃ : Raw D H x (.next (info g)) ⟨P, c :: T, [], [], refs g⟩ (.carry (child c) (some false))
      ⟨c :: P, T, [], [], refs g⟩ := .one { todo := .pop, path := .push c } h₀ fun _ _ _ => by
    simp only [prog, Store.fill, List.head?_cons, hlt, ↓reduceIte]
  exact ((h₃.trans h₂).rest h₁).trans ((start hw false _).trans
    (read_index hs hgs noInfo (by rw [bitsVal_normalizeNat]; exact hg') h₁))

private theorem walk {g g' : Words} (hg : gateAt gs P = some g)
    (hg' : gateAt gs (T.reverse ++ P) = some g') {Q : List Sym}
    (h : P.length + (T ++ Q).length ≤ H) :
    Leads D H (x := x) (Rest H (.next (info g)) ⟨P, T ++ Q, [], [], refs g⟩)
      (Rest H (.next (info g')) ⟨T.reverse ++ P, Q, [], [], refs g'⟩) := by
  induction T generalizing P g with
  | nil =>
    obtain rfl : g = g' := Option.some.inj (hg.symm.trans hg')
    exact .refl _
  | cons c T ih =>
    rw [List.reverse_cons, List.append_assoc] at hg' ⊢
    obtain ⟨g₁, h₁⟩ := gateAt_append hg'
    have h₂ := h₁
    simp only [List.singleton_append, gateAt, hg, Option.bind_some] at h₂
    obtain ⟨r, hr, hgr⟩ := Option.bind_eq_some_iff.mp h₂
    have h' : (c :: P).length + (T ++ Q).length ≤ H := by
      simp only [List.cons_append, List.length_cons] at h ⊢
      omega
    exact (enter hs hgs hw (hgs g (gateAt_mem hg)) hr hgr h').trans (ih h₁ hg' h')

-- From the last gate to the gate at `P`, with the symbols `Q` still to be entered.
private theorem locate {g : Words} {Q : List Sym} (hg : gateAt gs P = some g)
    (h : Store.Good H ⟨Q ++ P, [], [], [], f⟩) :
    Leads D H (x := x) (Rest H .down ⟨Q ++ P, [], [], [], f⟩)
      (Rest H (.next (info g)) ⟨P, Q.reverse, [], [], refs g⟩) := by
  have h₀ : Store.Good H ⟨[], (Q ++ P).reverse ++ [], [], [], f⟩ := by good
  obtain ⟨g₀, hg₀⟩ := gateAt_append (Q := P) (R := []) (by simpa using hg)
  have h₁ := read_last (D := D) (x := x) hs hgs noInfo h₀
  have hl : gs.foldl (fun _ g => info g) noInfo = info g₀ ∧
      gs.foldl (fun _ g => refs g) f = refs g₀ := by
    obtain ⟨gs', rfl⟩ := List.getLast?_eq_some_iff.mp hg₀
    simp
  rw [hl.1, hl.2] at h₁
  have h₂ := walk (P := []) (T := P.reverse) (Q := Q.reverse) hs hgs hw hg₀ (g' := g)
    (by simpa using hg) (by simpa using h₀.1)
  rw [← List.append_nil (P.reverse ++ _), ← List.reverse_append, List.reverse_reverse,
    List.append_nil P] at h₂
  exact ((down_loop h).rest h₀).trans ((start hw true _).trans (h₁.trans h₂))

omit hs hgs hw

/-! ### Evaluating the circuit -/

private theorem seek {u : List Bool} (h : Store.Good H ⟨P, T, u.map digit, [], f⟩)
    {l r : Fin k → List Sym} (hl : ∀ i, (l i).length ≤ H) (hr : ∀ i, (r i).length ≤ H)
    (p : Fin (x.length + 2)) (hp : p.val + bitsVal u ≤ x.length + 1) :
    ∃ p', Reach D H ⟨.dec none, p, Store.fill ⟨P, T, u.map digit, [], f⟩ l r⟩
      ⟨.up (look x (p.val + bitsVal u) == some true), p', Store.fill ⟨P, T, [], [], f⟩ l r⟩ := by
  generalize hv : bitsVal u = v at hp ⊢
  induction v generalizing u p with
  | zero =>
    have h' : Store.Good H ⟨P, T, [], [], f⟩ := by good
    exact ⟨_, (dec_zero none hv h p l r hl hr).trans (.single
      (step_one D h' hl hr (q := .zero none) (m := 0) {} rfl))⟩
  | succ v ih =>
    obtain ⟨u', hu, hu', hd⟩ := dec_succ (D := D) (x := x) (H := H) (P := P) (T := T) (f := f)
      (u := u) (by omega)
    have h' : Store.Good H ⟨P, T, u'.map digit, [], f⟩ := by good
    have hs := step_one D h' hl hr (p := p) (q := .redo none) (q' := .dec none) (m := 1) {} rfl
    have hm : (moveInputPos p 1).val = p.val + 1 := by
      have := val_moveInputPos_eq p 1
      simp only [SignType.coe_one] at this
      omega
    obtain ⟨p', hp'⟩ := ih h' (moveInputPos p 1) (by omega) (by omega)
    rw [hm, Nat.add_assoc, Nat.add_comm 1] at hp'
    exact ⟨p', ((hd none [] h p l r hl hr).trans (.single hs)).trans hp'⟩

variable (H) in
-- Between two lookups only the path matters.
private def Any (q : Ctl k S) (P : List Sym) (c : Conf (Ctl k S) (Stk k) Sym x) : Prop :=
  ∃ f, Rest H q ⟨P, [], [], [], f⟩ c

private theorem any_leads {q : Ctl k S} {B : Conf (Ctl k S) (Stk k) Sym x → Prop}
    (h : ∀ f, Store.Good H ⟨P, [], [], [], f⟩ → Leads D H (Rest H q ⟨P, [], [], [], f⟩) B) :
    Leads D H (Any H q P) B := by
  rintro c ⟨f, hc⟩
  exact h f hc.1 c hc

private theorem leads_any {q : Ctl k S} {A : Conf (Ctl k S) (Stk k) Sym x → Prop}
    (h : Leads D H A (Rest H q ⟨P, [], [], [], f⟩)) : Leads D H A (Any H q P) := by
  intro c hc
  obtain ⟨c', h₁, h₂⟩ := h c hc
  exact ⟨c', h₁, f, h₂⟩

-- One step that changes only the path.
private theorem any_step {q q' : Ctl k S} {P' : List Sym} (o : Op Sym) (ho : o.run P = P')
    (hP : P'.length ≤ H)
    (h : ∀ f s l r, prog D q s (fun j => (Store.fill ⟨P, [], [], [], f⟩ l r j).head?) =
      ⟨0, Ops.on { path := o }, .inl q'⟩) :
    Leads D H (x := x) (Any H q P) (Any H q' P') := by
  subst ho
  exact any_leads fun f hf => leads_any (f := f)
    ((Raw.one { path := o } hf (h f)).rest ⟨show (o.run P).length + 0 ≤ H from hP, hf.2⟩)

private theorem eval_const {g : Words} (hG : g.Ok H) (hP : P.length ≤ H) (h1 : decodeNat g.1 = 1)
    {r : List Bool} (hr : g.2 = [r]) :
    Leads D H (x := x) (Rest H (.next (info g)) ⟨P, [], [], [], refs g⟩)
      (Any H (.up (decodeNat r != 0)) P) := by
  have h₀ : Store.Good H ⟨P, [], [], [], refs g⟩ := refs_good hG hP (Nat.zero_le _)
  refine leads_any (f := refs g) (Raw.rest (.one {} h₀ fun _ _ _ => ?_) h₀)
  have h : (refs g false).head?.isSome = (decodeNat r != 0) := by
    have : refs g false = ((encodeNat (decodeNat r)).map digit).reverse := by
      simp [refs, hr, normalizeNat_eq_encode_decode]
    rw [this]
    cases decodeNat r with
    | zero => rfl
    | succ m =>
      have : encodeNat (m + 1) ≠ [] := fun h => by
        simpa [h, bitsVal] using bitsVal_encodeNat (m + 1)
      simpa [Option.isSome_iff_ne_none] using this
  simp only [prog, Store.fill, List.head?_nil, info_num hG, info_kind hG, h1, h]

private theorem eval_var {g : Words} (hG : g.Ok H) (hP : P.length ≤ H) (h0 : decodeNat g.1 = 0)
    {r : List Bool} (hr : g.2 = [r]) (hi : decodeNat r < x.length) :
    Leads D H (x := x) (Rest H (.next (info g)) ⟨P, [], [], [], refs g⟩)
      (Any H (.up (x.getD (decodeNat r) false)) P) := by
  obtain ⟨h₁, h₂⟩ := carry_refs (D := D) (x := x) (T := []) hG (b := false) (r := r) (by simp [hr])
    hP none
  have h₃ : Raw D H x (.next (info g)) ⟨P, [], [], [], refs g⟩ (.carry false none)
      ⟨P, [], [], [], refs g⟩ := .one {} (refs_good hG hP (Nat.zero_le _)) fun _ _ _ => by
    simp only [prog, Store.fill, List.head?_nil, info_num hG, info_kind hG, h0]
  refine ((h₃.trans h₂).rest h₁).trans ?_
  rintro ⟨_, p, _⟩ ⟨_, l, r', hl', hr', rfl, rfl⟩
  have hv := bitsVal_normalizeNat r
  obtain ⟨p', hp'⟩ := seek (D := D) (x := x) h₁ hl' hr' 1 (by rw [hv]; simp; omega)
  refine ⟨_, (rewind none h₁ hl' hr' p).trans hp', Function.update (refs g) false [],
    ⟨h₁.1, Nat.zero_le _, h₁.2.2⟩, l, r', hl', hr', ?_, rfl⟩
  rw [hv, Fin.val_one, Nat.add_comm, look, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]
  simp

private theorem open_gate {g : Words} (hG : g.Ok H) (hP : P.length + 1 ≤ H) {m : ℕ}
    (hm : decodeNat g.1 = m + 2) {c : Sym} (hc : c = match m with
      | 0 => .neg
      | 1 => .arg false true
      | _ => .arg false false) :
    Leads D H (x := x) (Rest H (.next (info g)) ⟨P, [], [], [], refs g⟩)
      (Any H .down (c :: P)) := by
  refine leads_any (f := refs g) (Raw.rest (.one { path := .push c }
    (refs_good hG (Nat.le_of_succ_le hP) (Nat.zero_le _)) fun _ _ _ => ?_)
      (refs_good hG hP (Nat.zero_le _)))
  subst hc
  simp only [prog, Store.fill, List.head?_nil, info_num hG, info_kind hG, hm]
  rcases m with _ | _ | m <;> rfl

-- A left fold that appends one value per gate, each depending on the earlier gates `dep g` only.
private theorem foldl_getD {α β : Type} {F : List β → α → β} {dep : α → List ℕ} {d : β}
    (hF : ∀ vs vs' g, (∀ a ∈ dep g, vs.getD a d = vs'.getD a d) → F vs g = F vs' g) {C : List α}
    (hC : ∀ j (h : j < C.length), ∀ a ∈ dep C[j], a < j) :
    (C.foldl (fun vs g => vs ++ [F vs g]) []).length = C.length ∧
      ∀ j (h : j < C.length), (C.foldl (fun vs g => vs ++ [F vs g]) []).getD j d =
        F (C.foldl (fun vs g => vs ++ [F vs g]) []) C[j] := by
  induction C using List.reverseRecOn with
  | nil => simp
  | append_singleton C g ih =>
    obtain ⟨hl, hv⟩ := ih fun j h a ha => hC j (by simp; omega) a
      (by rwa [List.getElem_append_left h])
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set V := C.foldl (fun vs g => vs ++ [F vs g]) [] with hV
    refine ⟨by simp [hl], fun j h => ?_⟩
    have hj : j ≤ C.length := by simp at h; omega
    have hc : F (V ++ [F V g]) (C ++ [g])[j] = F V (C ++ [g])[j] := by
      refine hF _ _ _ fun a ha => ?_
      have := hC j h a ha
      rw [List.getD_append _ _ _ _ (by omega)]
    rw [hc]
    rcases hj.lt_or_eq with hj | rfl
    · rw [List.getD_append _ _ _ _ (by omega), hv j hj, List.getElem_append_left hj]
    · rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [hl]

private theorem gateValue_congr {m : ℕ} (y : Fin m → Bool) (vs vs' : List Bool) (g : ACGate m)
    (h : ∀ a ∈ gateInputs g, vs.getD a false = vs'.getD a false) :
    gateValue vs y g = gateValue vs' y g := by
  cases g with
  | notGate a => simp only [gateValue, h a (by simp [gateInputs])]
  | andGate l =>
    rw [Bool.eq_iff_iff]
    simp only [gateValue, List.all_eq_true]
    exact forall₂_congr fun a ha => by rw [h a ha]
  | orGate l =>
    rw [Bool.eq_iff_iff]
    simp only [gateValue, List.any_eq_true]
    exact exists_congr fun a => and_congr_right fun ha => by rw [h a ha]
  | modGate m l =>
    simp only [gateValue]
    rw [List.filter_congr fun a ha => by rw [h a ha]]
  | _ => rfl

private theorem gateDepth_congr {m : ℕ} (ds ds' : List ℕ) (g : ACGate m)
    (h : ∀ a ∈ gateInputs g, ds.getD a 0 = ds'.getD a 0) :
    gateDepthOf ds g = gateDepthOf ds' g := by
  cases g with
  | notGate a => simp only [gateDepthOf, h a (by simp [gateInputs])]
  | andGate l | orGate l | modGate _ l =>
    exact congrArg (fun l => l.foldr max 0 + 1) (List.map_congr_left h)
  | _ => rfl

include hs hgs hw

-- The value of the argument `b`, or the unit `u` if there is none.
private theorem eval_arg {g : Words} (hg : gateAt gs P = some g) (hP : P.length + 1 ≤ H)
    (b u : Bool) (value : ℕ → Bool)
    (ih : ∀ r, g.2[b.toNat]? = some r → Leads D H (x := x) (Any H .down (.arg b u :: P))
      (Any H (.up (value (decodeNat r))) (.arg b u :: P))) :
    Leads D H (x := x) (Any H .down (.arg b u :: P))
      (Any H (.up ((g.2[b.toNat]?).elim u fun r => value (decodeNat r))) (.arg b u :: P)) := by
  cases hr : g.2[b.toNat]? with
  | some r => exact ih r hr
  | none =>
    have hG := hgs g (gateAt_mem hg)
    have hlt : ¬ b.toNat + 1 < (info g).2.val := by
      rw [info_num hG]
      have := List.getElem?_eq_none_iff.mp hr
      omega
    refine any_leads fun f hf => (locate (Q := [.arg b u]) hs hgs hw hg hf).trans
      (leads_any (f := refs g) (Raw.rest (.one { todo := .pop, path := .push (.arg b u) }
        (refs_good hG hP (Nat.zero_le _)) fun _ _ _ => ?_) (refs_good hG hP (Nat.zero_le _))))
    simp only [prog, Store.fill, List.reverse_singleton, List.head?_cons, child, hlt, ↓reduceIte]
    rfl

private theorem eval_args {g : Words} (hg : gateAt gs P = some g) (hP : P.length + 1 ≤ H) (u : Bool)
    (value : ℕ → Bool)
    (ih : ∀ b r, g.2[b.toNat]? = some r → Leads D H (x := x) (Any H .down (.arg b u :: P))
      (Any H (.up (value (decodeNat r))) (.arg b u :: P))) :
    Leads D H (x := x) (Any H .down (.arg false u :: P))
      (Any H (.up (bif u then (g.2.map decodeNat).all value else (g.2.map decodeNat).any value))
        P) := by
  set v : Bool → Bool := fun b => (g.2[b.toNat]?).elim u fun r => value (decodeNat r) with hv
  have h (b) := eval_arg hs hgs hw hg hP b u value (ih b)
  have hval : (bif u then (g.2.map decodeNat).all value else (g.2.map decodeNat).any value) =
      if v false = u then v true else v false := by
    have hl := (hgs g (gateAt_mem hg)).2.2.1
    obtain ⟨kw, rs⟩ := g
    simp only at hl
    rcases rs with _ | ⟨r, _ | ⟨r', _ | ⟨_, _⟩⟩⟩
    · cases u <;> simp [hv]
    · cases u <;> cases h : value (decodeNat r) <;> simp [hv, h]
    · cases u <;> cases h : value (decodeNat r) <;> simp [hv, h]
    · simp at hl
  have h₁ : Leads D H (x := x) (Any H (.up (v false)) (.arg false u :: P))
      (Any H (bif v false == u then .snd u else .up (v false)) P) :=
    any_step .pop rfl (by omega) fun _ _ _ _ => rfl
  rw [hval]
  refine (h false).trans (h₁.trans ?_)
  by_cases hu : v false = u
  · rw [ite_eq_left hu, beq_iff_eq.mpr hu, Bool.cond_true]
    exact (any_step (q' := .down) (.push (.arg true u)) rfl hP fun _ _ _ _ => rfl).trans
      ((h true).trans (any_step (q' := .up (v true)) .pop rfl (by omega) fun _ _ _ _ => rfl))
  · rw [ite_eq_right hu, beq_eq_false_iff_ne.mpr hu, Bool.cond_false]
    exact .refl _

variable {C : List (ACGate x.length)} (hC : WellFormedCircuit C) (hm : IsModFree C)
  (hd : gs.map (fun g => (decodeNat g.1, g.2.map decodeNat)) = C.map acGateToPair)
include hC hm hd

-- Depth-first evaluation of the gate at `P`, by induction on its index.
private theorem eval_gate (j : ℕ) (hj : j < C.length) {g : Words} (hgj : gs[j]? = some g)
    (hg : gateAt gs P = some g) (hP : P.length + (circuitDepths C).getD j 0 ≤ H) :
    Leads D H (x := x) (Any H .down P)
      (Any H (.up ((circuitEval C fun i => x.getD i false).getD j false)) P) := by
  induction j using Nat.strong_induction_on generalizing P g with
  | _ j ih =>
    set y : Fin x.length → Bool := fun i => x.getD i false with hy
    have hG := hgs g (gateAt_mem hg)
    have hV : (circuitEval C y).getD j false = gateValue (circuitEval C y) y C[j] :=
      (foldl_getD (gateValue_congr y) hC).2 j hj
    have hδ : (circuitDepths C).getD j 0 = gateDepthOf (circuitDepths C) C[j] :=
      (foldl_getD (F := fun ds g => gateDepthOf ds g) gateDepth_congr hC).2 j hj
    have hp : (decodeNat g.1, g.2.map decodeNat) = acGateToPair C[j] := by
      have := congrArg (·[j]?) hd
      simpa [List.getElem?_map, hgj, hj] using this
    have hlen : gs.length = C.length := by simpa using congrArg List.length hd
    -- the arguments of the gate have smaller indices
    have harg (c : Sym) (r : List Bool) (hr : g.2[(child c).toNat]? = some r)
        (hin : g.2.map decodeNat = gateInputs C[j])
        (hle : (circuitDepths C).getD (decodeNat r) 0 + 1 ≤ (circuitDepths C).getD j 0) :
        Leads D H (x := x) (Any H .down (c :: P))
          (Any H (.up ((circuitEval C y).getD (decodeNat r) false)) (c :: P)) := by
      have hlt : decodeNat r < j := hC j hj _ (by
        rw [← hin]
        exact List.mem_map_of_mem (List.mem_of_getElem? hr))
      have hg' : gs[decodeNat r]? = some gs[decodeNat r] := List.getElem?_eq_getElem (by omega)
      refine ih _ hlt (by omega) hg' ?_ (by simp only [List.length_cons]; omega)
      simp only [gateAt, hg, Option.bind_some, hr]
      exact hg'
    -- a conjunction or a disjunction
    have hargs (u : Bool) {l : List ℕ} (hl : g.2.map decodeNat = l)
        (hin : g.2.map decodeNat = gateInputs C[j])
        (hj' : (circuitDepths C).getD j 0 = (l.map ((circuitDepths C).getD · 0)).foldr max 0 + 1) :
        Leads D H (x := x) (Any H .down (.arg false u :: P))
          (Any H (.up (bif u then l.all ((circuitEval C y).getD · false)
            else l.any ((circuitEval C y).getD · false))) P) := by
      subst hl
      exact eval_args hs hgs hw hg (by omega) u _ fun b r hr => harg (.arg b u) r hr hin (by
        rw [hj']
        exact Nat.succ_le_succ (List.le_max_of_le' 0
          (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hr))) le_rfl))
    rw [hV]
    refine (any_leads fun _ hf => locate (Q := []) hs hgs hw hg hf).trans ?_
    have hmj := hm C[j] (List.getElem_mem hj)
    cases hCj : C[j] with
    | var i =>
      rw [hCj] at hp
      obtain ⟨h0, hr⟩ := Prod.mk.inj hp
      obtain ⟨r, hr, hi⟩ := List.map_eq_singleton_iff.mp hr
      have := eval_var (D := D) (x := x) hG (P := P) (by omega) h0 hr (by omega)
      rwa [hi] at this
    | const b =>
      rw [hCj] at hp
      obtain ⟨h1, hr⟩ := Prod.mk.inj hp
      obtain ⟨r, hr, hi⟩ := List.map_eq_singleton_iff.mp hr
      have := eval_const (D := D) (x := x) hG (P := P) (by omega) h1 hr
      rwa [show (decodeNat r != 0) = b by rw [hi]; cases b <;> rfl] at this
    | notGate a =>
      rw [hCj] at hp hδ harg
      obtain ⟨h2, hr⟩ := Prod.mk.inj hp
      obtain ⟨r, hr', hi⟩ := List.map_eq_singleton_iff.mp hr
      have h := harg .neg r (by simp [hr', child]) hr (by rw [hδ, hi, gateDepthOf])
      rw [hi] at h
      rw [hδ, gateDepthOf] at hP
      exact (open_gate hG (by omega) (m := 0) h2 rfl).trans (h.trans
        (any_step .pop rfl (by omega) fun _ _ _ _ => rfl))
    | andGate l =>
      rw [hCj] at hp hδ hargs
      obtain ⟨h3, hr⟩ := Prod.mk.inj hp
      rw [hδ, gateDepthOf] at hP
      exact (open_gate hG (by omega) (m := 1) h3 rfl).trans (hargs true hr hr hδ)
    | orGate l =>
      rw [hCj] at hp hδ hargs
      obtain ⟨h4, hr⟩ := Prod.mk.inj hp
      rw [hδ, gateDepthOf] at hP
      exact (open_gate hG (by omega) (m := 2) h4 rfl).trans (hargs false hr hr hδ)
    | modGate m l =>
      rw [hCj] at hmj
      exact hmj.elim

private theorem evaluate (hδ : circuitDepth C ≤ H) :
    ∃ c : Conf (Ctl k S) (Stk k) Sym x, Reach D H ⟨.down, 1, fun _ => []⟩ c ∧
      (∀ i, (c.stk i).length ≤ H) ∧ (c.move (prog D)).next =
        .inr ((circuitEval C fun i => x.getD i false).getLast? == some true) := by
  set y : Fin x.length → Bool := fun i => x.getD i false with hy
  have h₀ : Store.Good H {} := ⟨Nat.zero_le _, Nat.zero_le _, fun _ => Nat.zero_le _⟩
  have hstart : Rest H .down {} (⟨.down, 1, fun _ => []⟩ : Conf (Ctl k S) (Stk k) Sym x) :=
    ⟨h₀, fun _ => [], fun _ => [], by simp, by simp, rfl, funext fun j => by cases j <;> rfl⟩
  have hlen : gs.length = C.length := by simpa using congrArg List.length hd
  rcases C.eq_nil_or_concat with rfl | ⟨C', c, hCc⟩
  · obtain rfl : gs = [] := List.length_eq_zero_iff.mp hlen
    obtain ⟨⟨_, p, _⟩, hr, hg, l, r, hl, hr', rfl, rfl⟩ := (((down_loop h₀).rest h₀).trans
      ((start hw true _).trans (read_last hs hgs noInfo h₀))) _ hstart
    exact ⟨_, hr, fill_le hg hl hr', rfl⟩
  · have hj : C.length - 1 < C.length := by simp [hCc]
    obtain ⟨g, hg⟩ : ∃ g, gs[C.length - 1]? = some g := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hdepth : (circuitDepths C).getD (C.length - 1) 0 ≤ H := by
      refine le_trans ?_ hδ
      by_cases h : C.length - 1 < (circuitDepths C).length
      · rw [List.getD_eq_getElem _ _ h]
        exact List.le_max_of_le' 0 (List.getElem_mem h) le_rfl
      · rw [List.getD_eq_default _ _ (by omega)]
        exact Nat.zero_le _
    obtain ⟨⟨_, p, _⟩, hr, f, hg, l, r, hl, hr', rfl, rfl⟩ :=
      eval_gate (P := []) hs hgs hw hC hm hd _ hj hg
        (by rw [gateAt, List.getLast?_eq_getElem?, hlen]; exact hg) (by simpa using hdepth) _
        ⟨_, hstart⟩
    refine ⟨_, hr, fill_le hg hl hr', ?_⟩
    have hv : (circuitEval C y).length = C.length := (foldl_getD (gateValue_congr y) hC).1
    change Sum.inr _ = _
    rw [List.getLast?_eq_getElem?, hv, List.getD_eq_getElem?_getD]
    cases (circuitEval C y)[C.length - 1]? with
    | none => rfl
    | some v => cases v <;> rfl

omit hs hgs hw hC hm hd

/-! ### Descriptions of circuits -/

open MetaMathlibExt.BitstringEncoding

private theorem flatMap_delimit (w v : List Bool) :
    ((delimit w).flatMap fun b => [true, b]) ++ v = numCode w v := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [delimit, List.flatMap_cons, List.append_assoc, ih]
    rfl

private theorem delimit_eq (w v : List Bool) :
    delimit w ++ v = (w.flatMap fun b => [true, b]) ++ false :: v := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [delimit, ih]

private theorem delimit_gate (g : Words) (v : List Bool) :
    delimit (delimit g.1 ++ (g.2.map delimit).flatten) ++ v = gateCode g v := by
  rw [delimit_eq, List.flatMap_append, List.append_assoc, flatMap_delimit, gateCode]
  congr 1
  induction g.2 with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons, List.flatten_cons, List.flatMap_append, List.append_assoc, flatMap_delimit,
      ih]
    rfl

private theorem words_of_decode {b : List Bool} {c : ℕ × List ℕ} (h : bitDecode b = some c) :
    ∃ g : Words, b = delimit g.1 ++ (g.2.map delimit).flatten ∧
      (decodeNat g.1, g.2.map decodeNat) = c := by
  obtain ⟨m, l⟩ := c
  obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hr
  obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.mp hr
  exact ⟨(p, ws), by rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hw],
    congrArg (·, _) (Option.some.inj hp)⟩

private theorem code_of_decode {y : List Bool} {l : List (ℕ × List ℕ)}
    (h : bitDecode y = some l) : ∃ gs : List Words, y = code gs ∧
      gs.map (fun g => (decodeNat g.1, g.2.map decodeNat)) = l := by
  obtain ⟨bs, hb, hl⟩ := Option.bind_eq_some_iff.mp
    (show (undelimitBlocks y).bind (List.mapM bitDecode) = some l from h)
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  have hf := List.mapM_eq_some_iff_forall₂.mp hl
  clear h hb hl
  induction hf with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons hbc _ ih =>
    obtain ⟨g, rfl, rfl⟩ := words_of_decode hbc
    obtain ⟨gs, hgs, rfl⟩ := ih
    exact ⟨g :: gs, by rw [List.map_cons, List.flatten_cons, hgs, delimit_gate]; rfl, rfl⟩

/-! ### Bounds -/

private theorem length_le_size (w : List Bool) : w.length ≤ (decodeNat w).size := by
  rw [← MetaMathlibExt.BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  unfold normalizeNat
  split_ifs <;> simp

private theorem eval_le (p : Polynomial ℕ) :
    ∃ c, ∀ n, p.eval n ≤ 2 ^ (c * (Nat.log 2 (n + 1) + 1)) := by
  obtain ⟨c, e, hc, h⟩ := Cslib.Complexity.CookLevin.Hardness.eval_le_pow p
  refine ⟨(c + 1) * e, fun n => (h n).trans ?_⟩
  set m := Nat.log 2 (n + 1) + 1
  have h₁ : n + 1 ≤ 2 ^ m := (Nat.lt_pow_succ_log_self one_lt_two _).le
  have h₂ : c ≤ 2 ^ (c * m) := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  rw [Nat.mul_right_comm, pow_mul, Nat.add_mul, one_mul, pow_add]
  exact Nat.pow_le_pow_left (le_trans (by nlinarith) (Nat.mul_le_mul h₂ h₁)) e

include hC hm hd in
private theorem ok_of_circuit (hf : IsFanInLeTwo C) {B : ℕ} (hB : C.length + x.length + 2 ≤ 2 ^ B)
    (hH : 2 * B + 4 ≤ H) : ∀ g ∈ gs, g.Ok H := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  have hlen : gs.length = C.length := by simpa using congrArg List.length hd
  have hj' : j < C.length := hlen ▸ hj
  have hp : (decodeNat gs[j].1, gs[j].2.map decodeNat) = acGateToPair C[j] := by
    have := congrArg (·[j]?) hd
    simpa [List.getElem?_map, hj, hj'] using this
  have key : (acGateToPair C[j]).1 ≤ 4 ∧ (acGateToPair C[j]).2.length ≤ 2 ∧
      ∀ a ∈ (acGateToPair C[j]).2, a < C.length + x.length + 2 := by
    have h₁ := hC j hj'
    have h₂ := hm C[j] (List.getElem_mem hj')
    have h₃ := hf C[j] (List.getElem_mem hj')
    cases hc : C[j] with
    | var i => simp [acGateToPair]; omega
    | const b => cases b <;> simp [acGateToPair]
    | notGate a =>
      have := h₁ a (by simp [hc, gateInputs])
      simp [acGateToPair]
      omega
    | andGate l | orGate l =>
      rw [hc] at h₁ h₃
      exact ⟨by simp [acGateToPair], h₃, fun a ha => by have := h₁ a ha; omega⟩
    | modGate n l =>
      rw [hc] at h₂
      exact h₂.elim
  rw [← hp] at key
  refine ⟨by omega, (length_le_size _).trans (Nat.size_le.mpr (by omega)), by simpa using key.2.1,
    fun w hw => ?_⟩
  have := key.2.2 (decodeNat w) (List.mem_map_of_mem hw)
  have := (length_le_size w).trans (Nat.size_le.mpr (this.trans_le hB))
  omega

end Evaluator

/-- **NC^1 is contained in L.** Every decision problem in $\mathsf{NC}^1$ belongs to the class
$\mathsf{L}$ of decision problems decidable in deterministic logarithmic space.

Source: S. Arora and B. Barak, Computational Complexity:
A Modern Approach, 2009, Theorem 6.22 (NC¹ ⊆ L); M. Sipser, Introduction to the
Theory of Computation, 3rd ed., 2013, Theorem 9.21 (NC¹ ⊆ L). -/
public theorem nc1_subset_logspace :
    NCK 1 ⊆ LogSpace := by
  intro L hL
  obtain ⟨c₁, p, C, ⟨desc, ⟨c₂, t, k, S, hS, D, hD⟩, hdesc⟩, hC⟩ := hL
  obtain ⟨c₃, hc₃⟩ := eval_le (p + .X + .C 2)
  let K := 2 * c₂ + c₁ + 2 * c₃ + 4
  let M := machine (prog D) .down
  -- the evaluator decides `L x` in space `O(log |x|)`
  have key (x : List Bool) : ∃ u, M.ComputesInTimeAndSpace x [L x] u
      (width (Stk k) Sym * (K * Nat.log 2 (x.length + 1) + K + 2)) := by
    obtain ⟨hwf, hmod, hfan, hsize, hdepth, hL⟩ := hC x.length
    have hc := hc₃ x.length
    set m := Nat.log 2 (x.length + 1) with hm
    have hK : K * m + K = 2 * (c₂ * m + c₂) + c₁ * (m + 1) + 2 * (c₃ * (m + 1)) + 4 * m + 4 := by
      simp only [K]
      ring
    rw [hK]
    set H := 2 * (c₂ * m + c₂) + c₁ * (m + 1) + 2 * (c₃ * (m + 1)) + 4 * m + 4 with hH
    obtain ⟨gs, hgs, hd⟩ := code_of_decode (hdesc x.length)
    -- the run of the generator on `|x|` ones
    obtain ⟨⟨u, hu, ho⟩, -, hs⟩ := hD (List.replicate x.length true)
    simp only [Function.Embedding.coeFn_mk, id_eq, List.length_replicate] at hu ho hs
    have hwin (v : ℕ) (i : Fin k) :
        ((D.runFrom (D.initCfg (List.replicate x.length true)) v).workTapePos i).natAbs ≤
          c₂ * m + c₂ := by
      have h := MultiTapeNTM.RunPath.inWindow_of_space_le
        (p := (MultiTapeNTM.ComputationPath.ofDeterministic D
          (List.replicate x.length true) v).toRunPath) (fun _ => rfl) (hs _)
      exact mem_window.mp (h _ (RelSeries.last_mem _) i)
    obtain ⟨w, hw, hw'⟩ := emits_of_halted (D := D) hwin hu
    obtain rfl : w = code gs := by
      rw [← hgs, ← ho, hw']
      rfl
    have hB : (C x.length).length + x.length + 2 ≤ 2 ^ (c₃ * (m + 1)) := by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hc
      omega
    obtain ⟨c, hr, hle, hn⟩ := evaluate (H := H) (by omega)
      (ok_of_circuit hwf hmod hd hfan hB (by omega)) hw hwf hmod hd
      (by rw [pow_one] at hdepth; omega)
    have hv : ((circuitEval (C x.length) fun i => x.getD i false).getLast? == some true) = L x := by
      rw [Bool.eq_iff_iff, beq_iff_eq]
      exact (hL x rfl).symm
    rw [hv] at hn
    exact simulate (prog D) .down hr hle hn
  refine ⟨K, Cslib.Turing.MultiTapeTM.mem_DSPACE_iff.mpr ⟨width (Stk k) Sym, 2 * width (Stk k) Sym,
    _, TState (Ctl k S) (Stk k) Sym, inferInstance, M, fun x => ?_, fun x => ?_, ?_⟩⟩
  · obtain ⟨u, h, -⟩ := key x
    have : MultiTapeTM.indicator (langOf L) x = L x := by
      unfold MultiTapeTM.indicator
      cases h : L x <;> simp [langOf, h]
    rwa [this]
  · obtain ⟨u, -, -, h⟩ := key x
    exact h.mono (by rw [Nat.mul_add, Nat.mul_comm 2])
  · obtain ⟨a, c, h⟩ := Cslib.Turing.MultiTapeTM.exists_exponential_time_bound M
    refine ⟨fun n => (n + 2) * a *
      2 ^ (c * (width (Stk k) Sym * (K * Nat.log 2 (n + 1) + K + 2))), fun x => ?_⟩
    obtain ⟨u, ⟨v, hv, -⟩, -, hs⟩ := key x
    exact h x _ hs ⟨v, hv⟩

end MetaMathlibExt.Complexity.KeyTheorems.NC1SubsetL
