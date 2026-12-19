/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Machines.Turing.MultiTape.Basic
import Mathlib.Data.Fintype.EquivFin

-- Log-space stack programs compiled to CSLib deterministic multi-tape Turing machines.
--
-- An `LSStmt k Λ σ` program operates on `k` binary stacks (each represented on one work tape at
-- positions `0, ..., height - 1` with the head at `height`), a read-only input head, and a
-- write-only output stream. If every stack height stays at most `H` at every step boundary along a
-- halting run, then every work-tape head stays within `[-1, H + maxPush M]`, yielding a direct
-- `LogSpaceComputable` witness without hand-coding multi-tape transitions.
--
-- The stack-tape representation and finite-state subtree restriction follow the same pattern as
-- `CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.{ClosestStackTape,
-- TM2MultiTape, TM2MultiTapeFinite}`, extended with input-head reading/movement, direct output
-- emission, and explicit work-tape head bounds.

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePComplete.Internal.LSProgram

open _root_.Turing Function

-- Statements of a `k`-stack log-space machine with labels `Λ` and internal state `σ`.
inductive LSStmt (k : ℕ) (Λ σ : Type) where
  | push (i : Fin k) (f : σ → Bool) (next : LSStmt k Λ σ)
  | peek (i : Fin k) (f : σ → Option Bool → σ) (next : LSStmt k Λ σ)
  | pop (i : Fin k) (f : σ → Option Bool → σ) (next : LSStmt k Λ σ)
  | readIn (f : σ → Option Bool → σ) (next : LSStmt k Λ σ)
  | moveIn (d : SignType) (next : LSStmt k Λ σ)
  | emit (f : σ → Bool) (next : LSStmt k Λ σ)
  | load (f : σ → σ) (next : LSStmt k Λ σ)
  | branch (f : σ → Bool) (t e : LSStmt k Λ σ)
  | goto (f : σ → Λ)
  | halt

-- Configuration of an abstract log-space stack program.
structure LSCfg (k : ℕ) (Λ σ : Type) (input : List Bool) where
  l : Option Λ
  var : σ
  inPos : Fin (input.length + 2)
  stk : Fin k → List Bool
  out : List Bool

-- Read the symbol under `inPos`, matching `Turing.Cfg.inputSymbol`.
def inSym (input : List Bool) (pos : Fin (input.length + 2)) : Option Bool :=
  if h₁ : pos = 0 then none
  else if h₂ : pos.val = input.length + 1 then none
  else input[pos.val - 1]'(by
    have hlt := pos.isLt
    have h0 : pos.val ≠ 0 := fun h => h₁ (Fin.ext h)
    omega)

private theorem inSym_eq_inputSymbol {k : ℕ} {Q : Type*} {input : List Bool}
    (c : Cfg k Bool Q input) : inSym input c.inputPos = c.inputSymbol := by
  unfold inSym Cfg.inputSymbol
  by_cases h1 : c.inputPos = 0
  · simp [h1]
  · by_cases h2 : c.inputPos.val = input.length + 1
    · simp [h1, h2]
    · simp [h1, h2]

section Semantics

variable {k : ℕ} {Λ σ : Type} {input : List Bool}

def stepAux : LSStmt k Λ σ → σ → Fin (input.length + 2) → (Fin k → List Bool) →
    List Bool → LSCfg k Λ σ input
  | .push i f s, v, p, S, o => stepAux s v p (update S i (f v :: S i)) o
  | .peek i f s, v, p, S, o => stepAux s (f v (S i).head?) p S o
  | .pop i f s, v, p, S, o => stepAux s (f v (S i).head?) p (update S i (S i).tail) o
  | .readIn f s, v, p, S, o => stepAux s (f v (inSym input p)) p S o
  | .moveIn d s, v, p, S, o => stepAux s v (moveInputPos p d) S o
  | .emit f s, v, p, S, o => stepAux s v p S (o ++ [f v])
  | .load f s, v, p, S, o => stepAux s (f v) p S o
  | .branch f t e, v, p, S, o => if f v then stepAux t v p S o else stepAux e v p S o
  | .goto f, v, p, S, o => ⟨some (f v), v, p, S, o⟩
  | .halt, v, p, S, o => ⟨none, v, p, S, o⟩

def step (M : Λ → LSStmt k Λ σ) (c : LSCfg k Λ σ input) : LSCfg k Λ σ input :=
  match c.l with
  | none => c
  | some l => stepAux (M l) c.var c.inPos c.stk c.out

def initCfg (start : Λ) (initial : σ) (input : List Bool) : LSCfg k Λ σ input :=
  ⟨some start, initial, 1, fun _ => [], []⟩

-- A run of `n` abstract steps whose stacks have height at most `H` at every boundary.
def LSRunWithin (M : Λ → LSStmt k Λ σ) (H : ℕ) (n : ℕ) (c d : LSCfg k Λ σ input) : Prop :=
  (step M)^[n] c = d ∧ ∀ m ≤ n, ∀ i, (((step M)^[m] c).stk i).length ≤ H

theorem LSRunWithin.refl {M : Λ → LSStmt k Λ σ} {H : ℕ} {c : LSCfg k Λ σ input}
    (hc : ∀ i, (c.stk i).length ≤ H) : LSRunWithin M H 0 c c :=
  ⟨rfl, fun m hm i => by
    have : m = 0 := Nat.eq_zero_of_le_zero hm
    subst this; exact hc i⟩

theorem LSRunWithin.single {M : Λ → LSStmt k Λ σ} {H : ℕ} {c d : LSCfg k Λ σ input}
    (hs : step M c = d) (hc : ∀ i, (c.stk i).length ≤ H) (hd : ∀ i, (d.stk i).length ≤ H) :
    LSRunWithin M H 1 c d := by
  refine ⟨by simpa using hs, fun m hm i => ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · exact hc i
  · simpa [hs] using hd i

theorem LSRunWithin.trans {M : Λ → LSStmt k Λ σ} {H n₁ n₂ : ℕ} {c d e : LSCfg k Λ σ input}
    (h₁ : LSRunWithin M H n₁ c d) (h₂ : LSRunWithin M H n₂ d e) :
    LSRunWithin M H (n₁ + n₂) c e := by
  refine ⟨?_, fun m hm i => ?_⟩
  · rw [Nat.add_comm, Function.iterate_add_apply, h₁.1, h₂.1]
  · by_cases hle : m ≤ n₁
    · exact h₁.2 m hle i
    · have hm' : m = n₁ + (m - n₁) := by omega
      rw [hm', Nat.add_comm n₁, Function.iterate_add_apply, h₁.1]
      exact h₂.2 (m - n₁) (by omega) i

theorem LSRunWithin.mono_H {M : Λ → LSStmt k Λ σ} {H₁ H₂ n : ℕ} {c d : LSCfg k Λ σ input}
    (hH : H₁ ≤ H₂) (h : LSRunWithin M H₁ n c d) : LSRunWithin M H₂ n c d :=
  ⟨h.1, fun m hm i => (h.2 m hm i).trans hH⟩

-- Existential form of `LSRunWithin` for compositional proofs without manual step accounting.
def LSReaches (M : Λ → LSStmt k Λ σ) (H : ℕ) (c d : LSCfg k Λ σ input) : Prop :=
  ∃ n, LSRunWithin M H n c d

theorem LSReaches.refl {M : Λ → LSStmt k Λ σ} {H : ℕ} {c : LSCfg k Λ σ input}
    (hc : ∀ i, (c.stk i).length ≤ H) : LSReaches M H c c :=
  ⟨0, LSRunWithin.refl hc⟩

theorem LSReaches.single {M : Λ → LSStmt k Λ σ} {H : ℕ} {c d : LSCfg k Λ σ input}
    (hs : step M c = d) (hc : ∀ i, (c.stk i).length ≤ H) (hd : ∀ i, (d.stk i).length ≤ H) :
    LSReaches M H c d :=
  ⟨1, LSRunWithin.single hs hc hd⟩

theorem LSReaches.trans {M : Λ → LSStmt k Λ σ} {H : ℕ} {c d e : LSCfg k Λ σ input}
    (h₁ : LSReaches M H c d) (h₂ : LSReaches M H d e) : LSReaches M H c e := by
  obtain ⟨n₁, h₁⟩ := h₁
  obtain ⟨n₂, h₂⟩ := h₂
  exact ⟨n₁ + n₂, h₁.trans h₂⟩

theorem LSReaches.mono_H {M : Λ → LSStmt k Λ σ} {H₁ H₂ : ℕ} {c d : LSCfg k Λ σ input}
    (hH : H₁ ≤ H₂) (h : LSReaches M H₁ c d) : LSReaches M H₂ c d := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, h.mono_H hH⟩

end Semantics

section StackTape

-- Stack `xs` stored on cells `0, ..., xs.length - 1` with head at `xs.length`.
private structure StackHolds (xs : List Bool) (head : ℤ) (tape : ℤ → Option Bool) : Prop where
  head_eq : head = (xs.length : ℤ)
  below : ∀ i : ℕ, tape (head - (i : ℤ) - 1) = xs[i]?
  above : ∀ x : ℤ, head ≤ x → tape x = none

private theorem stackHolds_empty : StackHolds [] 0 (fun _ => none) :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

private theorem stackHolds_read_top {xs : List Bool} {head : ℤ} {tape : ℤ → Option Bool}
    (h : StackHolds xs head tape) : tape (head - 1) = xs.head? := by
  have h0 := h.below 0
  rw [show head - ((0 : ℕ) : ℤ) - 1 = head - 1 by omega] at h0
  cases xs <;> exact h0

private theorem stackHolds_push {xs : List Bool} {head : ℤ} {tape : ℤ → Option Bool}
    (h : StackHolds xs head tape) (b : Bool) :
    StackHolds (b :: xs) (head + 1) (update tape head (some b)) := by
  refine ⟨by simp [h.head_eq], fun i => ?_, fun x hx => ?_⟩
  · cases i with
    | zero =>
      have he : head + 1 - ((0 : ℕ) : ℤ) - 1 = head := by omega
      rw [he]
      simp
    | succ i =>
      have he : head + 1 - ((i + 1 : ℕ) : ℤ) - 1 = head - (i : ℤ) - 1 := by omega
      rw [he, update_of_ne (by omega)]
      exact h.below i
  · rw [update_of_ne (by omega)]
    exact h.above x (by omega)

private theorem stackHolds_pop {xs : List Bool} {head : ℤ} {tape : ℤ → Option Bool} {b : Bool}
    (h : StackHolds (b :: xs) head tape) :
    StackHolds xs (head - 1) (update tape (head - 1) none) := by
  refine ⟨by have := h.head_eq; simp at this; omega, fun i => ?_, fun x hx => ?_⟩
  · rw [update_of_ne (by omega)]
    have he : head - 1 - (i : ℤ) - 1 = head - ((i + 1 : ℕ) : ℤ) - 1 := by omega
    rw [he]
    exact h.below (i + 1)
  · by_cases he : x = head - 1
    · rw [he, update_self]
    · rw [update_of_ne he]
      exact h.above x (by omega)

end StackTape

section Interpreter

variable {k : ℕ} {Λ σ : Type}

private inductive Control (k : ℕ) (Λ σ : Type)
  | eval (s : LSStmt k Λ σ) (v : σ)
  | read (s : LSStmt k Λ σ) (v : σ)

private def workAction (i : Fin k) (w : Option (Option Bool)) (m : SignType) :
    Fin k → Option (Option Bool) × SignType :=
  update (fun _ => (none, 0)) i (w, m)

private def jump {Q : Type} (q : Option Q) : Action k Bool Q :=
  ⟨0, fun _ => (none, 0), none, q⟩

private def finishPop (b : Option Bool) : Option (Option Bool) × SignType :=
  match b with
  | none => (none, .pos)
  | some _ => (some none, 0)

variable (M : Λ → LSStmt k Λ σ) (start : Λ) (initial : σ)

private def tr : Control k Λ σ → Option Bool → (Fin k → Option Bool) →
    Action k Bool (Control k Λ σ)
  | .eval (.push i f s) v, _, _ =>
      ⟨0, workAction i (some (some (f v))) .pos, none, some (.eval s v)⟩
  | .eval (.peek i f s) v, _, _ =>
      ⟨0, workAction i none .neg, none, some (.read (.peek i f s) v)⟩
  | .eval (.pop i f s) v, _, _ =>
      ⟨0, workAction i none .neg, none, some (.read (.pop i f s) v)⟩
  | .eval (.readIn f s) v, inp, _ => jump (some (.eval s (f v inp)))
  | .eval (.moveIn d s) v, _, _ => ⟨d, fun _ => (none, 0), none, some (.eval s v)⟩
  | .eval (.emit f s) v, _, _ => ⟨0, fun _ => (none, 0), some (f v), some (.eval s v)⟩
  | .eval (.load f s) v, _, _ => jump (some (.eval s (f v)))
  | .eval (.branch f t e) v, _, _ => jump (some (.eval (cond (f v) t e) v))
  | .eval (.goto f) v, _, _ => jump (some (.eval (M (f v)) v))
  | .eval .halt _, _, _ => jump none
  | .read (.peek i f s) v, _, w =>
      ⟨0, workAction i none .pos, none, some (.eval s (f v (w i)))⟩
  | .read (.pop i f s) v, _, w =>
      ⟨0, workAction i (finishPop (w i)).1 (finishPop (w i)).2, none, some (.eval s (f v (w i)))⟩
  | .read _ _, _, _ => jump none

private def machine : MultiTapeTM k Bool (Control k Λ σ) :=
  MultiTapeTM.ofTr (.eval (M start) initial) (tr M)

private theorem step_eq {input : List Bool} {c : Cfg k Bool (Control k Λ σ) input}
    {q : Control k Λ σ} (h : c.state = some q) :
    (machine M start initial).step c = (tr M q c.inputSymbol c.workTapeSymbols).apply c := by
  rw [machine, MultiTapeTM.step_of_state h, MultiTapeTM.tr_ofTr]

private def Stacks {Q : Type} {input : List Bool} (S : Fin k → List Bool)
    (c : Cfg k Bool Q input) : Prop :=
  ∀ i, StackHolds (S i) (c.workTapePos i) (c.workTapes i)

private def AtTop {Q : Type} {input : List Bool} (i : Fin k) (S : Fin k → List Bool)
    (c : Cfg k Bool Q input) : Prop :=
  ∀ j, StackHolds (S j) (c.workTapePos j + if j = i then 1 else 0) (c.workTapes j)

private theorem workTapePos_of_stacks {Q : Type} {input : List Bool} {S : Fin k → List Bool}
    {c : Cfg k Bool Q input} (h : Stacks S c) (j : Fin k) :
    c.workTapePos j = ((S j).length : ℤ) :=
  (h j).head_eq

private theorem workTapePos_of_atTop {Q : Type} {input : List Bool} {i : Fin k}
    {S : Fin k → List Bool} {c : Cfg k Bool Q input} (h : AtTop i S c) (j : Fin k) :
    c.workTapePos j = ((S j).length : ℤ) - if j = i then 1 else 0 := by
  have := (h j).head_eq
  split_ifs at this ⊢ <;> omega

private theorem jump_stacks {Q : Type} {input : List Bool} {S : Fin k → List Bool}
    {c : Cfg k Bool Q input} (q : Option Q) (h : Stacks S c) :
    Stacks S ((jump q).apply c) := by
  intro j; simpa [Action.apply, jump] using h j

private theorem push_stacks {Q : Type} {input : List Bool} {S : Fin k → List Bool}
    {c : Cfg k Bool Q input} (h : Stacks S c) (i : Fin k) (b : Bool) (q : Option Q) :
    Stacks (update S i (b :: S i))
      ((⟨0, workAction i (some (some b)) .pos, none, q⟩ : Action k Bool Q).apply c) := by
  intro j
  by_cases hji : j = i
  · subst j
    simpa [Action.apply, workAction] using stackHolds_push (h i) b
  · simpa [Action.apply, workAction, update_of_ne hji] using h j

private theorem lower_stacks {Q : Type} {input : List Bool} {S : Fin k → List Bool}
    {c : Cfg k Bool Q input} (h : Stacks S c) (i : Fin k) (q : Option Q) :
    AtTop i S ((⟨0, workAction i none .neg, none, q⟩ : Action k Bool Q).apply c) := by
  intro j
  by_cases hji : j = i
  · subst j
    simpa [Action.apply, workAction] using h i
  · simpa [Action.apply, workAction, update_of_ne hji, hji] using h j

private theorem top_symbol {Q : Type} {input : List Bool} {S : Fin k → List Bool} {i : Fin k}
    {c : Cfg k Bool Q input} (h : AtTop i S c) : c.workTapeSymbols i = (S i).head? := by
  have hi := stackHolds_read_top (h i)
  simpa [Cfg.workTapeSymbols] using hi

private theorem restore_stacks {Q : Type} {input : List Bool} {S : Fin k → List Bool} {i : Fin k}
    {c : Cfg k Bool Q input} (h : AtTop i S c) (q : Option Q) :
    Stacks S ((⟨0, workAction i none .pos, none, q⟩ : Action k Bool Q).apply c) := by
  intro j
  by_cases hji : j = i
  · subst j
    simpa [Action.apply, workAction] using h i
  · simpa [Action.apply, workAction, update_of_ne hji, hji] using h j

private theorem pop_stacks {Q : Type} {input : List Bool} {S : Fin k → List Bool} {i : Fin k}
    {c : Cfg k Bool Q input} (h : AtTop i S c) (q : Option Q) :
    Stacks (update S i (S i).tail)
      ((⟨0, workAction i (finishPop (c.workTapeSymbols i)).1 (finishPop (c.workTapeSymbols i)).2,
        none, q⟩ : Action k Bool Q).apply c) := by
  rw [top_symbol h]
  cases hi : S i with
  | nil =>
    have hu : update S i ([] : List Bool) = S := by rw [← hi, update_eq_self]
    simpa only [List.head?_nil, List.tail_nil, finishPop, hu] using restore_stacks h q
  | cons b xs =>
    intro j
    by_cases hji : j = i
    · subst j
      have hh := h i
      simp only [hi, ite_true] at hh
      have hp := stackHolds_pop hh
      simpa [Action.apply, workAction, finishPop] using hp
    · simpa [Action.apply, workAction, update_of_ne hji, hji] using h j

private def entry (l : Option Λ) (v : σ) : Option (Control k Λ σ) :=
  l.map fun a => .eval (M a) v

private def Represents {input : List Bool} (d : LSCfg k Λ σ input)
    (c : Cfg k Bool (Control k Λ σ) input) : Prop :=
  c.state = entry M d.l d.var ∧ c.inputPos = d.inPos ∧ Stacks d.stk c ∧ c.output = d.out

private def cost : LSStmt k Λ σ → ℕ
  | .push _ _ s | .readIn _ s | .moveIn _ s | .emit _ s | .load _ s => 1 + cost s
  | .peek _ _ s | .pop _ _ s => 2 + cost s
  | .branch _ t e => 1 + max (cost t) (cost e)
  | .goto _ | .halt => 1

private def pushDepth : LSStmt k Λ σ → ℕ
  | .push _ _ s => 1 + pushDepth s
  | .peek _ _ s | .pop _ _ s | .readIn _ s | .moveIn _ s | .emit _ s | .load _ s => pushDepth s
  | .branch _ t e => max (pushDepth t) (pushDepth e)
  | .goto _ | .halt => 0

private theorem run_stmt {input : List Bool} (H : ℕ) (s : LSStmt k Λ σ) (v : σ)
    (p : Fin (input.length + 2)) (S : Fin k → List Bool) (o : List Bool)
    (c : Cfg k Bool (Control k Λ σ) input)
    (hq : c.state = some (.eval s v)) (hp : c.inputPos = p) (hs : Stacks S c) (ho : c.output = o)
    (hH : ∀ j, (S j).length ≤ H) :
    ∃ t ≤ cost s,
      let d := (machine M start initial).runFrom c t
      Represents M (stepAux s v p S o) d ∧
      ∀ τ ≤ t, ∀ j, (-1 : ℤ) ≤ ((machine M start initial).runFrom c τ).workTapePos j ∧
        ((machine M start initial).runFrom c τ).workTapePos j ≤ (H + pushDepth s : ℤ) := by
  let tm := machine M start initial
  change ∃ t ≤ cost s, Represents M (stepAux s v p S o) (tm.runFrom c t) ∧
    ∀ τ ≤ t, ∀ j, (-1 : ℤ) ≤ (tm.runFrom c τ).workTapePos j ∧
      (tm.runFrom c τ).workTapePos j ≤ (H + pushDepth s : ℤ)
  induction s generalizing H v p S o c with
  | push i f s ih =>
    have hstep := step_eq M start initial hq
    rw [tr] at hstep
    have hd := push_stacks hs i (f v) (some (.eval s v))
    rw [← hstep] at hd
    have hH' : ∀ j, (update S i (f v :: S i) j).length ≤ H + 1 := by
      intro j
      by_cases hji : j = i
      · subst j; simp; have := hH i; omega
      · simp [update_of_ne hji]; have := hH j; omega
    obtain ⟨t, ht, hr, hsp⟩ := ih (H + 1) v p (update S i (f v :: S i)) o (tm.step c)
      (by rw [hstep]; rfl) (by rw [hstep]; simpa [Action.apply] using hp) hd
      (by rw [hstep]; simpa [Action.apply] using ho) hH'
    refine ⟨1 + t, Nat.add_le_add_left ht 1, ?_, fun τ hτ j => ?_⟩
    · rw [MultiTapeTM.runFrom_add]; exact hr
    · cases τ with
      | zero =>
        rw [Cslib.Turing.MultiTapeTM.runFrom_zero, workTapePos_of_stacks hs j]
        have := hH j; omega
      | succ τ' =>
        rw [Cslib.Turing.MultiTapeTM.runFrom_succ']
        have h1 := hsp τ' (by omega) j
        simp only [pushDepth] at h1 ⊢
        omega
  | peek i f s ih =>
    have h1 := step_eq M start initial hq
    rw [tr] at h1
    have htop := lower_stacks hs i (some (.read (.peek i f s) v))
    rw [← h1] at htop
    have h2 := step_eq M start initial (c := tm.step c) (q := .read (.peek i f s) v)
      (by rw [h1]; rfl)
    rw [tr, top_symbol htop] at h2
    have hd := restore_stacks htop (some (.eval s (f v (S i).head?)))
    rw [← h2] at hd
    obtain ⟨t, ht, hr, hsp⟩ := ih H (f v (S i).head?) p S o (tm.step (tm.step c))
      (by rw [h2]; rfl) (by rw [h2, Action.apply_inputPos, h1]; simpa [Action.apply] using hp)
      hd (by rw [h2, Action.apply_output, h1]; simpa [Action.apply] using ho) hH
    refine ⟨2 + t, Nat.add_le_add_left ht 2, ?_, fun τ hτ j => ?_⟩
    · rw [MultiTapeTM.runFrom_add, show tm.runFrom c 2 = tm.step (tm.step c) from rfl]; exact hr
    · match τ with
      | 0 =>
        rw [Cslib.Turing.MultiTapeTM.runFrom_zero, workTapePos_of_stacks hs j]
        have := hH j; omega
      | 1 =>
        change (-1 : ℤ) ≤ (tm.step c).workTapePos j ∧ (tm.step c).workTapePos j ≤ _
        rw [workTapePos_of_atTop htop j]
        have := hH j
        split_ifs <;> omega
      | τ' + 2 =>
        rw [show τ' + 2 = 2 + τ' by omega, MultiTapeTM.runFrom_add,
          show tm.runFrom c 2 = tm.step (tm.step c) from rfl]
        exact hsp τ' (by omega) j
  | pop i f s ih =>
    have h1 := step_eq M start initial hq
    rw [tr] at h1
    have htop := lower_stacks hs i (some (.read (.pop i f s) v))
    rw [← h1] at htop
    have h2 := step_eq M start initial (c := tm.step c) (q := .read (.pop i f s) v)
      (by rw [h1]; rfl)
    rw [tr] at h2
    have hd := pop_stacks htop (some (.eval s (f v ((tm.step c).workTapeSymbols i))))
    rw [← h2] at hd
    have hH' : ∀ j, (update S i (S i).tail j).length ≤ H := by
      intro j
      by_cases hji : j = i
      · subst j; simp; have := hH i; omega
      · simp [update_of_ne hji, hH j]
    obtain ⟨t, ht, hr, hsp⟩ := ih H (f v (S i).head?) p (update S i (S i).tail) o
      (tm.step (tm.step c)) (by rw [h2, top_symbol htop]; rfl)
      (by rw [h2, Action.apply_inputPos, h1]; simpa [Action.apply] using hp)
      hd (by rw [h2, Action.apply_output, h1]; simpa [Action.apply] using ho) hH'
    refine ⟨2 + t, Nat.add_le_add_left ht 2, ?_, fun τ hτ j => ?_⟩
    · rw [MultiTapeTM.runFrom_add, show tm.runFrom c 2 = tm.step (tm.step c) from rfl]; exact hr
    · match τ with
      | 0 =>
        rw [Cslib.Turing.MultiTapeTM.runFrom_zero, workTapePos_of_stacks hs j]
        have := hH j; omega
      | 1 =>
        change (-1 : ℤ) ≤ (tm.step c).workTapePos j ∧ (tm.step c).workTapePos j ≤ _
        rw [workTapePos_of_atTop htop j]
        have := hH j
        split_ifs <;> omega
      | τ' + 2 =>
        rw [show τ' + 2 = 2 + τ' by omega, MultiTapeTM.runFrom_add,
          show tm.runFrom c 2 = tm.step (tm.step c) from rfl]
        exact hsp τ' (by omega) j
  | readIn f s ih =>
    have hstep := step_eq M start initial hq
    rw [tr] at hstep
    have hd := jump_stacks (some (.eval s (f v c.inputSymbol))) hs
    rw [← hstep] at hd
    have hsym : c.inputSymbol = inSym input p := by rw [← hp, inSym_eq_inputSymbol]
    obtain ⟨t, ht, hr, hsp⟩ := ih H (f v (inSym input p)) p S o (tm.step c)
      (by rw [hstep, hsym]; rfl) (by rw [hstep]; simpa [Action.apply, jump] using hp) hd
      (by rw [hstep]; simpa [Action.apply, jump] using ho) hH
    refine ⟨1 + t, Nat.add_le_add_left ht 1, ?_, fun τ hτ j => ?_⟩
    · rw [MultiTapeTM.runFrom_add]; exact hr
    · cases τ with
      | zero =>
        rw [Cslib.Turing.MultiTapeTM.runFrom_zero, workTapePos_of_stacks hs j]
        have := hH j; omega
      | succ τ' =>
        rw [Cslib.Turing.MultiTapeTM.runFrom_succ']
        exact hsp τ' (by omega) j
  | moveIn d s ih =>
    have hstep := step_eq M start initial hq
    rw [tr] at hstep
    have hd : Stacks S (tm.step c) := by
      intro j; rw [hstep]; simpa [Action.apply] using hs j
    obtain ⟨t, ht, hr, hsp⟩ := ih H v (moveInputPos p d) S o (tm.step c)
      (by rw [hstep]; rfl)
      (by rw [hstep]; simpa [Action.apply] using congrArg (moveInputPos · d) hp)
      hd (by rw [hstep]; simpa [Action.apply] using ho) hH
    refine ⟨1 + t, Nat.add_le_add_left ht 1, ?_, fun τ hτ j => ?_⟩
    · rw [MultiTapeTM.runFrom_add]; exact hr
    · cases τ with
      | zero =>
        rw [Cslib.Turing.MultiTapeTM.runFrom_zero, workTapePos_of_stacks hs j]
        have := hH j; omega
      | succ τ' =>
        rw [Cslib.Turing.MultiTapeTM.runFrom_succ']
        exact hsp τ' (by omega) j
  | emit f s ih =>
    have hstep := step_eq M start initial hq
    rw [tr] at hstep
    have hd : Stacks S (tm.step c) := by
      intro j; rw [hstep]; simpa [Action.apply] using hs j
    obtain ⟨t, ht, hr, hsp⟩ := ih H v p S (o ++ [f v]) (tm.step c)
      (by rw [hstep]; rfl) (by rw [hstep]; simpa [Action.apply] using hp) hd
      (by rw [hstep]; simpa [Action.apply] using congrArg (· ++ [f v]) ho) hH
    refine ⟨1 + t, Nat.add_le_add_left ht 1, ?_, fun τ hτ j => ?_⟩
    · rw [MultiTapeTM.runFrom_add]; exact hr
    · cases τ with
      | zero =>
        rw [Cslib.Turing.MultiTapeTM.runFrom_zero, workTapePos_of_stacks hs j]
        have := hH j; omega
      | succ τ' =>
        rw [Cslib.Turing.MultiTapeTM.runFrom_succ']
        exact hsp τ' (by omega) j
  | load f s ih =>
    have hstep := step_eq M start initial hq
    rw [tr] at hstep
    have hd := jump_stacks (some (.eval s (f v))) hs
    rw [← hstep] at hd
    obtain ⟨t, ht, hr, hsp⟩ := ih H (f v) p S o (tm.step c)
      (by rw [hstep]; rfl) (by rw [hstep]; simpa [Action.apply, jump] using hp) hd
      (by rw [hstep]; simpa [Action.apply, jump] using ho) hH
    refine ⟨1 + t, Nat.add_le_add_left ht 1, ?_, fun τ hτ j => ?_⟩
    · rw [MultiTapeTM.runFrom_add]; exact hr
    · cases τ with
      | zero =>
        rw [Cslib.Turing.MultiTapeTM.runFrom_zero, workTapePos_of_stacks hs j]
        have := hH j; omega
      | succ τ' =>
        rw [Cslib.Turing.MultiTapeTM.runFrom_succ']
        exact hsp τ' (by omega) j
  | branch f t e iht ihe =>
    have hstep := step_eq M start initial hq
    rw [tr] at hstep
    have hd := jump_stacks (some (.eval (cond (f v) t e) v)) hs
    rw [← hstep] at hd
    have hq' : (tm.step c).state = some (.eval (cond (f v) t e) v) := by rw [hstep]; rfl
    have hp' : (tm.step c).inputPos = p := by rw [hstep]; simpa [Action.apply, jump] using hp
    have ho' : (tm.step c).output = o := by rw [hstep]; simpa [Action.apply, jump] using ho
    cases hf : f v with
    | false =>
      simp only [hf, Bool.cond_false] at hq'
      obtain ⟨n, hn, hr, hsp⟩ := ihe H v p S o (tm.step c) hq' hp' hd ho' hH
      refine ⟨1 + n, Nat.add_le_add_left (hn.trans (le_max_right _ _)) 1, ?_, fun τ hτ j => ?_⟩
      · rw [MultiTapeTM.runFrom_add, stepAux, hf]; exact hr
      · cases τ with
        | zero =>
          rw [Cslib.Turing.MultiTapeTM.runFrom_zero, workTapePos_of_stacks hs j]
          have := hH j; omega
        | succ τ' =>
          rw [Cslib.Turing.MultiTapeTM.runFrom_succ']
          have h1 := hsp τ' (by omega) j
          have hle : pushDepth e ≤ pushDepth (.branch f t e) := le_max_right _ _
          omega
    | true =>
      simp only [hf, Bool.cond_true] at hq'
      obtain ⟨n, hn, hr, hsp⟩ := iht H v p S o (tm.step c) hq' hp' hd ho' hH
      refine ⟨1 + n, Nat.add_le_add_left (hn.trans (le_max_left _ _)) 1, ?_, fun τ hτ j => ?_⟩
      · rw [MultiTapeTM.runFrom_add, stepAux, hf]; exact hr
      · cases τ with
        | zero =>
          rw [Cslib.Turing.MultiTapeTM.runFrom_zero, workTapePos_of_stacks hs j]
          have := hH j; omega
        | succ τ' =>
          rw [Cslib.Turing.MultiTapeTM.runFrom_succ']
          have h1 := hsp τ' (by omega) j
          have hle : pushDepth t ≤ pushDepth (.branch f t e) := le_max_left _ _
          omega
  | goto f =>
    have hstep := step_eq M start initial hq
    rw [tr] at hstep
    refine ⟨1, le_rfl, ?_, fun τ hτ j => ?_⟩
    · change Represents M ⟨some (f v), v, p, S, o⟩ (tm.step c)
      rw [hstep]
      exact ⟨rfl, by simpa [Action.apply, jump] using hp, jump_stacks _ hs,
        by simpa [Action.apply, jump] using ho⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hτ with rfl | rfl
      · rw [Cslib.Turing.MultiTapeTM.runFrom_zero, workTapePos_of_stacks hs j]
        have := hH j; omega
      · change (-1 : ℤ) ≤ (tm.step c).workTapePos j ∧ (tm.step c).workTapePos j ≤ _
        rw [hstep]
        have := workTapePos_of_stacks hs j
        have := hH j
        simp [Action.apply, jump]; omega
  | halt =>
    have hstep := step_eq M start initial hq
    rw [tr] at hstep
    refine ⟨1, le_rfl, ?_, fun τ hτ j => ?_⟩
    · change Represents M ⟨none, v, p, S, o⟩ (tm.step c)
      rw [hstep]
      exact ⟨rfl, by simpa [Action.apply, jump] using hp, jump_stacks _ hs,
        by simpa [Action.apply, jump] using ho⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hτ with rfl | rfl
      · rw [Cslib.Turing.MultiTapeTM.runFrom_zero, workTapePos_of_stacks hs j]
        have := hH j; omega
      · change (-1 : ℤ) ≤ (tm.step c).workTapePos j ∧ (tm.step c).workTapePos j ≤ _
        rw [hstep]
        have := workTapePos_of_stacks hs j
        have := hH j
        simp [Action.apply, jump]; omega

private def cycleBound [Fintype Λ] : ℕ := Finset.univ.sup fun l => cost (M l)

private def maxPush [Fintype Λ] : ℕ := Finset.univ.sup fun l => pushDepth (M l)

private theorem run_within [Fintype Λ] {input : List Bool} {H n : ℕ} {d e : LSCfg k Λ σ input}
    (h : LSRunWithin M H n d e) (c : Cfg k Bool (Control k Λ σ) input)
    (hc : Represents M d c) :
    ∃ t ≤ cycleBound M * n,
      let f := (machine M start initial).runFrom c t
      Represents M e f ∧
      ∀ τ ≤ t, ∀ j, (-1 : ℤ) ≤ ((machine M start initial).runFrom c τ).workTapePos j ∧
        ((machine M start initial).runFrom c τ).workTapePos j ≤ (H + maxPush M : ℤ) := by
  let tm := machine M start initial
  change ∃ t ≤ cycleBound M * n, Represents M e (tm.runFrom c t) ∧
    ∀ τ ≤ t, ∀ j, (-1 : ℤ) ≤ (tm.runFrom c τ).workTapePos j ∧
      (tm.runFrom c τ).workTapePos j ≤ (H + maxPush M : ℤ)
  induction n generalizing d c with
  | zero =>
    obtain ⟨rfl, hb⟩ := h
    refine ⟨0, Nat.zero_le _, hc, fun τ hτ j => ?_⟩
    have : τ = 0 := Nat.eq_zero_of_le_zero hτ
    subst this
    rw [Cslib.Turing.MultiTapeTM.runFrom_zero, workTapePos_of_stacks hc.2.2.1 j]
    have := hb 0 le_rfl j
    simp only [Function.iterate_zero, id_eq] at this
    omega
  | succ n ih =>
    obtain ⟨hstep, hb⟩ := h
    rw [Function.iterate_succ_apply] at hstep
    have hdH : ∀ j, (d.stk j).length ≤ H := fun j => hb 0 (Nat.zero_le _) j
    have hnext : LSRunWithin M H n (step M d) e :=
      ⟨hstep, fun m hm j => by
        have := hb (m + 1) (Nat.succ_le_succ hm) j
        rwa [Function.iterate_succ_apply] at this⟩
    cases hl : d.l with
    | none =>
      have hds : step M d = d := by simp [step, hl]
      rw [hds] at hnext
      obtain ⟨t, ht, hr, hsp⟩ := ih hnext c hc
      exact ⟨t, ht.trans (Nat.mul_le_mul_left _ (Nat.le_succ n)), hr, hsp⟩
    | some l =>
      have hq : c.state = some (.eval (M l) d.var) := by simpa [entry, hl] using hc.1
      obtain ⟨a, ha, hrep, hsp₁⟩ := run_stmt M start initial H (M l) d.var d.inPos d.stk d.out c
        hq hc.2.1 hc.2.2.1 hc.2.2.2 hdH
      have hds : step M d = stepAux (M l) d.var d.inPos d.stk d.out := by simp [step, hl]
      rw [← hds] at hrep
      obtain ⟨b, hb', hrep', hsp₂⟩ := ih hnext (tm.runFrom c a) hrep
      have hcost : cost (M l) ≤ cycleBound M :=
        Finset.le_sup (f := fun l => cost (M l)) (Finset.mem_univ l)
      have hpush : pushDepth (M l) ≤ maxPush M :=
        Finset.le_sup (f := fun l => pushDepth (M l)) (Finset.mem_univ l)
      refine ⟨a + b, ?_, ?_, fun τ hτ j => ?_⟩
      · rw [Nat.mul_succ, Nat.add_comm (cycleBound M * n)]
        exact Nat.add_le_add (ha.trans hcost) hb'
      · rw [MultiTapeTM.runFrom_add]; exact hrep'
      · by_cases hτa : τ ≤ a
        · have := hsp₁ τ hτa j
          omega
        · rw [show τ = a + (τ - a) by omega, MultiTapeTM.runFrom_add]
          exact hsp₂ (τ - a) (by omega) j

-- Finite-state restriction to subtrees occurring in `M`.
private def subtrees : LSStmt k Λ σ → List (LSStmt k Λ σ)
  | s@(.push _ _ t) | s@(.peek _ _ t) | s@(.pop _ _ t) | s@(.readIn _ t) | s@(.moveIn _ t)
  | s@(.emit _ t) | s@(.load _ t) => s :: subtrees t
  | s@(.branch _ t u) => s :: (subtrees t ++ subtrees u)
  | s@(.goto _) | s@(.halt) => [s]

private theorem mem_subtrees_self (s : LSStmt k Λ σ) : s ∈ subtrees s := by
  cases s <;> exact List.mem_cons_self

private theorem subtrees_subset {s t : LSStmt k Λ σ} (h : s ∈ subtrees t) :
    subtrees s ⊆ subtrees t := by
  intro u hu
  induction t <;> simp only [subtrees, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false] at h ⊢ <;> grind [subtrees]

private def Occurs (s : LSStmt k Λ σ) : Prop := ∃ l, s ∈ subtrees (M l)

private def Supported : Control k Λ σ → Prop
  | .eval s _ | .read s _ => Occurs M s

private abbrev Live := {q : Control k Λ σ // Supported M q}

private instance [Finite Λ] : Finite {s : LSStmt k Λ σ // Occurs M s} := by
  let f (p : Σ l : Λ, Fin (subtrees (M l)).length) : {s // Occurs M s} :=
    ⟨(subtrees (M p.1))[p.2.val], ⟨p.1, List.getElem_mem _⟩⟩
  apply Finite.of_surjective f
  rintro ⟨s, l, hl⟩
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hl
  exact ⟨⟨l, ⟨i, hi⟩⟩, Subtype.ext he⟩

private instance [Finite Λ] [Finite σ] : Finite (Live M) := by
  let f : Bool × {s : LSStmt k Λ σ // Occurs M s} × σ → Live M
    | (false, s, v) => ⟨.eval s.val v, s.property⟩
    | (true, s, v) => ⟨.read s.val v, s.property⟩
  apply Finite.of_surjective f
  rintro ⟨q, hq⟩
  cases q with
  | eval s v => exact ⟨(false, ⟨s, hq⟩, v), rfl⟩
  | read s v => exact ⟨(true, ⟨s, hq⟩, v), rfl⟩

private theorem tr_closed {q : Control k Λ σ} (hq : Supported M q)
    (a : Option Bool) (w : Fin k → Option Bool) {r : Control k Λ σ}
    (hr : (tr M q a w).state = some r) : Supported M r := by
  cases q with
  | eval s v =>
    have hsub {t : LSStmt k Λ σ} (ht : t ∈ subtrees s) : Occurs M t := by
      obtain ⟨l, hl⟩ := hq; exact ⟨l, subtrees_subset hl ht⟩
    cases s with
    | push _ _ t | readIn _ t | moveIn _ t | emit _ t | load _ t =>
      simp only [tr, jump, Option.some.injEq] at hr; subst r
      exact hsub (by simp [subtrees, mem_subtrees_self])
    | peek _ _ _ | pop _ _ _ =>
      simp only [tr, Option.some.injEq] at hr; subst r; exact hq
    | branch f t u =>
      simp only [tr, jump, Option.some.injEq] at hr; subst r
      apply hsub; cases f v <;> simp [subtrees, mem_subtrees_self]
    | goto f =>
      simp only [tr, jump, Option.some.injEq] at hr; subst r
      exact ⟨f v, mem_subtrees_self _⟩
    | halt => simp only [tr, jump] at hr; contradiction
  | read s v =>
    have hsub {t : LSStmt k Λ σ} (ht : t ∈ subtrees s) : Occurs M t := by
      obtain ⟨l, hl⟩ := hq; exact ⟨l, subtrees_subset hl ht⟩
    cases s <;> simp only [tr, jump, Option.some.injEq] at hr <;>
      first | contradiction | (subst r; exact hsub (by simp [subtrees, mem_subtrees_self]))

private def finTr {N : ℕ} (e : Live M ≃ Fin N) (j : Fin N) (a : Option Bool)
    (w : Fin k → Option Bool) : Action k Bool (Fin N) :=
  let q := e.symm j
  let b := tr M q.val a w
  ⟨b.inputTape, b.workTapes, b.output,
    b.state.pmap (fun r h => e ⟨r, h⟩) (fun _ h => tr_closed M q.property a w h)⟩

private def finMachine {N : ℕ} (e : Live M ≃ Fin N) : MultiTapeTM k Bool (Fin N) :=
  MultiTapeTM.ofTr (e ⟨.eval (M start) initial, ⟨start, mem_subtrees_self _⟩⟩) (finTr M e)

private def forgetCfg {N : ℕ} {input : List Bool} (e : Live M ≃ Fin N)
    (c : Cfg k Bool (Fin N) input) : Cfg k Bool (Control k Λ σ) input :=
  c.mapState (Option.map fun j => (e.symm j).val)

private theorem forget_step {N : ℕ} {input : List Bool} (e : Live M ≃ Fin N)
    (c : Cfg k Bool (Fin N) input) :
    forgetCfg M e ((finMachine M start initial e).step c) =
      (machine M start initial).step (forgetCfg M e c) := by
  rw [finMachine, machine, Cslib.Turing.MultiTapeTM.step_ofTr,
    Cslib.Turing.MultiTapeTM.step_ofTr]
  cases h : c.state with
  | none => simp [Cslib.Turing.MultiTapeTM.stepWith, forgetCfg, h]
  | some j =>
    have hj : (forgetCfg M e c).state = some (e.symm j).val := by simp [forgetCfg, h]
    rw [Cslib.Turing.MultiTapeTM.stepWith, h, Cslib.Turing.MultiTapeTM.stepWith, hj]
    apply Cfg.ext
    · unfold finTr
      dsimp only
      have key (q : Option (Control k Λ σ)) (h' : ∀ r, r ∈ q → Supported M r) :
          (q.pmap (fun r hr => e ⟨r, hr⟩) h').map (fun j => (e.symm j).val) = q := by
        cases q <;> simp
      exact key _ _
    · rfl
    · rfl
    · rfl
    · rfl

private theorem forget_run {N : ℕ} (e : Live M ≃ Fin N) (input : List Bool) (t : ℕ) :
    let f := finMachine M start initial e
    let g := machine M start initial
    forgetCfg M e (f.runFrom (f.initCfg input) t) = g.runFrom (g.initCfg input) t := by
  induction t with
  | zero => simp [MultiTapeNTM.initCfg, finMachine, machine, forgetCfg, Cfg.mapState]
  | succ t ih => simp only [MultiTapeTM.runFrom_succ]; rw [forget_step, ih]

-- Main theorem: compile a log-space bounded `LSStmt` program to `LogSpaceComputable`.
theorem to_logSpaceComputable [Finite Λ] [Finite σ]
    (f : List Bool → List Bool) (cH : ℕ) (tBound : ℕ → ℕ)
    (hrun : ∀ input : List Bool,
      ∃ n ≤ tBound input.length, ∃ d : LSCfg k Λ σ input,
        LSRunWithin M (cH * Nat.log 2 (input.length + 1) + cH) n
          (initCfg start initial input) d ∧
        d.l = none ∧ d.out = f input) :
    Cslib.Complexity.Classes.LogSpaceComputable f := by
  let _ : Fintype Λ := Fintype.ofFinite Λ
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (Live M)
  let tm := finMachine M start initial e
  let P := maxPush M
  let C := cycleBound M
  refine ⟨k * (cH + P + 2), fun n => C * tBound n, k, Fin N, inferInstance, tm, fun input => ?_⟩
  obtain ⟨n, hn, d, hls, hhalt, hout⟩ := hrun input
  let H := cH * Nat.log 2 (input.length + 1) + cH
  have hinit : Represents M (initCfg start initial input)
      ((machine M start initial).initCfg input) :=
    ⟨rfl, rfl, fun _ => stackHolds_empty, rfl⟩
  obtain ⟨u, hu, hrep, hsp⟩ := run_within M start initial hls _ hinit
  have hhalt_raw : ((machine M start initial).runFrom
      ((machine M start initial).initCfg input) u).Halted := by
    have := hrep.1
    rw [hhalt] at this
    exact this
  have hsync (τ : ℕ) := forget_run M start initial e input τ
  have hhalt_tm : (tm.runFrom (tm.initCfg input) u).Halted := by
    have hs := congrArg Cfg.state (hsync u)
    rw [hhalt_raw] at hs
    exact Option.map_eq_none_iff.mp hs
  have hout_tm : (tm.runFrom (tm.initCfg input) u).output = f input :=
    (congrArg Cfg.output (hsync u)).trans (hrep.2.2.2.trans hout)
  have hu_le : u ≤ C * tBound input.length := hu.trans (Nat.mul_le_mul_left C hn)
  have htime : tm.RunsInTime input (C * tBound input.length) :=
    (MultiTapeTM.runsInTime_of_halted hhalt_tm).mono hu_le
  have hspace : tm.RunsInSpace input
      (k * (cH + P + 2) * Nat.log 2 (input.length + 1) + k * (cH + P + 2)) := by
    intro p
    let W : Finset ℤ := Finset.Icc (-1 : ℤ) (H + P : ℤ)
    have hcard : W.card = H + P + 2 := by
      have : ((H + P : ℤ) + 1 - (-1 : ℤ)).toNat = H + P + 2 := by omega
      simpa [W, Int.card_Icc] using this
    have hpos : ∀ c ∈ p.toRunPath, ∀ j, c.workTapePos j ∈ W := by
      rintro c ⟨idx, rfl⟩ j
      have hc : p.toRunPath idx = tm.runFrom (tm.initCfg input) idx := by
        rw [MultiTapeTM.runPath_apply_eq_runFrom, p.head_eq]
      rw [hc]
      have hpos_eq : (tm.runFrom (tm.initCfg input) idx).workTapePos j =
          ((machine M start initial).runFrom ((machine M start initial).initCfg input)
            idx).workTapePos j :=
        congrArg (fun x => x.workTapePos j) (hsync idx)
      rw [hpos_eq]
      by_cases hle : (idx : ℕ) ≤ u
      · have hb := hsp idx hle j
        exact Finset.mem_Icc.mpr hb
      · rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega) hhalt_raw]
        exact Finset.mem_Icc.mpr (hsp u le_rfl j)
    have hle := MultiTapeNTM.RunPath.space_le_sum_card p.toRunPath (S := fun _ => W) hpos
    have hsum : (∑ _j : Fin k, W.card) = k * (H + P + 2) := by
      simp [hcard]
    have hbound : k * (H + P + 2) ≤
        k * (cH + P + 2) * Nat.log 2 (input.length + 1) + k * (cH + P + 2) := by
      have : H + P + 2 ≤ (cH + P + 2) * Nat.log 2 (input.length + 1) + (cH + P + 2) := by
        dsimp only [H]
        nlinarith [Nat.zero_le (Nat.log 2 (input.length + 1))]
      calc k * (H + P + 2)
          ≤ k * ((cH + P + 2) * Nat.log 2 (input.length + 1) + (cH + P + 2)) :=
            Nat.mul_le_mul_left k this
        _ = k * (cH + P + 2) * Nat.log 2 (input.length + 1) + k * (cH + P + 2) := by ring
    exact (hle.trans_eq hsum).trans hbound
  exact ⟨⟨u, hhalt_tm, hout_tm⟩, htime, hspace⟩

-- Variant taking `LSReaches`: a finite maximum over inputs of each length supplies `tBound`.
theorem to_logSpaceComputable_reaches [Finite Λ] [Finite σ]
    (f : List Bool → List Bool) (cH : ℕ)
    (hrun : ∀ input : List Bool,
      ∃ d : LSCfg k Λ σ input,
        LSReaches M (cH * Nat.log 2 (input.length + 1) + cH)
          (initCfg start initial input) d ∧
        d.l = none ∧ d.out = f input) :
    Cslib.Complexity.Classes.LogSpaceComputable f := by
  classical
  have hex : ∀ input : List Bool,
      ∃ n, ∃ d : LSCfg k Λ σ input,
        LSRunWithin M (cH * Nat.log 2 (input.length + 1) + cH) n
          (initCfg start initial input) d ∧
        d.l = none ∧ d.out = f input := by
    intro input
    obtain ⟨d, ⟨n, hn⟩, hhalt, hout⟩ := hrun input
    exact ⟨n, d, hn, hhalt, hout⟩
  let tBound (m : ℕ) : ℕ :=
    (Finset.univ : Finset (Fin m → Bool)).sup fun v => (hex (List.ofFn v)).choose
  refine to_logSpaceComputable M start initial f cH tBound fun input => ?_
  let v : Fin input.length → Bool := fun i => input[i]
  have hv : List.ofFn v = input := List.ofFn_getElem
  have hle : (hex (List.ofFn v)).choose ≤ tBound input.length :=
    Finset.le_sup (f := fun u : Fin input.length → Bool => (hex (List.ofFn u)).choose)
      (Finset.mem_univ v)
  rw [hv] at hle
  obtain ⟨d, hls, hhalt, hout⟩ := (hex input).choose_spec
  exact ⟨(hex input).choose, hle, d, hls, hhalt, hout⟩

end Interpreter

end MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePComplete.Internal.LSProgram
