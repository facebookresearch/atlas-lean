/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.ToTM2.Stmt
public import CSLibExt.Computability.Machines.Turing.MultiTape.Basic
public import Mathlib.Data.Fintype.Sum

/-!
# Simulating multi-tape machines by multi-stack machines, step for step

A deterministic machine `tm : Turing.MultiTapeTM k Bool State` of CSLib's model (a read-only
input tape, `k` two-way infinite work tapes and a write-only output tape) is simulated by a
`Turing.TM2` program with one step per step of `tm`. The stacks are `SK k E`:

- `il`, `ir`: the input tape, extended by a blank cell on the left and an end marker on the right
  (`inExt`), split at the head: `il` holds the cells left of the head, nearest first, and `ir` the
  cell under the head and the cells to its right;
- `wl i`, `wr i`: work tape `i`, split at the head in the same way, with blanks below the bottom
  of a stack left implicit;
- `out`: the output tape, reversed;
- `ext e`: further stacks of a host program, which the simulation never touches.

The state of `tm` is kept in the label: at label `ι q` the program runs `simStmt tm ι exit q`,
a single statement that reads the symbols under all heads, takes the action `tm.tr` prescribes,
and jumps to `ι q'` for the next state `q'`, or to `exit` when `tm` halts. The internal state of
the program is a single bit, used as scratch.

`Rep cfg S` says that the stacks `S` represent the configuration `cfg`; one step of the program
preserves it (`sim_step`), so a halting run of `tm` within `n` steps is simulated within `n`
steps (`sim_run`), each stack growing by at most two symbols per step. `sim_decide` specializes
this to a machine started on an input that halts with a one-bit output.

## Main definitions

- `Cslib.Turing.MultiTapeTM.ToTM2.SK`, `SΓ`: the stacks of the simulation and their alphabets.
- `Cslib.Turing.MultiTapeTM.ToTM2.simStmt`: the statement simulating one step.
- `Cslib.Turing.MultiTapeTM.ToTM2.Rep`: stacks representing a configuration.

## Main results

- `sim_step`, `sim_run`, `sim_decide`: the simulation, step for step.

## References

- [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§1.2.1 and
  §1.2.2, Claim 1.11)][arora2007complexity]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Turing.MultiTapeTM.ToTM2

open _root_.Turing Function MetaMathlibExt.TM2Program

/-! ### Stacks and alphabets -/

/-- **Stacks of the simulation.** For $k$ work tapes and a type $E$ of further stacks: the parts
left and right of the head of the input tape, the parts left and right of the head of each work
tape, the output stack, and the further stacks. -/
inductive SK (k : ℕ) (E : Type)
  | il
  | ir
  | wl (i : Fin k)
  | wr (i : Fin k)
  | out
  | ext (e : E)
  deriving DecidableEq

/-- **Input cells.** A cell of the extended input tape: `none` is the end marker after the
input, `some none` the blank before it, and `some (some b)` an input bit $b$. -/
abbrev InSym := Option (Option Bool)

/-- **Alphabets of the simulation.** Input cells on the two input stacks, optional bits (blank or
bit) on the work-tape stacks, bits on the output stack, and the given alphabets on the further
stacks. -/
@[reducible] def SΓ {k : ℕ} {E : Type} (ΓE : E → Type) : SK k E → Type
  | .il => InSym
  | .ir => InSym
  | .wl _ => Option Bool
  | .wr _ => Option Bool
  | .out => Bool
  | .ext e => ΓE e

instance instDecidableEqSΓ {k : ℕ} {E : Type} (ΓE : E → Type) [∀ e, DecidableEq (ΓE e)] :
    ∀ s : SK k E, DecidableEq (SΓ ΓE s)
  | .il => inferInstanceAs (DecidableEq InSym)
  | .ir => inferInstanceAs (DecidableEq InSym)
  | .wl _ => inferInstanceAs (DecidableEq (Option Bool))
  | .wr _ => inferInstanceAs (DecidableEq (Option Bool))
  | .out => inferInstanceAs (DecidableEq Bool)
  | .ext e => inferInstanceAs (DecidableEq (ΓE e))

instance instFintypeSΓ {k : ℕ} {E : Type} (ΓE : E → Type) [∀ e, Fintype (ΓE e)] :
    ∀ s : SK k E, Fintype (SΓ ΓE s)
  | .il => inferInstanceAs (Fintype InSym)
  | .ir => inferInstanceAs (Fintype InSym)
  | .wl _ => inferInstanceAs (Fintype (Option Bool))
  | .wr _ => inferInstanceAs (Fintype (Option Bool))
  | .out => inferInstanceAs (Fintype Bool)
  | .ext e => inferInstanceAs (Fintype (ΓE e))

/-- **Enumerating the stacks.** The stacks of the simulation as the image of a sum type: three
single stacks, two families indexed by the work tapes, and the further stacks. -/
def skOfSum {k : ℕ} {E : Type} : Fin 3 ⊕ Fin k ⊕ Fin k ⊕ E → SK k E
  | .inl 0 => .il
  | .inl 1 => .ir
  | .inl _ => .out
  | .inr (.inl i) => .wl i
  | .inr (.inr (.inl i)) => .wr i
  | .inr (.inr (.inr e)) => .ext e

/-- **Every stack comes from the sum type.** The map from the sum type onto the stacks is
surjective. -/
theorem skOfSum_surjective {k : ℕ} {E : Type} :
    Function.Surjective (skOfSum (k := k) (E := E))
  | .il => ⟨.inl 0, rfl⟩
  | .ir => ⟨.inl 1, rfl⟩
  | .out => ⟨.inl 2, rfl⟩
  | .wl i => ⟨.inr (.inl i), rfl⟩
  | .wr i => ⟨.inr (.inr (.inl i)), rfl⟩
  | .ext e => ⟨.inr (.inr (.inr e)), rfl⟩

instance instFintypeSK {k : ℕ} {E : Type} [DecidableEq E] [Fintype E] : Fintype (SK k E) :=
  Fintype.ofSurjective (skOfSum (k := k) (E := E)) skOfSum_surjective

/-- **Is a simulation stack.** True on the input, work-tape and output stacks, false on the
further stacks. -/
def SK.isSim {k : ℕ} {E : Type} : SK k E → Bool
  | .ext _ => false
  | _ => true

/-- **The simulation stacks, listed.** The input stacks, the work-tape stacks and the output
stack, each once. -/
noncomputable def simKs (k : ℕ) (E : Type) [DecidableEq E] [Fintype E] : List (SK k E) :=
  (Finset.univ : Finset (SK k E)).toList.filter SK.isSim

/-- **The simulation stacks are listed once.** -/
theorem simKs_nodup (k : ℕ) (E : Type) [DecidableEq E] [Fintype E] : (simKs k E).Nodup :=
  (Finset.nodup_toList _).filter _

/-- **Membership in the simulation stacks.** A stack is listed in `simKs k E` exactly when it is a
simulation stack. -/
theorem mem_simKs {k : ℕ} {E : Type} [DecidableEq E] [Fintype E] {s : SK k E} :
    s ∈ simKs k E ↔ s.isSim = true := by
  simp [simKs]

/-! ### Pure effects on the stacks -/

/-- **Moving the input head on the input stacks.** The new contents of the left and right input
stacks after a head move. -/
def inOp : SignType → List InSym → List InSym → List InSym × List InSym
  | .zero, L, R => (L, R)
  | .neg, [], R => ([], R)
  | .neg, x :: L, R => (L, x :: R)
  | .pos, L, some y :: R => (some y :: L, R)
  | .pos, L, R => (L, R)

/-- **Writing on a work-tape stack.** The right part of a work tape after writing an optional
symbol at the head. -/
def wrOp : Option (Option Bool) → List (Option Bool) → List (Option Bool)
  | none, R => R
  | some s, R => s :: R.tail

/-- **Moving a work-tape head.** The new left and right parts of a work tape after a head move. -/
def mvOp : SignType → List (Option Bool) → List (Option Bool) →
    List (Option Bool) × List (Option Bool)
  | .zero, L, R => (L, R)
  | .pos, L, R => (R.head?.getD none :: L, R.tail)
  | .neg, L, R => (L.tail, L.head?.getD none :: R)

/-- **One work tape in one step.** Writing, then moving the head. -/
def tapeOp (wo : Option (Option Bool)) (d : SignType) (L R : List (Option Bool)) :
    List (Option Bool) × List (Option Bool) :=
  mvOp d L (wrOp wo R)

/-- **Emitting an output symbol** on the reversed output stack. -/
def outOp : Option Bool → List Bool → List Bool
  | none, O => O
  | some b, O => b :: O

/-! ### The statements -/

section Stmts

variable {k : ℕ} {E : Type} [DecidableEq E] {ΓE : E → Type} {Λ : Type}

/-- **Stacks of the simulation**, as functions. -/
abbrev Stk (k : ℕ) {E : Type} (ΓE : E → Type) : Type := ∀ s : SK k E, List (SΓ ΓE s)

/-- **Statements of the simulation.** -/
abbrev SStmt (k : ℕ) {E : Type} (ΓE : E → Type) (Λ : Type) : Type :=
  TM2.Stmt (SΓ (k := k) ΓE) Λ Bool

/-- **The input head move as a statement.** -/
noncomputable def inStmt : SignType → SStmt k ΓE Λ → SStmt k ΓE Λ
  | .zero, q => q
  | .neg, q => caseTop .il fun o => match o with
    | none => q
    | some x => popS .il (pushS .ir x q)
  | .pos, q => caseTop .ir fun o => match o with
    | some (some y) => popS .ir (pushS .il (some y) q)
    | _ => q

/-- **Writing on work tape $i$ as a statement.** -/
def writeStmt (i : Fin k) : Option (Option Bool) → SStmt k ΓE Λ → SStmt k ΓE Λ
  | none, q => q
  | some s, q => popS (.wr i) (pushS (.wr i) s q)

/-- **Moving the head of work tape $i$ as a statement.** -/
noncomputable def moveStmt (i : Fin k) : SignType → SStmt k ΓE Λ → SStmt k ΓE Λ
  | .zero, q => q
  | .pos, q => caseTop (.wr i) fun o => popS (.wr i) (pushS (.wl i) (o.getD none) q)
  | .neg, q => caseTop (.wl i) fun o => popS (.wl i) (pushS (.wr i) (o.getD none) q)

/-- **Emitting an output symbol as a statement.** -/
def outStmt : Option Bool → SStmt k ΓE Λ → SStmt k ΓE Λ
  | none, q => q
  | some b, q => pushS .out b q

/-- **Reading the work tapes.** For a list of work tapes, read the symbol under each of their
heads into the assignment `acc`, then continue with `cont` applied to the assignment. -/
noncomputable def readWork : List (Fin k) → (Fin k → Option Bool) →
    ((Fin k → Option Bool) → SStmt k ΓE Λ) → SStmt k ΓE Λ
  | [], acc, cont => cont acc
  | i :: is, acc, cont => caseTop (.wr i) fun o => readWork is (update acc i o.join) cont

variable {State : Type}

/-- **The work-tape part of an action as a statement**, for a list of work tapes. -/
noncomputable def tapesStmt (a : Action k Bool State) : List (Fin k) → SStmt k ΓE Λ →
    SStmt k ΓE Λ
  | [], q => q
  | i :: is, q => writeStmt i (a.workTapes i).1 (moveStmt i (a.workTapes i).2 (tapesStmt a is q))

variable (ι : State → Λ) (exit : Λ)

/-- **The label of a state.** The label `ι q` for a state $q$, and the exit label when the
machine halts. -/
def nextLabel : Option State → Λ
  | none => exit
  | some q => ι q

/-- **An action as a statement.** Move the input head, write and move on every work tape, emit
the output symbol, and jump to the label of the next state. -/
noncomputable def actStmt (a : Action k Bool State) : SStmt k ΓE Λ :=
  inStmt a.inputTape (tapesStmt a (List.finRange k) (outStmt a.output
    (jump (nextLabel ι exit a.state))))

/-- **One step of a multi-tape machine as a statement.** In the state $q$ of the machine
`tm`: read the symbols under the input head and the work heads, then perform the action that
`tm` takes in $q$ on these symbols. -/
noncomputable def simStmt (tm : MultiTapeTM k Bool State) (q : State) : SStmt k ΓE Λ :=
  caseTop .ir fun o => readWork (List.finRange k) (fun _ => none) fun acc =>
    actStmt ι exit (tm.tr q o.join.join acc)

/-! ### Semantics of the statements -/

omit [DecidableEq E] in
private theorem ne_wl_wr {i : Fin k} : (SK.wl i : SK k E) ≠ SK.wr i := by simp

private theorem ind_inStmt (d : SignType) (q : SStmt k ΓE Λ) (S : Stk k ΓE) :
    ∃ S' : Stk k ΓE, S' .il = (inOp d (S .il) (S .ir)).1 ∧ S' .ir = (inOp d (S .il) (S .ir)).2 ∧
      (∀ s, s ≠ .il → s ≠ .ir → S' s = S s) ∧ ∀ c, Ind q S' c → Ind (inStmt d q) S c := by
  cases d with
  | zero => exact ⟨S, rfl, rfl, fun _ _ _ => rfl, fun _ h => h⟩
  | neg =>
    cases hL : S .il with
    | nil =>
      refine ⟨S, by rw [hL]; rfl, rfl, fun _ _ _ => rfl, fun c h => ?_⟩
      refine Ind.caseTop ?_
      rw [hL]
      exact h
    | cons x xs =>
      refine ⟨update (update S .il xs) .ir (x :: S .ir), ?_, ?_, ?_, fun c h => ?_⟩
      · rw [update_of_ne (by simp), update_self]; rfl
      · rw [update_self]; rfl
      · intro s h1 h2
        rw [update_of_ne h2, update_of_ne h1]
      · refine Ind.caseTop ?_
        rw [hL]
        refine Ind.pop (Ind.push ?_)
        rw [hL, update_of_ne (by simp)]
        exact h
  | pos =>
    cases hR : S .ir with
    | nil =>
      refine ⟨S, rfl, by rw [hR]; rfl, fun _ _ _ => rfl, fun c h => ?_⟩
      refine Ind.caseTop ?_
      rw [hR]
      exact h
    | cons x xs =>
      cases x with
      | none =>
        refine ⟨S, rfl, by rw [hR]; rfl, fun _ _ _ => rfl, fun c h => ?_⟩
        refine Ind.caseTop ?_
        rw [hR]
        exact h
      | some y =>
        refine ⟨update (update S .ir xs) .il (some y :: S .il), ?_, ?_, ?_, fun c h => ?_⟩
        · rw [update_self]; rfl
        · rw [update_of_ne (by simp), update_self]; rfl
        · intro s h1 h2
          rw [update_of_ne h1, update_of_ne h2]
        · refine Ind.caseTop ?_
          rw [hR]
          refine Ind.pop (Ind.push ?_)
          rw [hR, update_of_ne (by simp)]
          exact h

private theorem ind_writeStmt (i : Fin k) (wo : Option (Option Bool)) (q : SStmt k ΓE Λ)
    (S : Stk k ΓE) :
    ∃ S' : Stk k ΓE, S' (.wr i) = wrOp wo (S (.wr i)) ∧ (∀ s, s ≠ .wr i → S' s = S s) ∧
      ∀ c, Ind q S' c → Ind (writeStmt i wo q) S c := by
  cases wo with
  | none => exact ⟨S, rfl, fun _ _ => rfl, fun _ h => h⟩
  | some s =>
    refine ⟨update S (.wr i) (s :: (S (.wr i)).tail), by rw [update_self]; rfl,
      fun s' h => update_of_ne h _ _, fun c h => Ind.pop (Ind.push ?_)⟩
    rw [update_self, update_idem]
    exact h

private theorem ind_moveStmt (i : Fin k) (d : SignType) (q : SStmt k ΓE Λ) (S : Stk k ΓE) :
    ∃ S' : Stk k ΓE, S' (.wl i) = (mvOp d (S (.wl i)) (S (.wr i))).1 ∧
      S' (.wr i) = (mvOp d (S (.wl i)) (S (.wr i))).2 ∧
      (∀ s, s ≠ .wl i → s ≠ .wr i → S' s = S s) ∧
      ∀ c, Ind q S' c → Ind (moveStmt i d q) S c := by
  cases d with
  | zero => exact ⟨S, rfl, rfl, fun _ _ _ => rfl, fun _ h => h⟩
  | pos =>
    refine ⟨update (update S (.wr i) (S (.wr i)).tail) (.wl i)
      ((S (.wr i)).head?.getD none :: S (.wl i)), ?_, ?_, ?_, fun c h => ?_⟩
    · rw [update_self]; rfl
    · rw [update_of_ne ne_wl_wr.symm, update_self]; rfl
    · intro s h1 h2
      rw [update_of_ne h1, update_of_ne h2]
    · refine Ind.caseTop (Ind.pop (Ind.push ?_))
      rw [update_of_ne ne_wl_wr]
      exact h
  | neg =>
    refine ⟨update (update S (.wl i) (S (.wl i)).tail) (.wr i)
      ((S (.wl i)).head?.getD none :: S (.wr i)), ?_, ?_, ?_, fun c h => ?_⟩
    · rw [update_of_ne ne_wl_wr, update_self]; rfl
    · rw [update_self]; rfl
    · intro s h1 h2
      rw [update_of_ne h2, update_of_ne h1]
    · refine Ind.caseTop (Ind.pop (Ind.push ?_))
      rw [update_of_ne ne_wl_wr.symm]
      exact h

private theorem ind_tapesStmt (a : Action k Bool State) :
    ∀ (is : List (Fin k)), is.Nodup → ∀ (q : SStmt k ΓE Λ) (S : Stk k ΓE),
    ∃ S' : Stk k ΓE,
      (∀ i ∈ is,
        S' (.wl i) = (tapeOp (a.workTapes i).1 (a.workTapes i).2 (S (.wl i)) (S (.wr i))).1 ∧
        S' (.wr i) = (tapeOp (a.workTapes i).1 (a.workTapes i).2 (S (.wl i)) (S (.wr i))).2) ∧
      (∀ s, (∀ i ∈ is, s ≠ .wl i ∧ s ≠ .wr i) → S' s = S s) ∧
      ∀ c, Ind q S' c → Ind (tapesStmt a is q) S c
  | [], _, q, S => ⟨S, by simp, fun _ _ => rfl, fun _ h => h⟩
  | i :: is, hnd, q, S => by
    have hi : i ∉ is := (List.nodup_cons.1 hnd).1
    obtain ⟨S₁, h₁r, h₁f, h₁⟩ := ind_writeStmt i (a.workTapes i).1
      (moveStmt i (a.workTapes i).2 (tapesStmt a is q)) S
    obtain ⟨S₂, h₂l, h₂r, h₂f, h₂⟩ := ind_moveStmt i (a.workTapes i).2 (tapesStmt a is q) S₁
    obtain ⟨S₃, h₃t, h₃f, h₃⟩ := ind_tapesStmt a is (List.nodup_cons.1 hnd).2 q S₂
    have hS₁l : S₁ (.wl i) = S (.wl i) := h₁f _ ne_wl_wr
    have hfr : ∀ j ∈ is, S₂ (.wl j) = S (.wl j) ∧ S₂ (.wr j) = S (.wr j) := by
      intro j hj
      have hij : j ≠ i := by rintro rfl; exact hi hj
      refine ⟨?_, ?_⟩
      · rw [h₂f _ (by simpa using hij) (by simp), h₁f _ (by simp)]
      · rw [h₂f _ (by simp) (by simpa using hij), h₁f _ (by simpa using hij)]
    refine ⟨S₃, ?_, ?_, fun c h => h₁ c (h₂ c (h₃ c h))⟩
    · intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · have hl : S₃ (.wl j) = S₂ (.wl j) := h₃f _ fun i' hi' =>
          ⟨by simp only [ne_eq, SK.wl.injEq]; rintro rfl; exact hi hi', by simp⟩
        have hr : S₃ (.wr j) = S₂ (.wr j) := h₃f _ fun i' hi' =>
          ⟨by simp, by simp only [ne_eq, SK.wr.injEq]; rintro rfl; exact hi hi'⟩
        rw [hl, hr, h₂l, h₂r, hS₁l, h₁r]
        exact ⟨rfl, rfl⟩
      · rw [(h₃t j hj).1, (h₃t j hj).2, (hfr j hj).1, (hfr j hj).2]
        exact ⟨rfl, rfl⟩
    · intro s hs
      have hs' := hs i (List.mem_cons_self ..)
      rw [h₃f s fun j hj => hs j (List.mem_cons_of_mem _ hj), h₂f s hs'.1 hs'.2, h₁f s hs'.2]

private theorem ind_outStmt (o : Option Bool) (q : SStmt k ΓE Λ) (S : Stk k ΓE) :
    ∃ S' : Stk k ΓE, S' .out = outOp o (S .out) ∧ (∀ s, s ≠ .out → S' s = S s) ∧
      ∀ c, Ind q S' c → Ind (outStmt o q) S c := by
  cases o with
  | none => exact ⟨S, rfl, fun _ _ => rfl, fun _ h => h⟩
  | some b =>
    exact ⟨update S .out (b :: S .out), by rw [update_self]; rfl, fun s h => update_of_ne h _ _,
      fun c h => Ind.push h⟩

private theorem ind_readWork (cont : (Fin k → Option Bool) → SStmt k ΓE Λ) (S : Stk k ΓE)
    (c : TM2.Cfg (SΓ (k := k) ΓE) Λ Bool) :
    ∀ (is : List (Fin k)) (acc : Fin k → Option Bool),
      Ind (cont fun j => if j ∈ is then (S (.wr j)).head?.join else acc j) S c →
      Ind (readWork is acc cont) S c
  | [], acc, h => by simpa [readWork] using h
  | i :: is, acc, h => by
    refine Ind.caseTop (ind_readWork cont S c is _ ?_)
    convert h using 3 with j
    by_cases hj : j ∈ is
    · simp [hj]
    · by_cases hji : j = i
      · subst hji; simp [hj]
      · simp [hj, hji]

end Stmts

/-! ### Representation of configurations -/

/-- **The extended input tape.** The blank cell before the input, the input bits, and the end
marker after them. -/
def inExt (w : List Bool) : List InSym :=
  some none :: (w.map fun b => some (some b)) ++ [none]

private theorem length_inExt (w : List Bool) : (inExt w).length = w.length + 2 := by
  simp [inExt]

/-- **Representation of a work tape.** The lists $L$ and $R$ represent the tape contents $t$
with the head at $h$ when entry $j$ of $R$ (blank beyond its end) is the cell $h + j$ and entry
$j$ of $L$ (blank beyond its end) is the cell $h - 1 - j$. -/
structure TapeRep (L R : List (Option Bool)) (t : ℤ → Option Bool) (h : ℤ) : Prop where
  right : ∀ j : ℕ, R.getD j none = t (h + j)
  left : ∀ j : ℕ, L.getD j none = t (h - 1 - j)

section Rep

variable {k : ℕ} {E : Type} {ΓE : E → Type} {State : Type}

/-- **Stacks representing a configuration.** The input stacks hold the extended input split at
the input head, each pair of work-tape stacks represents its work tape, and the output stack
holds the output reversed. -/
structure Rep {w : List Bool} (cfg : Cfg k Bool State w) (S : Stk k ΓE) : Prop where
  il : S .il = ((inExt w).take cfg.inputPos).reverse
  ir : S .ir = (inExt w).drop cfg.inputPos
  tape : ∀ i, TapeRep (S (.wl i)) (S (.wr i)) (cfg.workTapes i) (cfg.workTapePos i)
  out : S .out = cfg.output.reverse

private theorem getD_tail (l : List (Option Bool)) (j : ℕ) :
    l.tail.getD j none = l.getD (j + 1) none := by
  cases l <;> simp

private theorem head?_getD (l : List (Option Bool)) : l.head?.getD none = l.getD 0 none := by
  cases l <;> simp

private theorem head?_join (l : List (Option Bool)) : l.head?.join = l.getD 0 none := by
  cases l <;> simp

/-- **Writing preserves the representation.** Writing an optional symbol at the head updates the
right part as `wrOp` does and the tape at the head. -/
theorem TapeRep.write {L R : List (Option Bool)} {t : ℤ → Option Bool} {h : ℤ}
    (hr : TapeRep L R t h) (wo : Option (Option Bool)) :
    TapeRep L (wrOp wo R) (wo.elim t (update t h)) h := by
  cases wo with
  | none => exact hr
  | some s =>
    refine ⟨fun j => ?_, fun j => ?_⟩
    · cases j with
      | zero => simp [wrOp]
      | succ j =>
        have := hr.right (j + 1)
        simp only [wrOp, List.getD_cons_succ, getD_tail, Option.elim]
        rw [update_of_ne (by omega)]
        convert this using 2
    · simp only [hr.left, Option.elim]
      rw [update_of_ne (by omega)]

/-- **Moving right preserves the representation.** Moving the head right moves the first cell of the
right part (blank if none) onto the left part. -/
theorem TapeRep.move_pos {L R : List (Option Bool)} {t : ℤ → Option Bool} {h : ℤ}
    (hr : TapeRep L R t h) : TapeRep (R.head?.getD none :: L) R.tail t (h + 1) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have := hr.right (j + 1)
    rw [getD_tail]
    convert this using 2; omega
  · cases j with
    | zero =>
      have := hr.right 0
      rw [List.getD_cons_zero, head?_getD]
      convert this using 2; omega
    | succ j =>
      have := hr.left j
      rw [List.getD_cons_succ]
      convert this using 2; omega

/-- **Moving left preserves the representation.** Moving the head left moves the first cell of the
left part (blank if none) onto the right part. -/
theorem TapeRep.move_neg {L R : List (Option Bool)} {t : ℤ → Option Bool} {h : ℤ}
    (hr : TapeRep L R t h) : TapeRep L.tail (L.head?.getD none :: R) t (h - 1) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · cases j with
    | zero =>
      have := hr.left 0
      rw [List.getD_cons_zero, head?_getD]
      convert this using 2; omega
    | succ j =>
      have := hr.right j
      rw [List.getD_cons_succ]
      convert this using 2; omega
  · have := hr.left (j + 1)
    rw [getD_tail]
    convert this using 2; omega

/-- **Moving preserves the representation.** Moving the head in direction $d$ updates the two parts
as `mvOp d` does and the head position by $d$. -/
theorem TapeRep.move {L R : List (Option Bool)} {t : ℤ → Option Bool} {h : ℤ}
    (hr : TapeRep L R t h) (d : SignType) :
    TapeRep (mvOp d L R).1 (mvOp d L R).2 t (h + (d : ℤ)) := by
  cases d with
  | zero =>
    have e : h + ((SignType.zero : SignType) : ℤ) = h := by
      change h + 0 = h
      omega
    rw [e]
    exact hr
  | pos =>
    have e : h + ((SignType.pos : SignType) : ℤ) = h + 1 := rfl
    rw [e]
    exact hr.move_pos
  | neg =>
    have e : h + ((SignType.neg : SignType) : ℤ) = h - 1 := by
      change h + -1 = h - 1
      omega
    rw [e]
    exact hr.move_neg

private theorem inExt_getElem_zero (w : List Bool) : (inExt w)[0]'(by simp [length_inExt]) =
    some none := rfl

private theorem inExt_getElem_succ (w : List Bool) (j : ℕ) (hj : j < w.length) :
    (inExt w)[j + 1]'(by simp [length_inExt]; omega) = some (some w[j]) := by
  simp only [inExt]
  rw [List.getElem_append_left (by simpa using hj)]
  simp

private theorem inExt_getElem_some (w : List Bool) (j : ℕ) (hj : j < w.length + 1) :
    ∃ y, (inExt w)[j]'(by simp [length_inExt]; omega) = some y := by
  cases j with
  | zero => exact ⟨none, rfl⟩
  | succ j => exact ⟨some w[j], inExt_getElem_succ w j (by omega)⟩

private theorem inExt_getElem_last (w : List Bool) :
    (inExt w)[w.length + 1]'(by simp [length_inExt]) = none := by
  simp [inExt, List.getElem_append_right]

private theorem inOp_rep {w : List Bool} (p : Fin (w.length + 2)) (d : SignType) :
    inOp d (((inExt w).take p).reverse) ((inExt w).drop p) =
      (((inExt w).take (moveInputPos p d)).reverse, (inExt w).drop (moveInputPos p d)) := by
  have hlen := length_inExt w
  cases d with
  | zero => simp [inOp]
  | neg =>
    by_cases hp : p.val = 0
    · have : p = 0 := Fin.ext hp
      subst this
      simp [inOp, moveInputPos]
    · obtain ⟨m, hm⟩ : ∃ m, p.val = m + 1 := ⟨p.val - 1, by omega⟩
      rw [moveInputPos_neg_of_ne_left p (fun e => hp (by simp [e]))]
      simp only [hm, Nat.add_sub_cancel]
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
      simp only [Option.toList_some, List.reverse_append, List.reverse_singleton,
        List.singleton_append, inOp]
      rw [List.drop_eq_getElem_cons (show m < (inExt w).length by omega)]
  | pos =>
    by_cases hp : p.val = w.length + 1
    · have hmv : moveInputPos p .pos = p := by
        rcases p with ⟨pv, hpv⟩
        simp only at hp
        subst hp
        exact moveInputPos_rightBoundary
      rw [hmv, hp, List.drop_eq_getElem_cons (by omega), inExt_getElem_last]
      simp [inOp]
    · have hp' : p.val < w.length + 1 := by omega
      rw [moveInputPos_pos_of_ne_right p hp]
      simp only
      rw [List.drop_eq_getElem_cons (show p.val < (inExt w).length by omega), List.take_add_one,
        List.getElem?_eq_getElem (by omega)]
      obtain ⟨y, hy⟩ := inExt_getElem_some w p.val hp'
      rw [hy]
      simp [inOp]

private theorem inputSymbol_eq {w : List Bool} (cfg : Cfg k Bool State w) :
    ((inExt w).drop cfg.inputPos).head?.join.join = cfg.inputSymbol := by
  have hlen := length_inExt w
  have hp := cfg.inputPos.isLt
  rw [List.head?_drop, List.getElem?_eq_getElem (by omega)]
  by_cases h0 : cfg.inputPos.val = 0
  · simp only [h0, inExt_getElem_zero]
    exact (inputSymbol_eq_none_of_boundary (Or.inl h0)).symm
  · by_cases h1 : cfg.inputPos.val = w.length + 1
    · simp only [h1, inExt_getElem_last]
      exact (inputSymbol_eq_none_of_boundary (Or.inr h1)).symm
    · obtain ⟨j, hj⟩ : ∃ j, cfg.inputPos.val = j + 1 := ⟨cfg.inputPos.val - 1, by omega⟩
      simp only [hj, inExt_getElem_succ w j (by omega), Option.join_some]
      exact (inputSymbolInner j (by omega) (by omega)).symm

end Rep

/-! ### The simulation -/

section Sim

variable {k : ℕ} {E : Type} [DecidableEq E] {ΓE : E → Type} {Λ : Type} {State : Type}
  (tm : MultiTapeTM k Bool State)
  {ι : State → Λ} {exit : Λ} {M : Λ → SStmt k ΓE Λ}

private theorem length_inOp (d : SignType) (L R : List InSym) :
    (inOp d L R).1.length ≤ L.length + 1 ∧ (inOp d L R).2.length ≤ R.length + 1 := by
  rcases d with _ | _ | _ <;> rcases L with _ | ⟨x, L⟩ <;> rcases R with _ | ⟨_ | y, R⟩ <;>
    simp [inOp] <;> omega

private theorem length_tapeOp (wo : Option (Option Bool)) (d : SignType)
    (L R : List (Option Bool)) :
    (tapeOp wo d L R).1.length ≤ L.length + 2 ∧ (tapeOp wo d L R).2.length ≤ R.length + 2 := by
  rcases wo with _ | s <;> rcases d with _ | _ | _ <;> rcases L with _ | ⟨x, L⟩ <;>
    rcases R with _ | ⟨y, R⟩ <;> simp [tapeOp, wrOp, mvOp] <;> omega

/-- **One simulated step.** Let the program $M$ run `simStmt tm ι exit q` at every label `ι q`.
If the stacks $S$ represent a configuration in the state $q$, then one step of $M$ from label
`ι q` leads, with the state false, to the label of the next state of the machine (the exit label
if it halts) and stacks representing the next configuration; the further stacks are unchanged
and every stack grows by at most two symbols. -/
theorem sim_step (hM : ∀ q, M (ι q) = simStmt ι exit tm q) {w : List Bool}
    (cfg : Cfg k Bool State w) {q : State} (hq : cfg.state = some q) (S : Stk k ΓE)
    (hS : Rep cfg S) :
    ∃ S' : Stk k ΓE, Rep (tm.step cfg) S' ∧ (∀ e, S' (.ext e) = S (.ext e)) ∧
      (∀ s, (S' s).length ≤ (S s).length + 2) ∧
      ∀ v, Run M 1 ⟨some (ι q), v, S⟩
        ⟨some (nextLabel ι exit (tm.step cfg).state), false, S'⟩ := by
  set a := tm.tr q cfg.inputSymbol cfg.workTapeSymbols with ha
  have hstep : tm.step cfg = a.apply cfg := MultiTapeTM.step_of_state hq
  obtain ⟨S₁, h₁l, h₁r, h₁f, h₁⟩ := ind_inStmt (Λ := Λ) a.inputTape
    (tapesStmt a (List.finRange k) (outStmt a.output (jump (nextLabel ι exit a.state)))) S
  obtain ⟨S₂, h₂t, h₂f, h₂⟩ := ind_tapesStmt a (List.finRange k) (List.nodup_finRange k)
    (outStmt a.output (jump (nextLabel ι exit a.state))) S₁
  obtain ⟨S₃, h₃o, h₃f, h₃⟩ := ind_outStmt a.output (jump (nextLabel ι exit a.state)) S₂
  have hfr₂ : ∀ s, (∀ i, s ≠ .wl i ∧ s ≠ .wr i) → S₂ s = S₁ s :=
    fun s hs => h₂f s fun i _ => hs i
  have hS₁w : ∀ i, S₁ (.wl i) = S (.wl i) ∧ S₁ (.wr i) = S (.wr i) :=
    fun i => ⟨h₁f _ (by simp) (by simp), h₁f _ (by simp) (by simp)⟩
  have hil : S₃ .il = S₁ .il := by rw [h₃f _ (by simp), hfr₂ _ (fun i => by simp)]
  have hir : S₃ .ir = S₁ .ir := by rw [h₃f _ (by simp), hfr₂ _ (fun i => by simp)]
  have hout : S₃ .out = outOp a.output (S .out) := by
    rw [h₃o, hfr₂ _ (fun i => by simp), h₁f _ (by simp) (by simp)]
  have hwl : ∀ i, S₃ (.wl i) =
      (tapeOp (a.workTapes i).1 (a.workTapes i).2 (S (.wl i)) (S (.wr i))).1 := fun i => by
    rw [h₃f _ (by simp), (h₂t i (List.mem_finRange i)).1, (hS₁w i).1, (hS₁w i).2]
  have hwr : ∀ i, S₃ (.wr i) =
      (tapeOp (a.workTapes i).1 (a.workTapes i).2 (S (.wl i)) (S (.wr i))).2 := fun i => by
    rw [h₃f _ (by simp), (h₂t i (List.mem_finRange i)).2, (hS₁w i).1, (hS₁w i).2]
  refine ⟨S₃, ?_, ?_, ?_, fun v => Ind.run ?_ v⟩
  · rw [hstep]
    have hin := inOp_rep cfg.inputPos a.inputTape
    rw [← hS.il, ← hS.ir] at hin
    refine ⟨?_, ?_, fun i => ?_, ?_⟩
    · rw [hil, h₁l, hin]; rfl
    · rw [hir, h₁r, hin]; rfl
    · have hwt : (a.apply cfg).workTapes i =
          (a.workTapes i).1.elim (cfg.workTapes i)
            (update (cfg.workTapes i) (cfg.workTapePos i)) := by
        rcases hwo : (a.workTapes i).1 with _ | s <;> simp [Action.apply, hwo]
      have hwp : (a.apply cfg).workTapePos i = cfg.workTapePos i + ((a.workTapes i).2 : ℤ) := rfl
      rw [hwl, hwr, hwt, hwp]
      exact ((hS.tape i).write (a.workTapes i).1).move (a.workTapes i).2
    · rw [hout, hS.out]
      rcases ho : a.output with _ | b <;> simp [Action.apply, ho, outOp]
  · intro e
    rw [h₃f _ (by simp), hfr₂ _ (fun i => by simp), h₁f _ (by simp) (by simp)]
  · intro s
    cases s with
    | il => rw [hil, h₁l]; exact (length_inOp _ _ _).1.trans (by omega)
    | ir => rw [hir, h₁r]; exact (length_inOp _ _ _).2.trans (by omega)
    | wl i => rw [hwl]; exact (length_tapeOp _ _ _ _).1
    | wr i => rw [hwr]; exact (length_tapeOp _ _ _ _).2
    | out => rw [hout]; cases a.output <;> simp [outOp]
    | ext e => rw [h₃f _ (by simp), hfr₂ _ (fun i => by simp), h₁f _ (by simp) (by simp)]; omega
  · rw [hM]
    refine Ind.caseTop (ind_readWork _ S _ _ _ ?_)
    have hread : (fun j => if j ∈ List.finRange k then (S (.wr j)).head?.join else none) =
        cfg.workTapeSymbols := by
      funext j
      simp only [List.mem_finRange, ite_true, head?_join]
      have := (hS.tape j).right 0
      simpa [Cfg.workTapeSymbols] using this
    have hin : (S .ir).head?.join.join = cfg.inputSymbol := by
      rw [hS.ir]; exact inputSymbol_eq cfg
    rw [hread, hin, ← ha, hstep]
    exact h₁ _ (h₂ _ (h₃ _ (ind_jump _ _)))

/-- **Simulated runs.** Let the program $M$ run `simStmt tm ι exit q` at every label `ι q`. If the
stacks $S$ represent a configuration $c$ and the run of the machine from $c$ is halted after $n$
steps, then $M$, started at the label of the state of $c$ with the state false, reaches the exit
label within $n$ steps, with the state false and stacks representing the configuration after $n$
steps; the further stacks are unchanged and every stack has grown by at most $2n$ symbols. -/
theorem sim_run (hM : ∀ q, M (ι q) = simStmt ι exit tm q) :
    ∀ (n : ℕ) {w : List Bool} (cfg : Cfg k Bool State w) (S : Stk k ΓE), Rep cfg S →
      (tm.runFrom cfg n).Halted →
      ∃ m ≤ n, ∃ S' : Stk k ΓE, Rep (tm.runFrom cfg n) S' ∧ (∀ e, S' (.ext e) = S (.ext e)) ∧
        (∀ s, (S' s).length ≤ (S s).length + 2 * n) ∧
        Run M m ⟨some (nextLabel ι exit cfg.state), false, S⟩ ⟨some exit, false, S'⟩
  | 0, _, cfg, S, hS, hh => by
    have hst : cfg.state = none := hh
    refine ⟨0, le_rfl, S, hS, fun _ => rfl, fun _ => by omega, ?_⟩
    rw [hst]
    exact Run.zero _
  | n + 1, _, cfg, S, hS, hh => by
    cases hq : cfg.state with
    | none =>
      have hrun : tm.runFrom cfg (n + 1) = cfg := runFrom_of_halted hq (n + 1)
      exact ⟨0, by omega, S, by rw [hrun]; exact hS, fun _ => rfl, fun _ => by omega,
        Run.zero _⟩
    | some q =>
      obtain ⟨S₁, h₁, h₁e, h₁l, r₁⟩ := sim_step tm hM cfg hq S hS
      rw [runFrom_succ'] at hh ⊢
      obtain ⟨m, hm, S', h', he, hl, r⟩ := sim_run hM n (tm.step cfg) S₁ h₁ hh
      refine ⟨1 + m, by omega, S', h', fun e => (he e).trans (h₁e e), fun s => ?_,
        (r₁ false).trans r⟩
      have := hl s; have := h₁l s; omega

omit [DecidableEq E] in
/-- **Initial stacks.** Stacks with the blank cell on the left input stack, the input bits
followed by the end marker on the right input stack, and every work-tape stack and the output
stack empty represent the initial configuration on that input. -/
theorem rep_init (w : List Bool) (S : Stk k ΓE) (hil : S .il = [some none])
    (hir : S .ir = (w.map fun b => some (some b)) ++ [none])
    (hw : ∀ i, S (.wl i) = [] ∧ S (.wr i) = []) (hout : S .out = []) :
    Rep (tm.initCfg w) S where
  il := by rw [hil]; rfl
  ir := by rw [hir]; rfl
  tape i := ⟨fun j => by simp [(hw i).2], fun j => by simp [(hw i).1]⟩
  out := by rw [hout]; rfl

/-- **Simulating a decider.** Let the program $M$ run `simStmt tm ι exit q` at every label
`ι q`, and let the machine, started on the input $w$, be halted after $T$ steps with output the
one bit $b$. Then $M$, started at the label of the initial state with the state false and with
the initial stacks for $w$ (as in `rep_init`), reaches the exit label within $T$ steps, with the
state false, the bit $b$ alone on the output stack, the further stacks unchanged, and every stack
grown by at most $2T$ symbols. -/
theorem sim_decide (hM : ∀ q, M (ι q) = simStmt ι exit tm q) {w : List Bool} {T : ℕ} {b : Bool}
    (hT : (tm.runFrom (tm.initCfg w) T).Halted)
    (hout : (tm.runFrom (tm.initCfg w) T).output = [b]) (S : Stk k ΓE)
    (hil : S .il = [some none]) (hir : S .ir = (w.map fun b => some (some b)) ++ [none])
    (hw : ∀ i, S (.wl i) = [] ∧ S (.wr i) = []) (hO : S .out = []) :
    ∃ m ≤ T, ∃ S' : Stk k ΓE, S' .out = [b] ∧ (∀ e, S' (.ext e) = S (.ext e)) ∧
      (∀ s, (S' s).length ≤ (S s).length + 2 * T) ∧
      Run M m ⟨some (ι tm.q₀), false, S⟩ ⟨some exit, false, S'⟩ := by
  obtain ⟨m, hm, S', h', he, hl, r⟩ :=
    sim_run tm hM T (tm.initCfg w) S (rep_init tm w S hil hir hw hO) hT
  refine ⟨m, hm, S', ?_, he, hl, r⟩
  rw [h'.out, hout]
  rfl

end Sim

end Cslib.Turing.MultiTapeTM.ToTM2
