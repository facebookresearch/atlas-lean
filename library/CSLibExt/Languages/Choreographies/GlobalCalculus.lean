/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Store interfaces adapted from:

`Cslib/Languages/Mech/LocalComputation.lean` (CSLib, `22b39634cb3dc80d829683ad1f65c5680b722309`).
Copyright (c) 2026 Fabrizio Montesi. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Fabrizio Montesi
-/

module

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Languages.Mech.Common.GlobalStore
public import Mathlib.Data.Finset.Basic

/-!
# The global calculus of choreographies

A single term describes both parties to each interaction. Session initiation binds a channel;
recursion binds a process variable. These binders extend separate name spaces by `Option`,
so α-equivalent terms have the same representation. The global store and its operation for
updating one located variable come from `Cslib.Mech`.

## References

* [M. Carbone, D. Grohmann, T. T. Hildebrandt and H. A. López, *A Logic for Choreographies*
  (§§2.1–2.2, Definition 2.1 and Table 1)][carbone2011logic].
-/

@[expose] public section

namespace Cslib.Mech

/-- The global calculus uses a single value type for every local variable. -/
abbrev LocalStore (Var Val : Type*) := Var → Val

/-- Each participant has a separate local store of the same type. -/
abbrev GlobalStore (Pid Var Val : Type*) := Pid → LocalStore Var Val

instance {Pid Var Val : Type*} [DecidableEq Pid] [DecidableEq Var] :
    HasSubstitution (GlobalStore Pid Var Val) (Pid × Var) Val where
  subst σ address value :=
    let S : Sig Pid := fun _ ↦ { VarName := Var, VarType := fun _ ↦ Val }
    Sig.Store.write (S := S) σ address.1 ⟨address.2, rfl⟩ value

end Cslib.Mech

namespace Cslib.GlobalCalculus

open Mech

universe u v

/-- Choreographies with expression syntax `E`, session names `K` and process variables `X`.
At top level both name spaces are `ℕ`, as are the separate alphabets of participants,
services, store variables and branch labels. Under `init` (respectively `mu`), `none` denotes
its bound channel (respectively process variable) and `some` refers outside it. In `com` the
receiver's variable `y` is a store address, not a binder. A choice gives a continuation for
each label in its finite set, with no ordering of the alternatives.

Source: [M. Carbone et al., *A Logic for Choreographies* (§2.1, Definition 2.1;
§5, proof of Theorem 5.8 for finiteness of syntax)][carbone2011logic]. -/
inductive Term (E : Type u) : Type → Type → Type (max 1 u) where
  | nil {K X} : Term E K X
  | init {K X} (A B a : ℕ) (body : Term E (Option K) X) : Term E K X
  | com {K X} (A B : ℕ) (k : K) (e : E) (y : ℕ) (next : Term E K X) : Term E K X
  | choice {K X} (A B : ℕ) (k : K) (I : Finset ℕ) (branches : I → Term E K X) : Term E K X
  | par {K X} (left right : Term E K X) : Term E K X
  | cond {K X} (A : ℕ) (e : E) (yes no : Term E K X) : Term E K X
  | var {K X} (x : X) : Term E K X
  | mu {K X} (body : Term E K (Option X)) : Term E K X

variable {E : Type u} {V : Type v}

/-- Rename free channels and process variables, preserving both kinds of bound names. -/
def Term.rename {K X L Y : Type} (f : K → L) (g : X → Y) : Term E K X → Term E L Y
  | .nil => .nil
  | .init A B a c => .init A B a (c.rename (Option.map f) g)
  | .com A B k e y c => .com A B (f k) e y (c.rename f g)
  | .choice A B k I cs => .choice A B (f k) I (fun i => (cs i).rename f g)
  | .par c d => .par (c.rename f g) (d.rename f g)
  | .cond A e c d => .cond A e (c.rename f g) (d.rename f g)
  | .var x => .var (g x)
  | .mu c => .mu (c.rename f (Option.map g))

/-- Simultaneously replace the free process variables. Under a session binder the images
are weakened in the channel space; under recursion they are weakened in the variable space
and the new variable maps to itself. -/
def Term.subst {K X Y : Type} (s : X → Term E K Y) : Term E K X → Term E K Y
  | .nil => .nil
  | .init A B a c => .init A B a (c.subst fun x => (s x).rename some id)
  | .com A B k e y c => .com A B k e y (c.subst s)
  | .choice A B k I cs => .choice A B k I (fun i => (cs i).subst s)
  | .par c d => .par (c.subst s) (d.subst s)
  | .cond A e c d => .cond A e (c.subst s) (d.subst s)
  | .var x => s x
  | .mu c => .mu (c.subst fun x => x.elim (.var none) fun y => (s y).rename id some)

/-- The channel `h` does not occur free, including in any branch or continuation. -/
def Term.Fresh {K X : Type} (h : K) : Term E K X → Prop
  | .nil | .var _ => True
  | .init _ _ _ c => c.Fresh (some h)
  | .com _ _ k _ _ c => h ≠ k ∧ c.Fresh h
  | .choice _ _ k _ cs => h ≠ k ∧ ∀ i, (cs i).Fresh h
  | .par c d | .cond _ _ c d => c.Fresh h ∧ d.Fresh h
  | .mu c => c.Fresh h

/-- Structural congruence is the least equivalence compatible with every constructor in
which parallel composition forms a commutative monoid with unit `nil` and a recursive term
agrees with its capture-avoiding unfolding. α-conversion is represented by equality.

Source: [M. Carbone et al., *A Logic for Choreographies*
(§2.1, after Definition 2.1)][carbone2011logic]. -/
inductive Cong : {K X : Type} → Term E K X → Term E K X → Prop where
  | refl {K X} (c : Term E K X) : Cong c c
  | symm {K X} {c d : Term E K X} : Cong c d → Cong d c
  | trans {K X} {c d t : Term E K X} : Cong c d → Cong d t → Cong c t
  | comm {K X} (c d : Term E K X) : Cong (.par c d) (.par d c)
  | assoc {K X} (c d t : Term E K X) : Cong (.par (.par c d) t) (.par c (.par d t))
  | unit {K X} (c : Term E K X) : Cong (.par c .nil) c
  | unfold {K X} (c : Term E K (Option X)) : Cong (.mu c) (c.subst fun x => x.elim (.mu c) .var)
  | init {K X A B a} {c d : Term E (Option K) X} :
      Cong c d → Cong (.init A B a c) (.init A B a d)
  | com {K X A B k e y} {c d : Term E K X} :
      Cong c d → Cong (.com A B k e y c) (.com A B k e y d)
  | choice {K X A B k} {I : Finset ℕ} {cs ds : I → Term E K X} :
      (∀ i, Cong (cs i) (ds i)) → Cong (.choice A B k I cs) (.choice A B k I ds)
  | par {K X} {c c' d d' : Term E K X} :
      Cong c c' → Cong d d' → Cong (.par c d) (.par c' d')
  | cond {K X A e} {c c' d d' : Term E K X} :
      Cong c c' → Cong d d' → Cong (.cond A e c d) (.cond A e c' d')
  | mu {K X} {c d : Term E K (Option X)} : Cong c d → Cong (.mu c) (.mu d)

/-- The three observations: opening a service with a fresh session, communicating on a
session, and selecting a branch. In Table 1, G-INIT displays the binder `k` on the label
but replaces it by a fresh `h` in the continuation. Here the label records the allocated
name `h` itself, matching the channel used in the continuation.

Source: [M. Carbone et al., *A Logic for Choreographies* (§2.2, Table 1)][carbone2011logic]. -/
inductive Label where
  | init (A B a h : ℕ)
  | com (A B k : ℕ)
  | sel (A B k l : ℕ)
  deriving DecidableEq

/-- An initiation must allocate a name fresh also for the surrounding choreography.
The other two kinds of action allocate nothing. -/
def Label.Fresh (c : Term E ℕ ℕ) : Label → Prop
  | .init _ _ _ h => c.Fresh h
  | .com .. | .sel .. => True

/-- Local expression evaluation reads only the store at the evaluating participant.
`none` means there is no result. The two Boolean values in `V` are distinguished by
`bool`; the expression language is otherwise unspecified. Equality of evaluated values
is decidable, as used for expression comparisons in the global logic.

Source: [M. Carbone et al., *A Logic for Choreographies* (§§2.1–2.2 and §3.1)][carbone2011logic]. -/
structure Evaluation (E : Type u) (V : Type v) where
  eval : LocalStore ℕ V → E → Option V
  bool : Bool ↪ V
  decEq : DecidableEq V

/-- A global store, indexed by participant and then variable, paired with a choreography.

Source: [M. Carbone et al., *A Logic for Choreographies* (§2.2)][carbone2011logic]. -/
abbrev Config (E : Type u) (V : Type v) := GlobalStore ℕ ℕ V × Term E ℕ ℕ

/-- Labelled steps of the global calculus. Initiation opens the body at a fresh name,
communication writes the sender's result at the receiver, and selection follows the named
branch. A conditional takes its chosen branch's step, not a silent step. Parallel composition
interleaves steps (the right side can move by commutativity). Both endpoints admit
structural congruence.

Table 1 gives the rule scheme. Here G-INIT observes the fresh name `h` as in `Label`, and
freshness means absence from the free session names of the entire source choreography.
The premises for the other parallel component and the unchosen alternative make this
convention explicit; they are not separately printed in G-PAR or G-IfT/G-IfF.

Source: [M. Carbone et al., *A Logic for Choreographies*
(§2.2, Table 1 and Remark 2.3)][carbone2011logic]. -/
inductive Step (ρ : Evaluation E V) : Config E V → Label → Config E V → Prop where
  | init {σ A B a h} {c : Term E (Option ℕ) ℕ} (fresh : c.Fresh (some h)) :
      Step ρ (σ, .init A B a c) (.init A B a h) (σ, c.rename (·.getD h) id)
  | com {σ A B k e y c v} (ev : ρ.eval (σ A) e = some v) :
      Step ρ (σ, .com A B k e y c) (.com A B k) (σ[(B, y) := v], c)
  | choice {σ A B k} {I : Finset ℕ} {cs : I → Term E ℕ ℕ} (i : I) :
      Step ρ (σ, .choice A B k I cs) (.sel A B k i) (σ, cs i)
  | par {σ σ' c c' d l} (move : Step ρ (σ, c) l (σ', c')) (fresh : l.Fresh d) :
      Step ρ (σ, .par c d) l (σ', .par c' d)
  | ifTrue {σ A e c d l t} (ev : ρ.eval (σ A) e = some (ρ.bool true))
      (move : Step ρ (σ, c) l t) (fresh : l.Fresh d) :
      Step ρ (σ, .cond A e c d) l t
  | ifFalse {σ A e c d l t} (ev : ρ.eval (σ A) e = some (ρ.bool false))
      (move : Step ρ (σ, d) l t) (fresh : l.Fresh c) :
      Step ρ (σ, .cond A e c d) l t
  | congr {σ σ' c c' d d' l} (src : Cong c c') (move : Step ρ (σ, c') l (σ', d'))
      (tgt : Cong d' d) : Step ρ (σ, c) l (σ', d)

/-- The global calculus as a CSLib labelled transition system on configurations.

Source: [M. Carbone et al., *A Logic for Choreographies* (§2.2, Table 1)][carbone2011logic]. -/
def lts (ρ : Evaluation E V) : LTS (Config E V) Label := ⟨Step ρ⟩

/- Absence of interaction prefixes is invariant under structural congruence. In particular,
folding a recursive definition cannot turn an inactive branch into an action. -/
private def Quiet {K X : Type} : Term E K X → Prop
  | .nil | .var _ => True
  | .init .. | .com .. | .choice .. => False
  | .par c d | .cond _ _ c d => Quiet c ∧ Quiet d
  | .mu c => Quiet c

private theorem quiet_rename {K X L Y : Type} (c : Term E K X) (f : K → L) (g : X → Y)
    (hc : Quiet c) : Quiet (c.rename f g) := by
  induction c generalizing L Y with
  | nil | var => trivial
  | init | com | choice => exact False.elim hc
  | par _ _ ih jh | cond _ _ _ _ ih jh => exact ⟨ih f g hc.1, jh f g hc.2⟩
  | mu _ ih => exact ih f (Option.map g) hc

private theorem quiet_subst {K X Y : Type} (c : Term E K X) (s : X → Term E K Y) :
    (Quiet (c.subst s) → Quiet c) ∧ ((∀ x, Quiet (s x)) → Quiet c → Quiet (c.subst s)) := by
  induction c generalizing Y with
  | nil | init | com | choice => exact ⟨id, fun _ => id⟩
  | var x => exact ⟨fun _ => trivial, fun hs _ => hs x⟩
  | par _ _ ih jh | cond _ _ _ _ ih jh =>
    exact ⟨fun h => ⟨(ih s).1 h.1, (jh s).1 h.2⟩,
      fun hs h => ⟨(ih s).2 hs h.1, (jh s).2 hs h.2⟩⟩
  | mu _ ih =>
    obtain ⟨back, fwd⟩ := ih (fun x => x.elim (.var none) fun y => (s y).rename id some)
    refine ⟨back, fun hs => fwd ?_⟩
    rintro (_ | y)
    · trivial
    · exact quiet_rename _ id some (hs y)

private theorem quiet_congr {K X : Type} {c d : Term E K X} (h : Cong c d) :
    Quiet c ↔ Quiet d := by
  induction h with
  | refl | init | com | choice => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | comm => exact and_comm
  | assoc => exact and_assoc
  | unit => exact ⟨And.left, fun h => ⟨h, trivial⟩⟩
  | unfold c =>
    obtain ⟨back, fwd⟩ := quiet_subst c (fun x => x.elim (.mu c) .var)
    refine ⟨fun hc => fwd ?_ hc, back⟩
    rintro (_ | x)
    · exact hc
    · trivial
  | par _ _ ih jh | cond _ _ ih jh => exact and_congr ih jh
  | mu _ ih => exact ih

private theorem not_quiet_of_step {ρ : Evaluation E V} {s t : Config E V} {l : Label}
    (h : Step ρ s l t) : ¬Quiet s.2 := by
  induction h with
  | init | com | choice => exact id
  | par _ _ ih | ifTrue _ _ _ ih => exact fun hq => ih hq.1
  | ifFalse _ _ _ ih => exact fun hq => ih hq.2
  | congr src _ _ ih => exact fun hq => ih ((quiet_congr src).mp hq)

/-- A conditional with both branches inactive has no transition, regardless of the guard
or store. Derived here from the labelled rules, including closure under congruence.

Source: [M. Carbone et al., *A Logic for Choreographies* (§2.2, Table 1)][carbone2011logic]. -/
theorem cond_nil_isTerminal (ρ : Evaluation E V) (σ : GlobalStore ℕ ℕ V) (A : ℕ) (e : E) :
    (lts ρ).IsTerminal (σ, .cond A e .nil .nil) :=
  fun _ _ step => not_quiet_of_step step ⟨trivial, trivial⟩

end Cslib.GlobalCalculus
