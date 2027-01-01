/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.InformationFlow.LowEquivalence
public import Mathlib.Data.List.Infix
public import Mathlib.Logic.Relation

@[expose] public section

namespace Cslib.Security.InformationFlow.LowEventKnowledge

abbrev Memory := Nat → Int

/-- Integer expressions with interpreted binary operators. -/
inductive Expr where
  | literal (n : Int)
  | var (x : Nat)
  | binary (op : Int → Int → Int) (left right : Expr)

def Expr.eval (memory : Memory) : Expr → Int
  | .literal n => n
  | .var x => memory x
  | .binary op left right => op (left.eval memory) (right.eval memory)

/-- **Command of the low-event-knowledge language.** The while language, including ordinary
and declassifying assignments. -/
inductive Command where
  | skip
  | assign (x : Nat) (e : Expr)
  | declassify (x : Nat) (e : Expr)
  | seq (first second : Command)
  | ite (guard : Expr) (yes no : Command)
  | while (guard : Expr) (body : Command)

/-- `false` denotes low and `true` high; a projection records exactly the low variables. -/
abbrev LowMemory (Γ : Nat → Bool) := {x : Nat // Γ x = false} → Int

def lowProjection (Γ : Nat → Bool) (memory : Memory) : LowMemory Γ :=
  fun x => memory x.val

/-- Ordinary and declassifying low assignments carry only the updated low projection;
termination has no payload. -/
inductive LowEvent (Γ : Nat → Bool) where
  | write (memory : LowMemory Γ)
  | terminate

def assignmentEvent (Γ : Nat → Bool) (x : Nat) (updated : Memory) :
    Option (LowEvent Γ) :=
  if Γ x = false then some (.write (lowProjection Γ updated)) else none

/-- One small step of a command: `CommandStep Γ c M α c' M'` says that `c` in memory `M`
steps to `c'` in memory `M'` with the optional low event `α`. A step that performs an ordinary
or declassifying assignment to a low variable, possibly in the first part of a sequence, emits
the updated low projection; every other step is silent.
Command steps exclude whole-program termination. Guards use nonzero as true.
High-target declassification is interpreted as a silent store update. -/
inductive CommandStep (Γ : Nat → Bool) :
    Command → Memory → Option (LowEvent Γ) → Command → Memory → Prop where
  | assign (memory : Memory) (x : Nat) (e : Expr) :
      CommandStep Γ (.assign x e) memory
        (assignmentEvent Γ x (Function.update memory x (e.eval memory)))
        .skip (Function.update memory x (e.eval memory))
  | declassify (memory : Memory) (x : Nat) (e : Expr) :
      CommandStep Γ (.declassify x e) memory
        (assignmentEvent Γ x (Function.update memory x (e.eval memory)))
        .skip (Function.update memory x (e.eval memory))
  | seqSkip (memory : Memory) (c : Command) :
      CommandStep Γ (.seq .skip c) memory none c memory
  | seqStep {c c' d : Command} {memory updated : Memory} {event : Option (LowEvent Γ)}
      (h : CommandStep Γ c memory event c' updated) :
      CommandStep Γ (.seq c d) memory event (.seq c' d) updated
  | iteTrue (memory : Memory) (e : Expr) (yes no : Command) (h : e.eval memory ≠ 0) :
      CommandStep Γ (.ite e yes no) memory none yes memory
  | iteFalse (memory : Memory) (e : Expr) (yes no : Command) (h : e.eval memory = 0) :
      CommandStep Γ (.ite e yes no) memory none no memory
  | while (memory : Memory) (e : Expr) (body : Command) :
      CommandStep Γ (.while e body) memory none
        (.ite e (.seq body (.while e body)) .skip) memory

inductive Configuration where
  | running (memory : Memory) (command : Command)
  | terminated (memory : Memory)

/-- **Step of the low-event-knowledge semantics.** The transition relation on configurations:
a running configuration takes a `CommandStep` with its event, and a running whole-program
`skip` steps to the terminated configuration with the same memory, emitting the termination
event.
Only a whole-program `skip` emits termination; no step leaves a terminated configuration. -/
inductive Step (Γ : Nat → Bool) :
    Configuration → Option (LowEvent Γ) → Configuration → Prop where
  | command {c c' : Command} {memory updated : Memory} {event : Option (LowEvent Γ)}
      (h : CommandStep Γ c memory event c' updated) :
      Step Γ (.running memory c) event (.running updated c')
  | terminate (memory : Memory) :
      Step Γ (.running memory .skip) (some .terminate) (.terminated memory)

/-- Finite runs accumulate visible labels in order, omitting silent steps, including zero steps. -/
def Emits (Γ : Nat → Bool) (start : Configuration) (trace : List (LowEvent Γ))
    (finish : Configuration) : Prop :=
  Relation.ReflTransGen
    (fun a b : Configuration × List (LowEvent Γ) =>
      ∃ event, Step Γ a.1 event b.1 ∧ b.2 = a.2 ++ event.toList)
    (start, []) (finish, trace)

/-- Knowledge is ordered by reverse inclusion: fewer possible memories mean more knowledge. -/
def KnowsAtLeast (more less : Set Memory) : Prop := more ⊆ less

/-- The trace language and knowledge sets, with their defining equations. `low₀` represents
the initial low projection; its high values are immaterial by `LowEquiv Γ false`.
The raw-knowledge formula is extended to all finite traces, and hence applies in particular
to every admissible observation in `prefixLanguage`. -/
structure KnowledgeModel (Γ : Nat → Bool) where
  language : Command → Memory → Set (List (LowEvent Γ))
  prefixLanguage : Command → Memory → Set (List (LowEvent Γ))
  raw : Command → Memory → List (LowEvent Γ) → Set Memory
  initial : Command → Memory → Set Memory
  terminationInsensitive : Command → Memory → List (LowEvent Γ) → Set Memory
  language_eq (c : Command) (low₀ : Memory) :
    language c low₀ = {trace | ∃ memory final, LowEquiv Γ false memory low₀ ∧
      Emits Γ (.running memory c) trace (.terminated final)}
  prefixLanguage_eq (c : Command) (low₀ : Memory) :
    prefixLanguage c low₀ = {trace | ∃ complete ∈ language c low₀, trace <+: complete}
  raw_eq (c : Command) (low₀ : Memory) (trace : List (LowEvent Γ)) :
    raw c low₀ trace = {memory | LowEquiv Γ false memory low₀ ∧
      ((∃ final residual, Emits Γ (.running memory c) trace (.running final residual)) ∨
        ∃ final, Emits Γ (.running memory c) trace (.terminated final))}
  initial_eq (c : Command) (low₀ : Memory) :
    initial c low₀ = {memory | LowEquiv Γ false memory low₀ ∧
      ∃ final trace, Emits Γ (.running memory c) trace (.terminated final)}
  terminationInsensitive_eq (c : Command) (low₀ : Memory) (trace : List (LowEvent Γ)) :
    terminationInsensitive c low₀ trace = raw c low₀ trace ∩ initial c low₀
  empty_eq (c : Command) (low₀ : Memory) :
    terminationInsensitive c low₀ [] = initial c low₀

/-- **Attacker knowledge for programs with low events.** For every two-level policy `Γ`,
construct the terminating low-trace language, its prefix closure, raw attacker knowledge,
initial knowledge, and termination-insensitive knowledge specified by `KnowledgeModel Γ`.
Raw knowledge allows finite fragments ending in running or terminated configurations and
does not require eventual termination. Termination-insensitive knowledge is its intersection
with initial knowledge, and equals initial knowledge at the empty observation. Smaller sets
represent greater knowledge, as expressed by `KnowsAtLeast`.

This is the integer-valued while-language instance with interpreted binary operators and
nonzero guards. Ordinary and declassifying low assignments emit the same event carrying only
the updated low projection. High-target declassification uses the silent-update convention
stated in `CommandStep`; it adds no low event. Loop unfolding is silent.

Source: [A. Askarov and A. Sabelfeld, *Gradual Release: Unifying Declassification, Encryption
and Key Release Policies* (§2, Figure 1, “Semantics and low events” and
“Knowledge”)][askarov2007gradual] (not read; unverified). -/
def attackerKnowledge (Γ : Nat → Bool) : KnowledgeModel Γ :=
  let language (c : Command) (low₀ : Memory) : Set (List (LowEvent Γ)) :=
    {trace | ∃ memory final, LowEquiv Γ false memory low₀ ∧
      Emits Γ (.running memory c) trace (.terminated final)}
  let raw (c : Command) (low₀ : Memory) (trace : List (LowEvent Γ)) : Set Memory :=
    {memory | LowEquiv Γ false memory low₀ ∧
      ((∃ final residual, Emits Γ (.running memory c) trace (.running final residual)) ∨
        ∃ final, Emits Γ (.running memory c) trace (.terminated final))}
  let initial (c : Command) (low₀ : Memory) : Set Memory :=
    {memory | LowEquiv Γ false memory low₀ ∧
      ∃ final trace, Emits Γ (.running memory c) trace (.terminated final)}
  { language
    prefixLanguage := fun c low₀ => {trace | ∃ complete ∈ language c low₀, trace <+: complete}
    raw
    initial
    terminationInsensitive := fun c low₀ trace => raw c low₀ trace ∩ initial c low₀
    language_eq := fun _ _ => rfl
    prefixLanguage_eq := fun _ _ => rfl
    raw_eq := fun _ _ _ => rfl
    initial_eq := fun _ _ => rfl
    terminationInsensitive_eq := fun _ _ _ => rfl
    empty_eq := fun c _ => Set.inter_eq_self_of_subset_right fun memory h =>
      ⟨h.1, Or.inl ⟨memory, c, Relation.ReflTransGen.refl⟩⟩ }

end Cslib.Security.InformationFlow.LowEventKnowledge
