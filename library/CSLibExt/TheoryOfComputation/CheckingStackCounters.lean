/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.Language
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Logic.Relation

/-!
# Checking stack automata with reversal-bounded counters

Machines with a finite control, an input word between two end-markers, one checking stack and
finitely many counters. A checking stack is written first and read afterwards: while writing, the
machine may push a symbol or leave the stack as it is; once it moves its stack head, it may move
the head up and down over the written symbols and look at them, but it never writes again. A
counter holds a natural number that the machine increments, decrements or leaves as it is, and
tests for zero. Each counter may switch between an increasing and a decreasing phase at most as
often as the reversal bound in the machine description allows; a computation that would exceed the
bound has no next step.

## Main definitions

* `CheckingStackCountersWanted.Machine`, `CheckingStackCountersWanted.Configuration` and
  `CheckingStackCountersWanted.Step`: the machine descriptions, their configurations and one
  legal step, with the stack and counter steps `Stack.Step` and `Counter.Step`.
* `CheckingStackCountersWanted.Accepts` and `CheckingStackCountersWanted.language`: acceptance
  by a finite computation from the initial configuration that ends in a final state.
* `CheckingStackCountersWanted.NCSACM`, `DCSACM`, `NCSA`, `DCSA` and `TwoDCM`: the one-way
  nondeterministic and deterministic classes, their counter-free cases and the two-way
  deterministic counter machines without stack.
* `CheckingStackCountersWanted.membershipProblem` and `emptinessProblem`: the membership and
  emptiness problems of a class.
* `CheckingStackCountersWanted.checkingStackCounterAutomata`: the model `Model` that these
  definitions specify, each of its fields given by the definition of the same name.

## Implementation notes

* Alphabets, stack alphabets and state sets are `Fin a`, `Fin g` and `Fin q`, so they are finite;
  the source's store alphabet is infinite, and each machine uses finitely many of its symbols.
* The source restricts the sequences of store instructions of an accepting computation by an
  instruction language for each store: pushes and stays followed by head moves for the checking
  stack, and at most $l$ changes of direction for an $l$-reversal-bounded counter. Here the stack
  records whether reading has begun, and each counter records its last nonzero direction and its
  number of reversals, so each step checks these conditions as the computation proceeds.
* The input head starts on the first letter, at position $1$ of the marked word, as in the
  source. A machine may accept without ever reading its stack.

## References

* [O. H. Ibarra and I. McQuillan, *Variations of checking stack automata: obtaining unexpected
  decidability properties* (Section 2)][ibarra2019variations], arXiv:1705.09732v2.
-/

@[expose] public section

namespace CheckingStackCountersWanted

open scoped Computability

/-- A finite alphabet with distinct bottom/left and top/right markers. -/
inductive Marked (α : Type) where
  | bottom
  | letter (symbol : α)
  | top
  deriving DecidableEq

/-- The marked word, with positions counted from the left marker at zero. -/
def markedWord {α : Type} (w : List α) : List (Marked α) :=
  .bottom :: w.map Marked.letter ++ [.top]

/-- Unit movement on a natural-valued head or counter; decrementing zero is undefined. -/
def move (d : SignType) (n : ℕ) : Option ℕ :=
  match d with
  | .neg => if n = 0 then none else some (n - 1)
  | .zero => some n
  | .pos => some (n + 1)

/-- Checking-stack instructions: writing push/stay, followed by read-only down/stay/up. -/
inductive StackInstruction (γ : Type) where
  | push (symbol : γ)
  | keep
  | read (direction : SignType)
  deriving DecidableEq

/-- A checking stack: its written contents (a word over the stack alphabet), the position of its
head (0 scans the bottom marker, the contents length + 1 the top marker), and whether reading mode
has begun. As with the source's ↓ marker, the head scans the symbol immediately to its left. -/
structure Stack (γ : Type) where
  /-- The written contents, a word over the stack alphabet whose last letter is the top. -/
  contents : List γ
  /-- The position of the head: `0` scans the bottom marker, the contents length + 1 the top
  marker. -/
  head : ℕ
  /-- Whether reading mode has begun. -/
  reading : Bool
  deriving DecidableEq

/-- Writing is at the end of the contents; reading includes the two boundary markers. -/
def Stack.Valid {γ : Type} (s : Stack γ) : Prop :=
  s.head ≤ s.contents.length + 1 ∧ (s.reading = false → s.head = s.contents.length)

/-- One stack instruction, with irreversible entry into reading mode. -/
def Stack.Step {γ : Type} (s : Stack γ) (i : StackInstruction γ) (t : Stack γ) : Prop :=
  s.Valid ∧ t.Valid ∧
    match i with
    | .push x => s.reading = false ∧ t = ⟨s.contents ++ [x], s.head + 1, false⟩
    | .keep => s.reading = false ∧ t = s
    | .read d => t.contents = s.contents ∧ t.reading = true ∧ move d s.head = some t.head

/-- Counter value and the history needed to check the instruction language. Neutral steps
retain the last nonzero direction and do not count as reversals. -/
structure Counter where
  /-- The value of the counter. -/
  value : ℕ
  /-- The direction of the last step that was not neutral, and `0` before the first such step. -/
  lastDirection : SignType
  /-- The number of reversals so far. -/
  reversals : ℕ
  deriving DecidableEq

/-- One counter instruction respecting the machine-supplied bound. -/
def Counter.Step (l : ℕ) (c : Counter) (d : SignType) (c' : Counter) : Prop :=
  move d c.value = some c'.value ∧
    c'.lastDirection = (if d = .zero then c.lastDirection else d) ∧
    c'.reversals = c.reversals +
      (if d ≠ .zero ∧ c.lastDirection ≠ .zero ∧ d ≠ c.lastDirection then 1 else 0) ∧
    c.reversals ≤ l ∧ c'.reversals ≤ l

/-- A transition observes only finite control, input/stack symbols, and counter zero tests. -/
structure Rule (a g q k : ℕ) where
  /-- The state in which the rule applies. -/
  state : Fin q
  /-- The marked input symbol under the input head. -/
  inputSymbol : Marked (Fin a)
  /-- The marked stack symbol under the stack head. -/
  stackSymbol : Marked (Fin g)
  /-- For each counter, whether its value is zero. -/
  zeroTests : Fin k → Bool
  /-- The state after the step. -/
  nextState : Fin q
  /-- The instruction for the checking stack. -/
  stackInstruction : StackInstruction (Fin g)
  /-- The direction for each counter: decrement, neutral or increment. -/
  counterInstructions : Fin k → SignType
  /-- The movement of the input head: left, stay or right. -/
  inputMove : SignType
  deriving DecidableEq

/-- A finite machine description, including the common reversal bound. Finite alphabets and
finite control are represented by `Fin`; this supplies the source's finiteness conditions. -/
structure Machine (a g k : ℕ) where
  /-- The number of states. -/
  states : ℕ
  /-- The initial state. -/
  initialState : Fin states
  /-- The final states. -/
  finalStates : List (Fin states)
  /-- The bound on the number of reversals of each counter. -/
  reversalBound : ℕ
  /-- The transition rules. -/
  rules : List (Rule a g states k)

/-- An instantaneous description with one input head, one checking stack, and `k` counters. -/
structure Configuration (g q k : ℕ) where
  /-- The current state. -/
  state : Fin q
  /-- The position of the input head in the marked input word, `0` on the left marker. -/
  inputHead : ℕ
  /-- The checking stack. -/
  stack : Stack (Fin g)
  /-- The counters. -/
  counters : Fin k → Counter
  deriving DecidableEq

/-- The source starts on the first input letter (the right marker for an empty word), with
empty stack and zero counters. The left marker is position zero. -/
def initial {a g k : ℕ} (M : Machine a g k) : Configuration g M.states k :=
  ⟨M.initialState, 1, ⟨[], 0, false⟩, fun _ => ⟨0, .zero, 0⟩⟩

/-- A legal step checks the finite transition table and both stores' instruction languages.
The bound restricts this computation, rather than promising anything about other runs. -/
def Step {a g k : ℕ} (M : Machine a g k) (w : List (Fin a))
    (c c' : Configuration g M.states k) : Prop :=
  ∃ r ∈ M.rules,
    r.state = c.state ∧ r.nextState = c'.state ∧
    (markedWord w)[c.inputHead]? = some r.inputSymbol ∧
    (markedWord c.stack.contents)[c.stack.head]? = some r.stackSymbol ∧
    (∀ j, r.zeroTests j = decide ((c.counters j).value = 0)) ∧
    move r.inputMove c.inputHead = some c'.inputHead ∧
    c'.inputHead ≤ w.length + 1 ∧
    c.stack.Step r.stackInstruction c'.stack ∧
    ∀ j, (c.counters j).Step M.reversalBound (r.counterInstructions j) (c'.counters j)

/-- Acceptance by a finite legal computation ending in a final state. The source permits
an empty reading suffix, so acceptance does not require visiting reading mode. -/
def Accepts {a g k : ℕ} (M : Machine a g k) (w : List (Fin a)) : Prop :=
  ∃ c, Relation.ReflTransGen (Step M w) (initial M) c ∧ c.state ∈ M.finalStates

/-- The language accepted by the machine. -/
def language {a g k : ℕ} (M : Machine a g k) : Language (Fin a) :=
  {w | Accepts M w}

/-- One-way input permits stay or right moves only. -/
def OneWay {a g k : ℕ} (M : Machine a g k) : Prop :=
  ∀ r ∈ M.rules, r.inputMove ≠ .neg

/-- The transition relation is a partial function on the observable guard. -/
def Deterministic {a g k : ℕ} (M : Machine a g k) : Prop :=
  ∀ r ∈ M.rules, ∀ s ∈ M.rules,
    r.state = s.state → r.inputSymbol = s.inputSymbol →
    r.stackSymbol = s.stackSymbol → r.zeroTests = s.zeroTests → r = s

/-- One-way nondeterministic checking-stack machines with `k` counters. Each description
contains its own common finite reversal bound. -/
def NCSACM (a g k : ℕ) : Set (Machine a g k) :=
  {M | OneWay M}

/-- The deterministic subclass of `NCSACM(k)`. -/
def DCSACM (a g k : ℕ) : Set (Machine a g k) :=
  {M | M ∈ NCSACM a g k ∧ Deterministic M}

/-- One-way nondeterministic checking-stack machines without counters, that is, NCSACM with
k = 0. -/
def NCSA (a g : ℕ) : Set (Machine a g 0) := NCSACM a g 0

/-- One-way deterministic checking-stack machines without counters, that is, DCSACM with k = 0. -/
def DCSA (a g : ℕ) : Set (Machine a g 0) := DCSACM a g 0

/-- Two-way deterministic counter machines. The unused stack has empty alphabet, is never
changed or read, and exposes only its constant bottom marker; hence it carries no storage. -/
def TwoDCM (a k : ℕ) : Set (Machine a 0 k) :=
  {M | Deterministic M ∧ ∀ r ∈ M.rules,
    r.stackSymbol = .bottom ∧ r.stackInstruction = .keep}

/-- Membership for a class, on a machine belonging to that class and an input word. -/
def membershipProblem {a g k : ℕ} (C : Set (Machine a g k))
    (M : C) (w : List (Fin a)) : Prop := Accepts M.val w

/-- Emptiness for a class, on a machine belonging to that class. -/
def emptinessProblem {a g k : ℕ} (C : Set (Machine a g k)) (M : C) : Prop :=
  language M.val = (∅ : Set (List (Fin a)))

/-- The checking-stack/counter model and its named machine classes. Each component is
specified by the operational definitions, including the decision-problem predicates. -/
structure Model where
  /-- One step of a machine on an input word, from one configuration to another. -/
  step : {a g k : ℕ} → (M : Machine a g k) → List (Fin a) →
    Configuration g M.states k → Configuration g M.states k → Prop
  /-- Acceptance of an input word by a machine. -/
  accepts : {a g k : ℕ} → Machine a g k → List (Fin a) → Prop
  /-- The language of a machine. -/
  acceptedLanguage : {a g k : ℕ} → Machine a g k → Language (Fin a)
  /-- The machines of the class `NCSACM(k)`. -/
  ncsacm : (a g k : ℕ) → Set (Machine a g k)
  /-- The machines of the class `DCSACM(k)`. -/
  dcsacm : (a g k : ℕ) → Set (Machine a g k)
  /-- The machines of the class `NCSA`. -/
  ncsa : (a g : ℕ) → Set (Machine a g 0)
  /-- The machines of the class `DCSA`. -/
  dcsa : (a g : ℕ) → Set (Machine a g 0)
  /-- The machines of the class `2DCM(k)`. -/
  twoDCM : (a k : ℕ) → Set (Machine a 0 k)
  /-- The membership problem of a class, on a machine of the class and an input word. -/
  membership : {a g k : ℕ} → (C : Set (Machine a g k)) → C → List (Fin a) → Prop
  /-- The emptiness problem of a class, on a machine of the class. -/
  emptiness : {a g k : ℕ} → (C : Set (Machine a g k)) → C → Prop
  step_spec : ∀ {a g k : ℕ} (M : Machine a g k) (w : List (Fin a))
    (c c' : Configuration g M.states k), step M w c c' ↔ Step M w c c'
  accepts_spec : ∀ {a g k : ℕ} (M : Machine a g k) (w : List (Fin a)),
    accepts M w ↔ Accepts M w
  language_spec : ∀ {a g k : ℕ} (M : Machine a g k), acceptedLanguage M = language M
  ncsacm_spec : ∀ a g k, ncsacm a g k = NCSACM a g k
  dcsacm_spec : ∀ a g k, dcsacm a g k = DCSACM a g k
  ncsa_spec : ∀ a g, ncsa a g = NCSA a g
  dcsa_spec : ∀ a g, dcsa a g = DCSA a g
  twoDCM_spec : ∀ a k, twoDCM a k = TwoDCM a k
  membership_spec : ∀ {a g k : ℕ} (C : Set (Machine a g k)) (M : C) (w : List (Fin a)),
    membership C M w ↔ membershipProblem C M w
  emptiness_spec : ∀ {a g k : ℕ} (C : Set (Machine a g k)) (M : C),
    emptiness C M ↔ emptinessProblem C M

/-- **Checking stack automata with reversal-bounded counters.** The model consists of
push/stay-only writing followed irreversibly by read-only down/stay/up; natural counters
with increment/decrement and zero guards, subject to the bound in the machine description;
and input movement between end-markers. Its specifications fix finite-computation
acceptance, determinism as a partial transition function, the one-way classes `NCSACM(k)`
and `DCSACM(k)`, their counter-free cases `NCSA` and `DCSA`, the stack-free two-way class
`2DCM(k)`, and the membership and emptiness problems. Alphabet and state finiteness are
encoded by `Fin`, as in the source. Initial input position one and a possibly empty reading
suffix follow its formal definition.

Source: O. H. Ibarra and I. McQuillan, "Variations of checking stack automata: obtaining
unexpected decidability properties", Theoretical Computer Science 738 (2018), 1–12,
doi:10.1016/j.tcs.2018.04.024; arXiv:1705.09732v2, Section 2. Section 3, Lemma 1 and
Proposition 2 use these machine classes and decision problems. -/
def checkingStackCounterAutomata : Model where
  step := Step
  accepts := Accepts
  acceptedLanguage := language
  ncsacm := NCSACM
  dcsacm := DCSACM
  ncsa := NCSA
  dcsa := DCSA
  twoDCM := TwoDCM
  membership := membershipProblem
  emptiness := emptinessProblem
  step_spec _ _ _ _ := Iff.rfl
  accepts_spec _ _ := Iff.rfl
  language_spec _ := rfl
  ncsacm_spec _ _ _ := rfl
  dcsacm_spec _ _ _ := rfl
  ncsa_spec _ _ := rfl
  dcsa_spec _ _ := rfl
  twoDCM_spec _ _ := rfl
  membership_spec _ _ _ := Iff.rfl
  emptiness_spec _ _ := Iff.rfl

end CheckingStackCountersWanted
