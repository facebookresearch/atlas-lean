/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Data.OmegaSequence.Parity
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Fintype.Basic

/-!
# Register transducer synthesis from data-word specifications
-/

@[expose] public section

namespace Cslib.RegisterTransducerSynthesisWanted

/-- A test over the registers $0, \dots, r-1$: a Boolean formula built from the constants
$\top$ and $\bot$ and the atoms $j^=$ and $j^{\neq}$ for each register $j$, with negation,
conjunction and disjunction. For a register valuation $\tau$ and the current datum $d$, the
atom $j^=$ says that register $j$ holds the current datum, $\tau(j) = d$, and $j^{\neq}$ says
that it does not, $\tau(j) \neq d$. -/
inductive Test (r : ℕ) where
  | tru
  | fls
  | eq (register : Fin r)
  | ne (register : Fin r)
  | neg (test : Test r)
  | conj (left right : Test r)
  | disj (left right : Test r)

/-- A data word over a set $\alpha$ of labels and a set $\mathcal D$ of data: an infinite
sequence in $(\alpha \times \mathcal D)^\omega$. -/
abbrev DataWord (α D : Type*) := ωSequence (α × D)

/-- A relational data word over the input labels $\Sigma_i = \{0, \dots, i-1\}$ and the output
labels $\Sigma_o = \{0, \dots, o-1\}$: an infinite sequence of pairs $(x^k_i, x^k_o)$ of an input
letter $x^k_i \in \Sigma_i \times \mathcal D$ and an output letter
$x^k_o \in \Sigma_o \times \mathcal D$, standing for the word $x^1_i x^1_o x^2_i x^2_o \cdots$. -/
abbrev RelationalWord (i o : ℕ) (D : Type*) :=
  ωSequence ((Fin i × D) × (Fin o × D))

/-- The interleaving of a relational word $(x^1_i, x^1_o)(x^2_i, x^2_o)\cdots$: the data word
$x^1_i x^1_o x^2_i x^2_o \cdots$ over the disjoint union $\Sigma_i \sqcup \Sigma_o$ of the input and
output labels, with the inputs at the odd and the outputs at the even positions, counting from
one. -/
def interleave {i o : ℕ} {D : Type*} (w : RelationalWord i o D) :
    DataWord (Fin i ⊕ Fin o) D :=
  ωSequence.mk fun n =>
    if n % 2 = 0 then (Sum.inl (w (n / 2)).1.1, (w (n / 2)).1.2)
    else (Sum.inr (w (n / 2)).2.1, (w (n / 2)).2.2)

/-- A transition $(q, \sigma, \phi, A, q')$ of a register automaton with states $0, \dots, n-1$
and registers $0, \dots, r-1$: a source state $q$, a label $\sigma$, a test $\phi$ over the
registers, a set $A$ of registers in which the current datum is stored, and a target state
$q'$. -/
structure Transition (α : Type*) (n r : ℕ) where
  source : Fin n
  label : α
  guard : Test r
  assign : Finset (Fin r)
  target : Fin n

/-- A register automaton over a set $\alpha$ of labels, with states $0, \dots, n-1$ and registers
$0, \dots, r-1$: an initial state $q_0$, a set $\delta$ of transitions $(q, \sigma, \phi, A, q')$,
each with a source state, a label, a test over the registers, a set of registers to assign and a
target state, a bound $d$, and a priority function $c$ sending each state to a number in
$\{1, \dots, d\}$. -/
structure Automaton (α : Type*) (n r : ℕ) where
  initial : Fin n
  transitions : Set (Transition α n r)
  maxPriority : ℕ
  priority : Fin n → ℕ
  priority_mem : ∀ q, 1 ≤ priority q ∧ priority q ≤ maxPriority

/-- A specification automaton over the input labels $\Sigma_i$ and the output labels $\Sigma_o$:
a register automaton over $\Sigma_i \sqcup \Sigma_o$ whose states are split into input states and
output states, whose initial state is an input state, and each of whose transitions either reads
an input label and goes from an input state to an output state, or reads an output label and
goes from an output state to an input state. -/
structure SpecificationAutomaton (i o : ℕ) where
  states : ℕ
  registers : ℕ
  automaton : Automaton (Fin i ⊕ Fin o) states registers
  inputState : Fin states → Bool
  initial_input : inputState automaton.initial = true
  alternates : ∀ t ∈ automaton.transitions,
    match t.label with
    | .inl _ => inputState t.source = true ∧ inputState t.target = false
    | .inr _ => inputState t.source = false ∧ inputState t.target = true

/-- The two readings of a register automaton: nondeterministic, under which it accepts a data
word when some run on it is accepting, and universal, under which it accepts a data word when
every run on it is accepting. -/
inductive Reading where
  | nondeterministic
  | universal

/-- A specification: a specification automaton together with a reading, nondeterministic or
universal, that fixes the language it defines. -/
abbrev Specification (i o : ℕ) := Reading × SpecificationAutomaton i o

/-- The action of a register transducer on one input: a set $A$ of registers in which it stores
the current datum, an output label $\sigma_o \in \Sigma_o$, an output register $r$ and a target
state $q'$. The output datum is the content of $r$ after the datum is stored. -/
structure Action (o n r : ℕ) where
  assign : Finset (Fin r)
  label : Fin o
  outputRegister : Fin r
  target : Fin n

/-- A complete register transducer with the input labels $\Sigma_i = \{0, \dots, i-1\}$, the output
labels $\Sigma_o = \{0, \dots, o-1\}$, states $Q = \{0, \dots, n-1\}$ with an initial state $q_0$,
and registers $R = \{0, \dots, k-1\}$. Its transition function gives, for every state $q$, input
label $\sigma_i$ and equality profile $P \subseteq R$, an action: a set of registers in which to
store the current datum, an output label, an output register and a target state.

The equality profile of a datum $d$ in a register valuation $\tau$ is the set of registers that
hold $d$. The profile $P$ stands for the test
$\bigwedge_{r \in P} r^= \wedge \bigwedge_{r \notin P} r^{\neq}$. These tests are mutually
exclusive and every valuation and datum satisfy one of them, so a transition function on
profiles is a complete transition function $Q \times \Sigma_i \times \mathrm{Tst}_R \to
2^R \times \Sigma_o \times R \times Q$ whose tests are the profile tests. -/
structure Transducer (i o : ℕ) where
  states : ℕ
  registers : ℕ
  initial : Fin states
  transition : Fin states → Fin i → Finset (Fin registers) →
    Action o states registers

/-- The equality profile of a datum $d$ in a register valuation $\tau$ of the registers
$0, \dots, r-1$: the set $\{j \mid \tau(j) = d\}$ of registers that hold $d$. -/
noncomputable def equalityProfile {r : ℕ} {D : Type*} (τ : Fin r → D) (d : D) :
    Finset (Fin r) := by
  classical
  exact Finset.univ.filter fun j => τ j = d

/-- An implementation: a total function from input data words in
$(\Sigma_i \times \mathcal D)^\omega$ to output data words in $(\Sigma_o \times \mathcal D)^\omega$.
The realizability problem admits only causal implementations, a separate condition. -/
abbrev Implementation (i o : ℕ) (D : Type*) := DataWord (Fin i) D → DataWord (Fin o) D

/-- An implementation $f$ is causal when the $k$-th output letter depends only on the first $k$
input letters, the current one included: if two input words $u$ and $v$ agree at positions
$1, \dots, k$, then $f(u)$ and $f(v)$ agree at position $k$. -/
def Causal {i o : ℕ} {D : Type*} (f : Implementation i o D) : Prop :=
  ∀ u v k, (∀ j ≤ k, u j = v j) → f u k = f v k

/-- The semantics of the synthesis setting over a set $\mathcal D$ of data with a distinguished
datum $d_0$, the input labels $\Sigma_i = \{0, \dots, i-1\}$ and the output labels
$\Sigma_o = \{0, \dots, o-1\}$. It consists of:

- satisfaction of a test by a register valuation $\tau$ and a datum $d$: $\top$ always holds,
  $\bot$ never does, $j^=$ holds when $\tau(j) = d$, $j^{\neq}$ when $\tau(j) \neq d$, and
  negation, conjunction and disjunction are read as usual;
- the update of $\tau$ that stores $d$ in a set $A$ of registers: register $j$ then holds $d$ if
  $j \in A$, and $\tau(j)$ otherwise;
- the runs of a register automaton on a data word $(\sigma_1, d_1)(\sigma_2, d_2)\cdots$:
  infinite sequences of configurations $(q_k, \tau_k)$ that start from the initial state with
  every register holding $d_0$, such that for every $k$ some transition
  $(q_k, \sigma_{k+1}, \phi, A, q_{k+1})$ has $\tau_k, d_{k+1} \models \phi$, and $\tau_{k+1}$
  is $\tau_k$ with $d_{k+1}$ stored in $A$;
- acceptance of a run: the largest priority of a state seen infinitely often along it is even;
- the nondeterministic language of an automaton, the data words with some accepting run, and
  its universal language, the data words all of whose runs are accepting;
- determinism: two distinct transitions with the same source state and label never have tests
  that hold for the same valuation and datum;
- the language of a specification: the relational words whose interleaving is in the
  nondeterministic or the universal language of its automaton, as its reading says;
- the configurations of a register transducer on an input data word: they start from the
  initial state with every register holding $d_0$, and on the $k$-th input $(\sigma, d)$ the
  transducer takes the action that its transition function gives for the current state,
  $\sigma$ and the equality profile of $d$, stores $d$ in the action's registers and moves to the
  action's target state;
- the output function of a transducer: on the $k$-th input it outputs the action's label with
  the content of the action's output register after $d$ is stored;
- the behavior of an implementation $f$: the relational words that pair an input word $w$ with
  $f(w)$, position by position;
- realization: $f$ realizes a specification language $S$ when its behavior is included in $S$;
- $\mathrm{RT}[k]$, the output functions of the transducers with at most $k$ registers, and
  $\mathrm{RT} = \bigcup_k \mathrm{RT}[k]$; different transducers may define the same function;
- the realizability problem $\mathrm{Real}(\mathcal S, \mathcal I)$: for a specification $s$ in a
  class $\mathcal S$, it holds when some causal implementation in $\mathcal I$ realizes the language
  of $s$. -/
structure SynthesisSemantics (D : Type*) (d₀ : D) (i o : ℕ) where
  holds : {r : ℕ} → Test r → (Fin r → D) → D → Prop
  holds_tru : ∀ r τ d, @holds r .tru τ d
  holds_fls : ∀ r τ d, ¬ @holds r .fls τ d
  holds_eq : ∀ r j τ d, @holds r (.eq j) τ d ↔ τ j = d
  holds_ne : ∀ r j τ d, @holds r (.ne j) τ d ↔ τ j ≠ d
  holds_neg : ∀ r φ τ d, @holds r (.neg φ) τ d ↔ ¬ holds φ τ d
  holds_conj : ∀ r φ ψ τ d,
    @holds r (.conj φ ψ) τ d ↔ holds φ τ d ∧ holds ψ τ d
  holds_disj : ∀ r φ ψ τ d,
    @holds r (.disj φ ψ) τ d ↔ holds φ τ d ∨ holds ψ τ d
  update : {r : ℕ} → (Fin r → D) → Finset (Fin r) → D → (Fin r → D)
  update_spec : ∀ r τ A d j, @update r τ A d j = if j ∈ A then d else τ j
  isRun : {α : Type} → {n r : ℕ} → Automaton α n r → DataWord α D →
    (ℕ → Fin n × (Fin r → D)) → Prop
  isRun_spec : ∀ (α : Type) n r (a : Automaton α n r) w γ,
    isRun a w γ ↔ γ 0 = (a.initial, fun _ => d₀) ∧
      ∀ k, ∃ t ∈ a.transitions,
        t.source = (γ k).1 ∧ t.label = (w k).1 ∧
        holds t.guard (γ k).2 (w k).2 ∧
        γ (k + 1) = (t.target, update (γ k).2 t.assign (w k).2)
  accepting : {α : Type} → {n r : ℕ} → Automaton α n r →
    (ℕ → Fin n × (Fin r → D)) → Prop
  accepting_spec : ∀ (α : Type) n r (a : Automaton α n r) γ,
    accepting a γ ↔ ωSequence.ParityEven (ωSequence.mk fun k => a.priority (γ k).1)
  nondeterministicLanguage : {α : Type} → {n r : ℕ} → Automaton α n r →
    Set (DataWord α D)
  nondeterministic_spec : ∀ (α : Type) n r (a : Automaton α n r) w,
    w ∈ nondeterministicLanguage a ↔ ∃ γ, isRun a w γ ∧ accepting a γ
  universalLanguage : {α : Type} → {n r : ℕ} → Automaton α n r →
    Set (DataWord α D)
  universal_spec : ∀ (α : Type) n r (a : Automaton α n r) w,
    w ∈ universalLanguage a ↔ ∀ γ, isRun a w γ → accepting a γ
  deterministic : {α : Type} → {n r : ℕ} → Automaton α n r → Prop
  deterministic_spec : ∀ (α : Type) n r (a : Automaton α n r),
    deterministic a ↔ ∀ t ∈ a.transitions, ∀ u ∈ a.transitions,
      t.source = u.source → t.label = u.label → t ≠ u →
      ∀ τ d, ¬ (holds t.guard τ d ∧ holds u.guard τ d)
  language : Specification i o → Set (RelationalWord i o D)
  language_spec : ∀ s w, w ∈ language s ↔
    match s.1 with
    | .nondeterministic => interleave w ∈ nondeterministicLanguage s.2.automaton
    | .universal => interleave w ∈ universalLanguage s.2.automaton
  configuration : (t : Transducer i o) → DataWord (Fin i) D →
    ℕ → Fin t.states × (Fin t.registers → D)
  configuration_zero : ∀ t w, configuration t w 0 = (t.initial, fun _ => d₀)
  configuration_succ : ∀ t w k,
    let γ := configuration t w k
    let a := t.transition γ.1 (w k).1 (equalityProfile γ.2 (w k).2)
    configuration t w (k + 1) = (a.target, update γ.2 a.assign (w k).2)
  output : Transducer i o → Implementation i o D
  output_spec : ∀ t w k,
    let γ := configuration t w k
    let a := t.transition γ.1 (w k).1 (equalityProfile γ.2 (w k).2)
    output t w k = (a.label, (configuration t w (k + 1)).2 a.outputRegister)
  behavior : Implementation i o D → Set (RelationalWord i o D)
  behavior_spec : ∀ f v, v ∈ behavior f ↔
    ∃ w : DataWord (Fin i) D, v = ωSequence.mk fun k => (w k, f w k)
  realizes : Set (RelationalWord i o D) → Implementation i o D → Prop
  realizes_spec : ∀ S f, realizes S f ↔ behavior f ⊆ S
  RTBounded : ℕ → Set (Implementation i o D)
  RTBounded_spec : ∀ k f, f ∈ RTBounded k ↔
    ∃ t : Transducer i o, t.registers ≤ k ∧ output t = f
  RT : Set (Implementation i o D)
  RT_spec : ∀ f, f ∈ RT ↔ ∃ k, f ∈ RTBounded k
  Real : (S : Set (Specification i o)) → Set (Implementation i o D) →
    {s : Specification i o // s ∈ S} → Prop
  Real_spec : ∀ S I s, Real S I s ↔ ∃ f ∈ I, Causal f ∧ realizes (language s.val) f

/-- Register transducer synthesis from data-word specifications: construct the semantics of
Boolean register tests, finite register automata with even max-parity acceptance under the
nondeterministic and universal readings and mutually exclusive guards for determinism,
alternating specification automata, and complete finite register transducers. Registers
initially contain `d₀`; tests use the current valuation, assignments precede output, and output
is the content of the selected register. The construction includes induced functions and
interleavings, realization by language inclusion, `RT[k]`, their union `RT`, and the
`Real(S, I)` problem for arbitrary specification and implementation classes.

The data domain is countably infinite with an arbitrary distinguished value. Finite
alphabets, states and registers are represented by `Fin` types of their cardinalities;
no nonemptiness is imposed beyond the initial state and the action's output register.
Exact equality profiles give the complete, mutually exclusive tests used to select a
transducer action. Realizability requires causal implementations: the `i`-th output may depend
only on the first `i` inputs, the current one included, as in the semantics `I_T` of register
transducers
(Section 2.3) and the proof of Proposition 3.6; the display defining `f_I` in Section 2.1 reads
`I(x^1_i … x^{i−1}_i)` instead. This is a definition of the synthesis setting, without an
assertion of decidability or an algorithm solving its realizability problem.

Source: Léo Exibard, Emmanuel Filiot and Pierre-Alain Reynier, "Synthesis of Data Word
Transducers", Logical Methods in Computer Science 17(1), paper 22 (2021),
DOI: 10.23638/LMCS-17(1:22)2021; arXiv:1905.03538v5, Sections 1–2. -/
public def_wanted register_transducer_synthesis_wanted
    (D : Type*) [Countable D] [Infinite D] (d₀ : D) (i o : ℕ) :
    SynthesisSemantics D d₀ i o

end Cslib.RegisterTransducerSynthesisWanted
