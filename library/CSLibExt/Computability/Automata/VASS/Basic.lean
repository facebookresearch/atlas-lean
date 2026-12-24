/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Automata.EpsilonNA.Basic

/-!
# Vector addition systems with states

A $k$-dimensional vector addition system with states ($k$-VASS) is a finite automaton whose
transitions also add an integer vector to $k$ counters, which must stay nonnegative. It reads a
word along a run from its initial configuration, and accepts it when the run ends in a final
configuration: one with a final state (coverability semantics), or one with a final state and
all counters zero (reachability semantics).

## Main definitions

* `Cslib.Automata.VASS.Transition`, `Cslib.Automata.VASS`: transitions, labelled by a letter or
  by $\varepsilon$, and $k$-VASS $(\Sigma, Q, \Delta, q_0, F)$ with $k \ge 1$.
* `VASS.Config`, `VASS.initConfig`, `VASS.toLTS`: configurations $(q, v) \in Q \times \mathbb{N}^k$
  and the steps between them, as a labelled transition system whose labels are the transitions.
* `VASS.Semantics`, `VASS.IsFinal`: the coverability and the reachability semantics.
* `VASS.toεNA`, `VASS.language`: the configuration automaton, with $\varepsilon$-transitions,
  and the language $L(\mathcal{A})$.
* `VASS.IsEpsilonFree`, `VASS.IsDeterministic`: $\varepsilon$-free and deterministic VASS.

## Main results

* `VASS.mem_language_iff`: a word is in $L(\mathcal{A})$ if and only if it is read by a run
  $(q_0, \mathbf{0}) \xrightarrow{t_1} \cdots \xrightarrow{t_n} c$ ending in a final
  configuration.

## Implementation notes

A finite run $c_0 \xrightarrow{t_1} c_1 \cdots \xrightarrow{t_n} c_n$ of a VASS $\mathcal{A}$ is a
multistep transition `A.toLTS.MTr c₀ [t₁, …, tₙ] cₙ` of `VASS.toLTS`, whose labels are the
transitions themselves. Its configurations are determined by $c_0$ and $t_1, \dots, t_n$
(`VASS.toLTS` is deterministic). Since counter values are natural numbers, a step from $(q, v)$
along a transition $t = (q, a, e, q') \in \Delta$ exists exactly when $v + e \in \mathbb{N}^k$.
The language is that of the configuration automaton `VASS.toεNA`, an `εNA.FinAcc` whose steps
forget which transition was taken.

`Cslib.CounterNetsWanted.CounterNet` is the $\varepsilon$-free model with a set of initial states
and coverability acceptance only.

## References

* S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
  *34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18,
  2023, doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector
  addition systems, coverability and reachability semantics, determinism and
  history-determinism via resolvers), with the numbering of that version.
-/

@[expose] public section

namespace Cslib.Automata

/-- **Transition of a vector addition system with states.** A transition of a $k$-dimensional
vector addition system with states, with alphabet $\Sigma$ and states $Q$, is a tuple
$(q, a, e, q') \in Q \times (\Sigma \cup \{\varepsilon\}) \times \mathbb{Z}^k \times Q$ of a
source state $q$, a label $a$, which is a letter of $\Sigma$ or $\varepsilon$, an
effect $e \in \mathbb{Z}^k$ and a target state $q'$.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. -/
structure VASS.Transition (Symbol State : Type*) (k : ℕ) where
  /-- The source state $q$. -/
  source : State
  /-- The label: a letter `some a`, or `none` for $\varepsilon$. -/
  label : Option Symbol
  /-- The effect $e \in \mathbb{Z}^k$. -/
  effect : Fin k → ℤ
  /-- The target state $q'$. -/
  target : State
  deriving DecidableEq

/-- **Vector addition system with states.** For $k \ge 1$, a $k$-dimensional vector addition system
with states ($k$-VASS) $\mathcal{A} = (\Sigma, Q, \Delta, q_0, F)$ has a finite alphabet $\Sigma$, a
finite set of states $Q$, a finite set
$\Delta \subseteq Q \times (\Sigma \cup \{\varepsilon\}) \times \mathbb{Z}^k \times Q$ of
transitions, an initial state $q_0 \in Q$ and a set $F \subseteq Q$ of final states.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. -/
structure VASS (Symbol State : Type*) [Finite Symbol] [Finite State] (k : ℕ) where
  /-- The dimension $k$ is at least one. -/
  one_le_dim : 1 ≤ k
  /-- The finite set $\Delta$ of transitions. -/
  transitions : Finset (VASS.Transition Symbol State k)
  /-- The initial state $q_0$. -/
  init : State
  /-- The set $F$ of final states. -/
  final : Set State

/-- **Configuration of a vector addition system with states.** A configuration of a $k$-dimensional
vector addition system with states $Q$ is a pair $(q, v) \in Q \times \mathbb{N}^k$ of a state and a
vector of counter values.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. -/
abbrev VASS.Config (State : Type*) (k : ℕ) : Type _ :=
  State × (Fin k → ℕ)

namespace VASS

variable {Symbol State : Type*} [Finite Symbol] [Finite State] {k : ℕ}

/-- **Initial configuration of a VASS.** The initial configuration of a $k$-VASS $\mathcal{A}$
with initial state $q_0$ is $(q_0, \mathbf{0})$: the initial state, with every counter $0$.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. -/
def initConfig (A : VASS Symbol State k) : Config State k :=
  (A.init, 0)

/-- **Steps of a VASS.** The labelled transition system of a $k$-VASS $\mathcal{A}$ has the
configurations of $\mathcal{A}$ as states and its transitions as labels: a transition
$t = (q, a, e, q')$ leads from a configuration $c$ to a configuration $c'$, reading $a$, if and only
if $t \in \Delta$, $c = (q, v)$ and $c' = (q', v')$ with $v' \in \mathbb{N}^k$ and $v' = v + e$.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. -/
def toLTS (A : VASS Symbol State k) : LTS (Config State k) (Transition Symbol State k) where
  Tr c t c' := t ∈ A.transitions ∧ c.1 = t.source ∧ c'.1 = t.target ∧
    ∀ i : Fin k, (c'.2 i : ℤ) = c.2 i + t.effect i

/-- A configuration and a transition determine the configuration that the step leads to.

Source: derived here. -/
instance instDeterministicToLTS (A : VASS Symbol State k) : A.toLTS.Deterministic where
  deterministic _ _ _ _ h₁ h₂ :=
    Prod.ext (h₁.2.2.1.trans h₂.2.2.1.symm)
      (funext fun i => Int.ofNat_inj.mp ((h₁.2.2.2 i).trans (h₂.2.2.2 i).symm))

/-- **Acceptance semantics of a VASS.** The two acceptance conditions of a vector addition
system with states: the coverability semantics and the reachability semantics. Each fixes which
configurations are final.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. -/
inductive Semantics where
  /-- The coverability semantics. -/
  | coverability
  /-- The reachability semantics. -/
  | reachability
  deriving DecidableEq

/-- **Final configurations of a VASS.** Let $\mathcal{A}$ be a $k$-VASS with final states $F$.
Under the coverability semantics a configuration $(q, v)$ is final if $q \in F$, for every
$v \in \mathbb{N}^k$; under the reachability semantics it is final if $q \in F$ and
$v = \mathbf{0}$.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. -/
def IsFinal (A : VASS Symbol State k) : Semantics → Config State k → Prop
  | .coverability, c => c.1 ∈ A.final
  | .reachability, c => c.1 ∈ A.final ∧ c.2 = 0

/-- **Configuration automaton of a VASS.** In a semantics, the configuration automaton of a
$k$-VASS $\mathcal{A}$ is the automaton with $\varepsilon$-transitions whose states are the
configurations of $\mathcal{A}$, whose only initial state is $(q_0, \mathbf{0})$, whose accepting
states are the configurations that are final in that semantics, and which steps from $c$ to $c'$
reading $a \in \Sigma \cup \{\varepsilon\}$ exactly when some transition of $\mathcal{A}$ with
label $a$ leads from $c$ to $c'$ in one step of $\mathcal{A}$.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. -/
def toεNA (A : VASS Symbol State k) (sem : Semantics) : εNA.FinAcc (Config State k) Symbol where
  Tr c a c' := ∃ t : Transition Symbol State k, t.label = a ∧ A.toLTS.Tr c t c'
  start := {A.initConfig}
  accept := {c | A.IsFinal sem c}

/-- **Language of a VASS.** In a semantics, the language $L(\mathcal{A})$ of a $k$-VASS
$\mathcal{A}$ is the set of words read by accepting runs from $(q_0, \mathbf{0})$: the language of
the configuration automaton of $\mathcal{A}$ in that semantics, whose words $w$ are those with a run
$(q_0, \mathbf{0}) = c_0 \to c_1 \to \cdots \to c_n$ of it, reading
$a_1, \dots, a_n \in \Sigma \cup \{\varepsilon\}$, such that $c_n$ is final in that semantics and
$w = a_1 \cdots a_n$, where each $a_i = \varepsilon$ contributes nothing.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. -/
def language (A : VASS Symbol State k) (sem : Semantics) : Language Symbol :=
  Acceptor.language (A.toεNA sem)

/-- **Runs of the configuration automaton of a VASS.** In a semantics, the configuration automaton
of a VASS $\mathcal{A}$ runs from $c$ to $c'$ reading $a_1, \dots, a_n$ exactly when there are
transitions $t_1, \dots, t_n$ of $\mathcal{A}$ with
$c \xrightarrow{t_1} \cdots \xrightarrow{t_n} c'$, a sequence of steps of $\mathcal{A}$, and $t_i$
labelled $a_i$ for each $i$.

Source: derived here. -/
theorem mTr_toεNA_iff {A : VASS Symbol State k} {sem : Semantics} {c c' : Config State k}
    {μs : List (Option Symbol)} :
    (A.toεNA sem).MTr c μs c' ↔
      ∃ ts : List (Transition Symbol State k),
        A.toLTS.MTr c ts c' ∧ ts.map Transition.label = μs := by
  induction μs generalizing c with
  | nil =>
    constructor
    · intro h
      exact ⟨[], (LTS.MTr.nil_eq _ h) ▸ LTS.MTr.refl, rfl⟩
    · rintro ⟨ts, hts, hmap⟩
      obtain rfl := List.map_eq_nil_iff.mp hmap
      exact (LTS.MTr.nil_eq _ hts) ▸ LTS.MTr.refl
  | cons μ μs ih =>
    rw [LTS.MTr.cons_iff]
    constructor
    · rintro ⟨c₁, ⟨t, rfl, htr⟩, hrest⟩
      obtain ⟨ts, hts, rfl⟩ := ih.mp hrest
      exact ⟨t :: ts, LTS.MTr.stepL htr hts, rfl⟩
    · rintro ⟨_ | ⟨t, ts⟩, hts, hmap⟩
      · exact absurd hmap (List.cons_ne_nil _ _).symm
      · obtain ⟨hμ, hμs⟩ := List.cons.inj hmap
        obtain ⟨c₁, htr, hrest⟩ := LTS.MTr.cons_iff.mp hts
        exact ⟨c₁, ⟨t, hμ, htr⟩, ih.mpr ⟨ts, hrest, hμs⟩⟩

/-- **Words of the language of a VASS.** In a semantics, a word $w$ belongs to the language of a
$k$-VASS $\mathcal{A}$ if and only if there are transitions $t_1, \dots, t_n$ and a configuration
$c$ with $(q_0, \mathbf{0}) \xrightarrow{t_1} \cdots \xrightarrow{t_n} c$, a sequence of steps of
$\mathcal{A}$, $c$ final in that semantics, and
$w = \mathit{label}(t_1) \cdots \mathit{label}(t_n)$, where each label $\varepsilon$ contributes
nothing.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. -/
theorem mem_language_iff {A : VASS Symbol State k} {sem : Semantics} {w : List Symbol} :
    w ∈ A.language sem ↔ ∃ (ts : List (Transition Symbol State k)) (c : Config State k),
      A.toLTS.MTr A.initConfig ts c ∧ A.IsFinal sem c ∧ ts.filterMap Transition.label = w := by
  rw [language, εNA.FinAcc.mem_language_iff]
  constructor
  · rintro ⟨s, rfl, c, hc, μs, rfl, hmtr⟩
    obtain ⟨ts, hts, rfl⟩ := mTr_toεNA_iff.mp hmtr
    exact ⟨ts, c, hts, hc, by simp [List.reduceOption, List.filterMap_map]⟩
  · rintro ⟨ts, c, hts, hc, rfl⟩
    exact ⟨A.initConfig, rfl, c, hc, ts.map Transition.label,
      by simp [List.reduceOption, List.filterMap_map], mTr_toεNA_iff.mpr ⟨ts, hts, rfl⟩⟩

/-- **$\varepsilon$-free VASS.** A VASS $\mathcal{A}$ is $\varepsilon$-free if no transition
$t \in \Delta$ is labelled by $\varepsilon$.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. -/
def IsEpsilonFree (A : VASS Symbol State k) : Prop :=
  ∀ t ∈ A.transitions, t.label ≠ none

/-- **Deterministic VASS.** A VASS $\mathcal{A}$ is deterministic if it is $\varepsilon$-free and
for every state $q \in Q$ and letter $a \in \Sigma$ there is at most one transition
$(q, a, e, q') \in \Delta$.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. -/
def IsDeterministic (A : VASS Symbol State k) : Prop :=
  A.IsEpsilonFree ∧ ∀ (q : State) (a : Symbol),
    {t : Transition Symbol State k | t ∈ A.transitions ∧ t.source = q ∧
      t.label = some a}.Subsingleton

end VASS

end Cslib.Automata
