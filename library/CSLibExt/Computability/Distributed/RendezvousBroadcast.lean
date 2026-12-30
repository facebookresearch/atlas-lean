/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Embedding.Basic

/-!
# Rendezvous–broadcast systems

A rendezvous–broadcast system (RB-system) `P^n` runs `n` copies of a process template `P`, which
synchronize either by a rendezvous, in which `k_a` distinct processes take edges labeled
`a_1, …, a_{k_a}` for a rendezvous action `a` while the other processes keep their states, or by a
broadcast, in which every process takes an edge labeled `b`. The execution of a process along a run
is the word of the labels of the states it visits, one letter for its initial state and one for
each global transition it takes part in (B. Aminof, S. Rubin, F. Spegni and F. Zuleger,
*Parameterized model-checking of discrete-timed networks and symmetric-broadcast systems*, §3).

## Main definitions

* `EdgeLabel Act arity`: the rendezvous labels `a_j` and the broadcast label `b`.
* `ProcessTemplate AP S Act`: process templates, with a positive upper bound `k` on the number of
  participants in a rendezvous and the number `k_a` of participants of each rendezvous action `a`.
* `ProcessTemplate.IsRBTemplate`: every state has an outgoing broadcast edge.
* `ProcessTemplate.GlobalLabel P n` and `GlobalLabel.participants`: the global transitions of
  `P^n`, a broadcast or a rendezvous by an injective tuple of processes, and the processes taking
  part in them.
* `ProcessTemplate.system P n`: the global transitions of `P^n`, as a labeled transition system on
  the configurations `Fin n → S`.
* `ProcessTemplate.Run P n`: the runs of `P^n`, finite or infinite and possibly empty.
* `ProcessTemplate.Run.execution`: the execution of a process along a run, a finite word or an
  infinite one.
* `ProcessTemplate.executions`, `ProcessTemplate.finiteExecutions` and
  `ProcessTemplate.infiniteExecutions`: `exec(P^∞)`, `exec-fin(P^∞)` and `exec-inf(P^∞)`.

## Implementation notes

* The source asks for finitely many atomic propositions, states and rendezvous actions. No
  definition here needs this, so the types `AP`, `S` and `Act` are arbitrary.
* Processes are `Fin n`, the source's process `i` being `i - 1`: the source's process `1`, whose
  executions make up `exec(P^∞)`, is `0`.
* A run has a length in `ℕ∞` and sequences of configurations and of transition labels indexed by
  `ℕ`; their entries past the length are not constrained and do not enter the executions.
-/

public section

namespace Cslib.Distributed.RendezvousBroadcast

/-- **Edge labels of a process template.** Let `Σ_actn` be a set of rendezvous actions, each action
`a` with a number `k_a` of participants. The edge labels of a process template over `Σ_actn` are
the rendezvous labels `a_j`, for `a ∈ Σ_actn` and `1 ≤ j ≤ k_a`, which form the rendezvous alphabet
`Σ_rdz = {a_j : a ∈ Σ_actn, 1 ≤ j ≤ k_a}`, and the broadcast label `b`.

In Lean, `rdz a j` is the label `a_{j+1}`, for `j : Fin k_a`.

Source: [B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of
discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science
21(2) (2025), article 27][aminof2025discretetimed], read as arXiv:2310.02466v4, which carries the
journal's page numbers: §3.1, p. 27:9 (the rendezvous alphabet), and §3.2, pp. 27:10–27:11
(rendezvous actions with fewer than `k` participants). -/
inductive EdgeLabel (Act : Type*) (arity : Act → ℕ) where
  /-- The rendezvous label `a_{j+1}` of the action `a`. -/
  | rdz (a : Act) (j : Fin (arity a))
  /-- The broadcast label `b`. -/
  | broadcast

/-- **Process template.** A process template comes with a positive upper bound `k` on the number
of participants in a rendezvous and a set `Σ_actn` of rendezvous actions, each action `a` with a
number `k_a` of participants, `1 ≤ k_a ≤ k`; these give the rendezvous alphabet
`Σ_rdz = {a_j : a ∈ Σ_actn, 1 ≤ j ≤ k_a}` (`EdgeLabel`). A process template
`P = ⟨AP, Σ_rdz ∪ {b}, S, I, R, λ⟩` is a labeled transition system with atomic propositions `AP`,
states `S`, a set `I ⊆ S` of initial states, a set `R ⊆ S × (Σ_rdz ∪ {b}) × S` of edges and a
labeling `λ` that gives each state `s` the set `λ(s) ⊆ AP` of atomic propositions true in it. Edges
labeled `b` are broadcast edges and the others rendezvous edges.

The source asks for finitely many atomic propositions, states and rendezvous actions, a special
case: here `AP`, `S` and `Act` (the set `Σ_actn`) are arbitrary types. In Lean the edge relation is
a labeled transition system (`LTS`) on `S` with the labels `EdgeLabel Act arity`, where `arity a`
is `k_a`.

Source: [B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of
discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science
21(2) (2025), article 27][aminof2025discretetimed], read as arXiv:2310.02466v4, which carries the
journal's page numbers: §2.1, p. 27:6 (labeled transition systems), §3.1, Definition 3.1, p. 27:9
(process templates), and §3.2, pp. 27:10–27:11 (rendezvous actions with fewer than `k`
participants). -/
structure ProcessTemplate (AP S Act : Type*) where
  /-- A positive upper bound on the number of participants in a rendezvous. -/
  k : ℕ
  /-- The number `k` is positive. -/
  one_le_k : 1 ≤ k
  /-- The number `k_a` of participants of each rendezvous action `a`. -/
  arity : Act → ℕ
  /-- Every `k_a` is positive. -/
  one_le_arity : ∀ a, 1 ≤ arity a
  /-- Every `k_a` is at most `k`. -/
  arity_le : ∀ a, arity a ≤ k
  /-- The set `I` of initial states. -/
  init : Set S
  /-- The edge relation `R`. -/
  edge : LTS S (EdgeLabel Act arity)
  /-- The labeling `λ`: the set of atomic propositions true in each state. -/
  label : S → Set AP

namespace ProcessTemplate

variable {AP S Act : Type*} (P : ProcessTemplate AP S Act)

/-- **RB-template.** A process template is an RB-template if every state has an outgoing broadcast
edge.

Source: [B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of
discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science
21(2) (2025), article 27][aminof2025discretetimed], read as arXiv:2310.02466v4, which carries the
journal's page numbers: §3.1, Definition 3.1, p. 27:9. -/
def IsRBTemplate : Prop :=
  ∀ s, ∃ s', P.edge.Tr s .broadcast s'

/-- **Global transition labels of an RB-system.** For a process template `P` and `n` processes, a
global transition of the system `P^n` is of one of two kinds, and records which kind it is and
which processes take part: a broadcast, in which every process takes part, or a rendezvous on an
action `a ∈ Σ_actn` by `k_a` distinct processes `i_1, …, i_{k_a}`, which take part.

In Lean the processes are `Fin n`, the source's process `i` being `i - 1`, and the tuple
`(i_1, …, i_{k_a})` of distinct processes is an injective map `Fin k_a ↪ Fin n`.

Source: [B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of
discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science
21(2) (2025), article 27][aminof2025discretetimed], read as arXiv:2310.02466v4, which carries the
journal's page numbers: §3.1, Definition 3.2, item (2), p. 27:10 (the communication alphabet). -/
inductive GlobalLabel (n : ℕ) where
  /-- A broadcast, in which every process takes part. -/
  | broadcast
  /-- A rendezvous on the action `a` by the distinct processes `procs 0, …, procs (k_a - 1)`, the
  source's `i_1, …, i_{k_a}`. -/
  | rendezvous (a : Act) (procs : Fin (P.arity a) ↪ Fin n)

variable {P} in
/-- **Processes taking part in a global transition.** In a broadcast every process takes part, and
in a rendezvous by the distinct processes `i_1, …, i_{k_a}` exactly these processes take part.

Source: [B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of
discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science
21(2) (2025), article 27][aminof2025discretetimed], read as arXiv:2310.02466v4, which carries the
journal's page numbers: §3.1, p. 27:10 (the active processes of a global transition). -/
def GlobalLabel.participants {n : ℕ} : P.GlobalLabel n → Set (Fin n)
  | .broadcast => Set.univ
  | .rendezvous _ procs => Set.range procs

/-- **Global transitions of an RB-system.** For a process template `P` and `n` processes, the
system `P^n` has as configurations the maps `f : {1, …, n} → S`, which give each process `i` its
state `f(i)`. A global transition from a configuration `f` to a configuration `g` is of one of two
kinds:

- a broadcast, in which every process `i` moves along a broadcast edge from `f(i)` to `g(i)`;
- a rendezvous on an action `a` by `k_a` distinct processes `i_1, …, i_{k_a}`, in which each
  process `i_j` moves along an edge labeled `a_j` from `f(i_j)` to `g(i_j)` and every other process
  keeps its state.

The source defines the RB-system `P^n` for an RB-template `P` and `n ≥ 1`, a special case: here
`P` is any process template and `n` any natural number. In Lean the configurations are the maps
`Fin n → S`, the source's process `i` being `i - 1`, and `system P n` is the labeled transition
system of the global transitions, labeled by `GlobalLabel P n`.

Source: [B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of
discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science
21(2) (2025), article 27][aminof2025discretetimed], read as arXiv:2310.02466v4, which carries the
journal's page numbers: §3.1, Definition 3.2, items (3) and (5), p. 27:10. -/
def system (n : ℕ) : LTS (Fin n → S) (P.GlobalLabel n) where
  Tr f σ g := match σ with
    | .broadcast => ∀ i, P.edge.Tr (f i) .broadcast (g i)
    | .rendezvous a procs =>
        (∀ j, P.edge.Tr (f (procs j)) (.rdz a j) (g (procs j))) ∧
          ∀ i, i ∉ Set.range procs → g i = f i

/-- **Runs of an RB-system.** For a process template `P` and `n` processes, a run of the system
`P^n` consists of an initial configuration, one in which every process is in an initial state, and
a sequence, finite or infinite and possibly empty, of global transitions (`system`), the first
starting at that configuration and each later one where the previous one ends.

In Lean a run has a length `ℓ ∈ ℕ∞`, the number of its global transitions, a sequence `conf` of
configurations and a sequence `label` of global transition labels: `conf 0` is the initial
configuration and, for each `m < ℓ`, the `(m + 1)`-th global transition goes from `conf m` to
`conf (m + 1)` with label `label m`. The entries of `conf` and `label` past the length are not
constrained.

Source: [B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of
discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science
21(2) (2025), article 27][aminof2025discretetimed], read as arXiv:2310.02466v4, which carries the
journal's page numbers: §2.1, p. 27:6 (paths and runs), and §3.1, Definition 3.2, item (4),
p. 27:10 (initial configurations). The source's runs have at least one transition; the empty run
is allowed here, and along it every process has the one-letter execution `λ(s_0)`, the kind of
execution that the source's Examples 3.3 and 3.4 (p. 27:11) count for processes that never
move. -/
structure Run (n : ℕ) where
  /-- The number of global transitions of the run. -/
  length : ℕ∞
  /-- The configurations: `conf 0` is the initial one and `conf (m + 1)` is the one reached by the
  `(m + 1)`-th global transition. -/
  conf : ℕ → Fin n → S
  /-- The label of the `(m + 1)`-th global transition. -/
  label : ℕ → P.GlobalLabel n
  /-- The run starts at an initial configuration: every process is in an initial state. -/
  conf_zero_mem : ∀ i, conf 0 i ∈ P.init
  /-- Each global transition starts where the previous one ends. -/
  step : ∀ m : ℕ, (m : ℕ∞) < length → (P.system n).Tr (conf m) (label m) (conf (m + 1))

open scoped Classical in
variable {P} in
/-- **Execution of a process along a run.** Along a run of an RB-system `P^n`, the execution of a
process `i` is the word `λ(s_0) λ(s_1) ⋯` over the alphabet `2^AP`, where `s_0` is the initial state
of process `i` and `s_1, s_2, …` are the states it reaches, in order, at the global transitions in
which it takes part (`GlobalLabel.participants`). It is finite exactly when process `i` takes part
in only finitely many global transitions of the run.

In Lean a finite execution is `Sum.inl` of a list and an infinite one `Sum.inr` of an infinite
sequence (`ωSequence`). The global transitions in which process `i` takes part are the indices
`m < ℓ` with `i ∈ (label m).participants`, the `j`-th of them, counted from `0`, being
`Nat.nth` of this predicate at `j`, and the state that process `i` reaches at the global transition
of index `m` is `conf (m + 1) i`.

Source: [B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of
discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science
21(2) (2025), article 27][aminof2025discretetimed], read as arXiv:2310.02466v4, which carries the
journal's page numbers: §2.1, p. 27:6 (the labels of a path), and §3.3, p. 27:11 (the projection
of a path on a process and the executions). The source does not define the execution of a process
that never moves; its Examples 3.3 and 3.4 (p. 27:11) count the one-letter word `λ(s_0)` as an
execution, as here. -/
noncomputable def Run.execution {n : ℕ} (ρ : P.Run n) (i : Fin n) :
    List (Set AP) ⊕ ωSequence (Set AP) :=
  let takesPart : ℕ → Prop := fun m ↦ (m : ℕ∞) < ρ.length ∧ i ∈ (ρ.label m).participants
  if h : {m | takesPart m}.Finite then
    .inl (P.label (ρ.conf 0 i) ::
      List.ofFn fun j : Fin h.toFinset.card ↦ P.label (ρ.conf (Nat.nth takesPart j + 1) i))
  else
    .inr ⟨fun j ↦ if j = 0 then P.label (ρ.conf 0 i)
      else P.label (ρ.conf (Nat.nth takesPart (j - 1) + 1) i)⟩

/-- **Executions of `P^∞`.** For a process template `P`, the system `P^∞` is the union of the
systems `P^n` over all `n ≥ 1`. Its set of executions `exec(P^∞)` consists of the executions
(`Run.execution`) of process `1` along the runs of all the systems `P^n`, `n ≥ 1`.

The source builds `P^∞` from the systems `P^n`, which its Definition 3.2 gives for RB-templates
and R-templates, a special case: here `P` is any process template.
In Lean the source's process `1` is `0 : Fin n`, and an execution is a finite word (`Sum.inl`) or
an infinite one (`Sum.inr`).

Source: [B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of
discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science
21(2) (2025), article 27][aminof2025discretetimed], read as arXiv:2310.02466v4, which carries the
journal's page numbers: §3.1, p. 27:10 (the system `P^∞`), and §3.3, p. 27:11 (the executions of
`P^∞`). -/
def executions : Set (List (Set AP) ⊕ ωSequence (Set AP)) :=
  {w | ∃ (n : ℕ) (hn : 0 < n) (ρ : P.Run n), ρ.execution ⟨0, hn⟩ = w}

/-- **Finite executions of `P^∞`.** For a process template `P`, `exec-fin(P^∞)` consists of the
finite words in the set of executions `exec(P^∞)` (`executions`).

Source: [B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of
discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science
21(2) (2025), article 27][aminof2025discretetimed], read as arXiv:2310.02466v4, which carries the
journal's page numbers: §3.3, p. 27:11. -/
def finiteExecutions : Set (List (Set AP)) :=
  {w | .inl w ∈ P.executions}

/-- **Infinite executions of `P^∞`.** For a process template `P`, `exec-inf(P^∞)` consists of the
infinite words in the set of executions `exec(P^∞)` (`executions`).

Source: [B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of
discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science
21(2) (2025), article 27][aminof2025discretetimed], read as arXiv:2310.02466v4, which carries the
journal's page numbers: §3.3, p. 27:11. -/
def infiniteExecutions : Set (ωSequence (Set AP)) :=
  {w | .inr w ∈ P.executions}

end ProcessTemplate

end Cslib.Distributed.RendezvousBroadcast
