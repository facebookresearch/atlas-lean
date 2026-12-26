/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Computability.Automata.Acceptors.Acceptor
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.SignVariations
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Relation

/-!
# One-way reversal-bounded counter machines

A one-way counter machine reads its input once from left to right, followed by a right end-marker,
and keeps counters holding natural numbers, named by the elements of a type $\iota$ (a one-way
$k$-counter machine has the $k$ counters $1, \dots, k$). Each transition reads the symbol under the
input head and whether each counter is zero; it moves to a new state, keeps the input head in place
or moves it one cell to the right, and adds $-1$, $0$ or $+1$ to each counter, never decrementing a
counter that is zero. A word is accepted when, from the initial state with all counters zero, the
machine can reach an accepting state with only the end-marker left to read. A machine is
$l$-reversal-bounded when, along every accepting computation, no counter changes direction (from
increasing to decreasing, or back) more than $l$ times. These machines define the language classes
$\mathrm{NCM}(k, l)$, $\mathrm{DCM}(k, l)$, $\mathrm{NCM}$, $\mathrm{DCM}$ and $\mathrm{NCA}$, and a
counter making $l$ reversals can be replaced by $\lceil (l+1)/2 \rceil$ counters making one reversal
each.

## Main definitions

* `Cslib.Automata.OneWayCounterMachine`: one-way counter machines, with their head moves
  `OneWayCounterMachine.Move`.
* `OneWayCounterMachine.Config`, `OneWayCounterMachine.Step`: configurations and the one-step
  relation.
* `OneWayCounterMachine.instAcceptor`: acceptance, and so the language $L(M)$ of a machine as an
  `Acceptor`.
* `OneWayCounterMachine.IsAcceptingComputation`: accepting computations, as lists of
  configurations.
* `Cslib.Automata.reversalCount`: how often a finite sequence turns from increasing to decreasing
  or back.
* `OneWayCounterMachine.IsDeterministic`, `OneWayCounterMachine.IsReversalBounded`,
  `OneWayCounterMachine.IsRealTime`: deterministic, $l$-reversal-bounded and real-time machines.
* `Cslib.Automata.NCM`, `Cslib.Automata.DCM`, `Cslib.Automata.NCMUnion`,
  `Cslib.Automata.DCMUnion`, `Cslib.Automata.NCA`: the language classes.

## Main results

* `Cslib.Automata.NCM_subset_NCM_mul`, `Cslib.Automata.DCM_subset_DCM_mul`:
  $\mathrm{NCM}(k, l) \subseteq \mathrm{NCM}(k (\lfloor l/2 \rfloor + 1), 1)$ and
  $\mathrm{DCM}(k, l) \subseteq \mathrm{DCM}(k (\lfloor l/2 \rfloor + 1), 1)$.
* `Cslib.Automata.DCM_one_three_subset_DCM_two_one`:
  $\mathrm{DCM}(1, 3) \subseteq \mathrm{DCM}(2, 1)$.

## Implementation notes

The right end-marker is `none : Option α`, and the input letter `a` is `some a`. The zero test of
a counter is the boolean `false` when the counter is zero and `true` otherwise, that is, the value
$\pi(c) \in \{0, 1\}$ of the source with `false` for $0$. The machine allows arbitrary types of
states, counter names and input letters; the language classes take a finite type of states and the
counter names `Fin k`. `OneWayCounterMachine.accepts_iff_exists_isAcceptingComputation` says that
acceptance is the existence of an accepting computation.

For the simulation, each counter $i$ is replaced by the counters $(i, 0), \dots, (i, n)$ with
$n = \lfloor l/2 \rfloor$, and the state records, for each counter $i$, an index $j \le n$ and
whether the last strict change of counter $i$ was a decrease. An increment of counter $i$ goes to
$(i, j)$, except that after a decrease it first moves on to $(i, j + 1)$; a decrement takes one from
the first nonzero counter $(i, t)$ with $t \le j$. Counter $i$ is then the sum of its simulating
counters, each of which first only increases and then only decreases. Along a computation of the
original machine, $2 j$, plus one after a decrease, is the number of reversals of counter $i$ so
far, so the simulation of an accepting computation never needs an index beyond $n$. The counters
$(i, t)$ are finally renamed along `finProdFinEquiv`.

## References

* [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
  Languages* (§2)][eremondi2019density]
* [O. H. Ibarra, *Reversal-bounded multicounter machines and their decision
  problems*][ibarra1978reversal] (not read; unverified), which the paper above cites (§2, p. 4) for
  the simulation of a counter making $l$ reversals by counters making one reversal each
-/

@[expose] public section

namespace Cslib.Automata

/-- **Head moves of a one-way counter machine.** A transition of a one-way counter machine either
keeps the input head on its cell, the move $\mathrm{S}$ (stay), or moves it one cell to the right,
the move $\mathrm{R}$ (right).

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density]. -/
inductive OneWayCounterMachine.Move where
  /-- Keep the input head on its cell. -/
  | stay
  /-- Move the input head one cell to the right. -/
  | right
  deriving DecidableEq

/-- **One-way counter machine.** A one-way counter machine $M$ over an input alphabet $\alpha$, with
states in $Q$ and counters named by the elements of $\iota$, consists of an initial state
$q_0 \in Q$, a set $F \subseteq Q$ of accepting states and a transition relation $\delta$; it is a
one-way $k$-counter machine when $\iota = \{1, \dots, k\}$. A tape symbol is a letter of $\alpha$ or
the right end-marker $\lhd$. For a state $q$, a tape symbol $a$ and a zero-test vector
$z = (z_i)_{i \in \iota} \in \{0, 1\}^\iota$, where $z_i = 0$ says that counter $i$ is zero, the set
$\delta(q, a, z)$ consists of triples $(p, d, e)$ of a next state $p \in Q$, a head move
$d \in \{\mathrm{S}, \mathrm{R}\}$ (stay or move right) and an increment vector
$e = (e_i)_{i \in \iota} \in \{-1, 0, +1\}^\iota$. No transition decrements a counter that is zero:
if $(p, d, e) \in \delta(q, a, z)$ and $z_i = 0$, then $e_i \ge 0$. Here $\iota$, $Q$ and $\alpha$
are arbitrary types.

Source: introduced here, for the one-way $k$-counter machines
$M = (k, Q, \Sigma, \lhd, \delta, q_0, F)$ of [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the
Density of Context-Free and Counter Languages* (§2, p. 4)][eremondi2019density], which are defined
there with $k$ counters, a finite set $Q$ of states and a finite input alphabet $\Sigma$. -/
structure OneWayCounterMachine (ι Q α : Type*) where
  /-- The transition relation: `trans q a z` is the set of moves from the state `q` reading the
  tape symbol `a` (`none` is the end-marker) when the zero-test vector of the counters is `z`
  (`z i = false` when counter `i` is zero). A move is a next state, a head move and an increment
  for each counter. -/
  trans : Q → Option α → (ι → Bool) → Set (Q × OneWayCounterMachine.Move × (ι → SignType))
  /-- The initial state. -/
  init : Q
  /-- The accepting states. -/
  accept : Set Q
  /-- No transition decrements a counter whose zero test reads zero. -/
  nonneg_of_zero : ∀ ⦃q : Q⦄ ⦃a : Option α⦄ ⦃z : ι → Bool⦄ ⦃p : Q⦄
    ⦃d : OneWayCounterMachine.Move⦄ ⦃e : ι → SignType⦄,
    (p, d, e) ∈ trans q a z → ∀ i, z i = false → 0 ≤ e i

namespace OneWayCounterMachine

variable {ι Q α : Type*}

/-- **Configuration of a one-way counter machine.** A configuration of a one-way counter machine
with states in $Q$, counters named by the elements of $\iota$ and input alphabet $\alpha$ consists
of a state $q \in Q$, the part of the tape still to be read, a finite list of tape symbols (each a
letter of $\alpha$ or the right end-marker $\lhd$) whose first symbol is under the input head, and
the counter values $c = (c_i)_{i \in \iota}$, natural numbers.

Source: introduced here, for the configurations of [J. Eremondi, O. H. Ibarra and I. McQuillan,
*On the Density of Context-Free and Counter Languages* (§2, p. 4)][eremondi2019density], which are
written there as $(q, w\lhd, c_1, \dots, c_k)$, with $w$ the part of the input still to be read. -/
structure Config (ι Q α : Type*) where
  /-- The current state. -/
  state : Q
  /-- The tape still to be read, starting with the symbol under the input head. -/
  tape : List (Option α)
  /-- The counter values. -/
  counters : ι → ℕ

/-- **One step of a one-way counter machine.** Let $M$ be a one-way counter machine with counters
named by the elements of $\iota$ and transition relation $\delta$. Write a configuration as
$(q, u, c)$: the state $q$, the list $u$ of tape symbols still to be read and the counter values
$c = (c_i)_{i \in \iota}$. A configuration $(q, a t, c)$, with the tape symbol $a$ under the input
head followed by the list $t$, steps to $(p, t', c')$ when $\delta(q, a, z)$ contains a transition
$(p, d, e)$, with next state $p$, head move $d$ and increment vector $e$, for the zero-test vector
$z$ with $z_i = 0$ if $c_i = 0$ and $z_i = 1$ otherwise; here $t' = a t$ if $d$ is the move
$\mathrm{S}$ (keep the input head in place) and $t' = t$ if $d$ is the move $\mathrm{R}$ (move it
one cell to the right), and $c'_i = c_i + e_i$ for every counter $i$. There are no other steps; in
particular a configuration with no tape left has none.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density]. -/
inductive Step (M : OneWayCounterMachine ι Q α) : Config ι Q α → Config ι Q α → Prop
  /-- A step that keeps the input head in place. -/
  | stay {q p : Q} {a : Option α} {t : List (Option α)} {c c' : ι → ℕ}
      {e : ι → SignType} (h : (p, Move.stay, e) ∈ M.trans q a fun i => decide (c i ≠ 0))
      (hc : ∀ i, (c' i : ℤ) = c i + e i) :
      Step M ⟨q, a :: t, c⟩ ⟨p, a :: t, c'⟩
  /-- A step that moves the input head one cell to the right. -/
  | right {q p : Q} {a : Option α} {t : List (Option α)} {c c' : ι → ℕ}
      {e : ι → SignType} (h : (p, Move.right, e) ∈ M.trans q a fun i => decide (c i ≠ 0))
      (hc : ∀ i, (c' i : ℤ) = c i + e i) :
      Step M ⟨q, a :: t, c⟩ ⟨p, t, c'⟩

/-- **Language of a one-way counter machine.** A one-way counter machine $M$ with initial state
$q_0$ and accepting states $F$ accepts a word $w = a_1 \cdots a_n$ over $\alpha$ when, from the
configuration $(q_0, a_1 \cdots a_n \lhd, 0)$, which has the input followed by the right
end-marker $\lhd$ left to read and all counters zero, it can reach in zero or more steps a
configuration $(q, \lhd, c)$ with $q \in F$: an accepting state with only the end-marker left to
read and any counter values $c$. The language $L(M)$ of $M$ consists of the words it accepts.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density]. -/
instance instAcceptor : Acceptor (OneWayCounterMachine ι Q α) α where
  Accepts M w := ∃ c : Config ι Q α,
    Relation.ReflTransGen M.Step ⟨M.init, w.map some ++ [none], fun _ => 0⟩ c ∧
      c.state ∈ M.accept ∧ c.tape = [none]

/-- **Accepting computation of a one-way counter machine.** Let $M$ be a one-way counter machine
with initial state $q_0$ and accepting states $F$, and let $w$ be a word over $\alpha$. An accepting
computation of $M$ on $w$ is a nonempty finite list of configurations $C_0, C_1, \dots, C_n$
($n \ge 0$) such that $C_0 = (q_0, w \lhd, 0)$ is the configuration with the input $w$ followed by
the right end-marker $\lhd$ left to read and all counters zero, each $C_j$ steps to $C_{j + 1}$,
and $C_n = (q, \lhd, c)$ for some $q \in F$ and some counter values $c$.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density]. -/
def IsAcceptingComputation (M : OneWayCounterMachine ι Q α) (w : List α)
    (cs : List (Config ι Q α)) : Prop :=
  cs.head? = some ⟨M.init, w.map some ++ [none], fun _ => 0⟩ ∧ cs.IsChain M.Step ∧
    ∃ c ∈ cs.getLast?, c.state ∈ M.accept ∧ c.tape = [none]

-- Acceptance is the existence of an accepting computation.
theorem accepts_iff_exists_isAcceptingComputation {M : OneWayCounterMachine ι Q α}
    {w : List α} : Acceptor.Accepts M w ↔ ∃ cs, M.IsAcceptingComputation w cs := by
  constructor
  · rintro ⟨c, hc, hacc, htape⟩
    obtain ⟨l, hchain, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hc
    refine ⟨_ :: l, rfl, hchain, c, ?_, hacc, htape⟩
    rw [Option.mem_def, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlast]
  · rintro ⟨cs, hhead, hchain, c, hc, hacc, htape⟩
    cases cs with
    | nil => simp at hhead
    | cons c₀ l =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      refine ⟨c, List.relationReflTransGen_of_exists_isChain_cons l hchain ?_, hacc, htape⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hc
      exact Option.some.inj hc

end OneWayCounterMachine

/-- **Reversal count of a finite sequence.** For a finite sequence $v_0, v_1, \dots, v_n$ in a
linearly ordered set, let $s_j$, for $j < n$, be $+1$ if $v_j < v_{j+1}$, $-1$ if
$v_j > v_{j+1}$ and $0$ if $v_j = v_{j+1}$. The reversal count is the number of sign variations of
$s_0, \dots, s_{n-1}$: the number of adjacent pairs of opposite signs once the zero entries are
removed, that is, the number of times the sequence switches between increasing and decreasing. It
is $0$ when fewer than two of the $s_j$ are nonzero, and $0$ for the empty sequence.

Source: introduced here, for the alternations of a counter between increasing and decreasing in
[J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter Languages*
(§2, p. 4)][eremondi2019density]. -/
def reversalCount {β : Type*} [LinearOrder β] (v : List β) : ℕ :=
  ((v.zip v.tail).map fun p =>
    if p.1 < p.2 then (1 : SignType) else if p.2 < p.1 then -1 else 0).signVariations

section reversalCount

variable {β : Type*} [LinearOrder β]

-- The directions of the strict changes of a list: `true` for an increase, `false` for a decrease.
private def changeDirs (v : List β) : List Bool :=
  (v.zip v.tail).filterMap fun p => if p.1 = p.2 then none else some (decide (p.1 < p.2))

-- The number of adjacent pairs of distinct entries in a list of booleans.
private def switches (s : List Bool) : ℕ :=
  ((s.zip s.tail).filter fun p => p.1 != p.2).length

private theorem changeDirs_nil : changeDirs ([] : List β) = [] := rfl

private theorem changeDirs_singleton (a : β) : changeDirs [a] = [] := rfl

private theorem changeDirs_cons_cons (a b : β) (t : List β) :
    changeDirs (a :: b :: t) =
      (if a = b then [] else [decide (a < b)]) ++ changeDirs (b :: t) := by
  simp only [changeDirs, List.tail_cons, List.zip_cons_cons, List.filterMap_cons]
  split_ifs <;> simp

private theorem changeDirs_cons (a : β) (l : List β) :
    changeDirs (a :: l) =
      (match l.head? with
        | none => []
        | some b => if a = b then [] else [decide (a < b)]) ++ changeDirs l := by
  cases l with
  | nil => rfl
  | cons b t => exact changeDirs_cons_cons a b t

private theorem changeDirs_append_cons (u : List β) (b : β) (w : List β) :
    changeDirs (u ++ b :: w) = changeDirs (u ++ [b]) ++ changeDirs (b :: w) := by
  induction u with
  | nil => simp [changeDirs_singleton]
  | cons a u ih =>
    have hhead : (u ++ b :: w).head? = (u ++ [b]).head? := by cases u <;> rfl
    rw [List.cons_append, List.cons_append, changeDirs_cons, changeDirs_cons, hhead, ih,
      List.append_assoc]

private theorem switches_cons (x : Bool) (l : List Bool) :
    switches (x :: l) =
      (match l.head? with
        | none => 0
        | some y => if x = y then 0 else 1) + switches l := by
  cases l with
  | nil => rfl
  | cons y t =>
    simp only [switches, List.tail_cons, List.zip_cons_cons, List.filter_cons, List.head?_cons]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Nat.add_comm]

private theorem signVariations_eq_switches (l : List SignType) :
    l.signVariations =
      switches (l.filterMap fun x => if x = 0 then none else some (decide (0 < x))) := by
  match l with
  | [] => rfl
  | .zero :: l =>
    have ih := signVariations_eq_switches l
    simp only [SignType.zero_eq_zero] at ih ⊢
    rw [List.signVariations_zero_cons, ih]
    simp
  | [x] => cases x <;> rfl
  | x :: .zero :: l =>
    have ih := signVariations_eq_switches (x :: l)
    simp only [SignType.zero_eq_zero] at ih ⊢
    rw [List.signVariations_cons_zero_cons, ih]
    cases x <;> simp
  | .neg :: .neg :: l =>
    have ih := signVariations_eq_switches (.neg :: l)
    rw [List.signVariations_cons_cons_of_ne_zero _ (by decide) (by decide), ih]
    simp [switches_cons]
  | .neg :: .pos :: l =>
    have ih := signVariations_eq_switches (.pos :: l)
    rw [List.signVariations_cons_cons_of_ne_zero _ (by decide) (by decide), ih]
    simp [switches_cons]
    omega
  | .pos :: .neg :: l =>
    have ih := signVariations_eq_switches (.neg :: l)
    rw [List.signVariations_cons_cons_of_ne_zero _ (by decide) (by decide), ih]
    simp [switches_cons]
    omega
  | .pos :: .pos :: l =>
    have ih := signVariations_eq_switches (.pos :: l)
    rw [List.signVariations_cons_cons_of_ne_zero _ (by decide) (by decide), ih]
    simp [switches_cons]
termination_by l.length

private theorem reversalCount_eq_switches (v : List β) :
    reversalCount v = switches (changeDirs v) := by
  rw [reversalCount, signVariations_eq_switches, List.filterMap_map, changeDirs]
  congr 1
  refine List.filterMap_congr rfl fun p _ => ?_
  rcases lt_trichotomy p.1 p.2 with h | h | h
  · simp [h, h.ne]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

private theorem switches_append_le (s t : List Bool) :
    switches (s ++ t) ≤ switches s + switches t + 1 := by
  induction s with
  | nil => simp [switches]
  | cons x s ih =>
    rw [List.cons_append, switches_cons, switches_cons]
    cases s with
    | nil =>
      have : (match t.head? with
          | none => 0
          | some y => if x = y then 0 else 1) ≤ 1 := by
        split
        · omega
        · split <;> omega
      simp only [List.nil_append, List.head?_nil] at ih ⊢
      simp only [switches] at ih ⊢
      omega
    | cons y s =>
      simp only [List.cons_append, List.head?_cons] at ih ⊢
      omega

private theorem switches_eq_zero_of_forall_eq (s : List Bool) (b : Bool)
    (h : ∀ x ∈ s, x = b) : switches s = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [switches_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    cases s with
    | nil => rfl
    | cons y s =>
      simp [h x List.mem_cons_self, h y (List.mem_cons_of_mem _ List.mem_cons_self)]

private theorem forall_changeDirs_of_isChain_le {v : List β} (h : v.IsChain (· ≤ ·)) :
    ∀ x ∈ changeDirs v, x = true := by
  induction v with
  | nil => simp [changeDirs_nil]
  | cons a t ih =>
    cases t with
    | nil => simp [changeDirs_singleton]
    | cons b t =>
      rw [List.isChain_cons_cons] at h
      rw [changeDirs_cons_cons]
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · split_ifs at hx with hab
        · simp at hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact decide_eq_true (lt_of_le_of_ne h.1 hab)
      · exact ih h.2 x hx

private theorem forall_changeDirs_of_isChain_ge {v : List β} (h : v.IsChain (· ≥ ·)) :
    ∀ x ∈ changeDirs v, x = false := by
  induction v with
  | nil => simp [changeDirs_nil]
  | cons a t ih =>
    cases t with
    | nil => simp [changeDirs_singleton]
    | cons b t =>
      rw [List.isChain_cons_cons] at h
      rw [changeDirs_cons_cons]
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · split_ifs at hx with hab
        · simp at hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact decide_eq_false (not_lt.2 h.1)
      · exact ih h.2 x hx

-- A sequence that never decreases switches direction zero times.
theorem reversalCount_eq_zero_of_isChain_le {v : List β} (h : v.IsChain (· ≤ ·)) :
    reversalCount v = 0 := by
  rw [reversalCount_eq_switches]
  exact switches_eq_zero_of_forall_eq _ true (forall_changeDirs_of_isChain_le h)

-- A sequence that never increases switches direction zero times.
theorem reversalCount_eq_zero_of_isChain_ge {v : List β} (h : v.IsChain (· ≥ ·)) :
    reversalCount v = 0 := by
  rw [reversalCount_eq_switches]
  exact switches_eq_zero_of_forall_eq _ false (forall_changeDirs_of_isChain_ge h)

-- Cutting a sequence at one of its entries, and keeping that entry in both parts, loses at most
-- one switch.
theorem reversalCount_append_cons_le (u : List β) (b : β) (w : List β) :
    reversalCount (u ++ b :: w) ≤ reversalCount (u ++ [b]) + reversalCount (b :: w) + 1 := by
  rw [reversalCount_eq_switches, reversalCount_eq_switches, reversalCount_eq_switches,
    changeDirs_append_cons u b w]
  exact switches_append_le _ _

-- A sequence that first never decreases and then never increases has reversal count at most one.
theorem reversalCount_le_one_of_isChain {u : List β} {b : β} {w : List β}
    (hu : (u ++ [b]).IsChain (· ≤ ·)) (hw : (b :: w).IsChain (· ≥ ·)) :
    reversalCount (u ++ b :: w) ≤ 1 := by
  have := reversalCount_append_cons_le u b w
  rw [reversalCount_eq_zero_of_isChain_le hu, reversalCount_eq_zero_of_isChain_ge hw] at this
  omega

-- Appending a value `y` after a last value `x` appends the direction of the change from `x` to `y`.
private theorem changeDirs_concat {v : List β} {x : β} (hx : v.getLast? = some x) (y : β) :
    changeDirs (v ++ [y]) = changeDirs v ++ (if x = y then [] else [decide (x < y)]) := by
  obtain ⟨u, rfl⟩ : ∃ u, v = u ++ [x] :=
    ⟨v.dropLast, (List.dropLast_append_getLast? x hx).symm⟩
  rw [List.append_assoc, List.singleton_append, changeDirs_append_cons u x [y],
    changeDirs_cons_cons, changeDirs_singleton, List.append_nil]

private theorem switches_concat (s : List Bool) (d : Bool) :
    switches (s ++ [d]) = switches s +
      (match s.getLast? with
        | none => 0
        | some d' => if d' = d then 0 else 1) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [List.cons_append, switches_cons, switches_cons, ih]
    cases s with
    | nil => simp [switches]
    | cons y s =>
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]
      omega

-- The direction of the last strict change of a list, if any.
private def lastDir (v : List β) : Option Bool := (changeDirs v).getLast?

private theorem lastDir_singleton (a : β) : lastDir [a] = none := rfl

private theorem lastDir_concat {v : List β} {x : β} (hx : v.getLast? = some x) (y : β) :
    lastDir (v ++ [y]) = if x = y then lastDir v else some (decide (x < y)) := by
  rw [lastDir, changeDirs_concat hx]
  split_ifs <;> simp [lastDir]

private theorem reversalCount_concat {v : List β} {x : β} (hx : v.getLast? = some x) (y : β) :
    reversalCount (v ++ [y]) = reversalCount v +
      (if x = y then 0 else
        match lastDir v with
        | none => 0
        | some d => if d = decide (x < y) then 0 else 1) := by
  rw [reversalCount_eq_switches, reversalCount_eq_switches, changeDirs_concat hx]
  split_ifs
  · simp
  · rw [switches_concat]
    rfl

-- Extending a sequence never lowers its reversal count.
theorem reversalCount_le_reversalCount_append (v w : List β) :
    reversalCount v ≤ reversalCount (v ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w y ih =>
    rw [← List.append_assoc]
    cases h : (v ++ w).getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff, List.append_eq_nil_iff] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Nat.zero_le _
    | some x =>
      rw [reversalCount_concat h]
      omega

-- A chain whose head is outside a phase that it can never re-enter, along which the values do not
-- increase outside the phase, has nonincreasing values.
private theorem isChain_ge_of_phase {γ : Type*} {R : γ → γ → Prop} (P : γ → Prop) (f : γ → β)
    (h₂ : ∀ ⦃x y⦄, R x y → ¬ P y → f y ≤ f x) (h₃ : ∀ ⦃x y⦄, R x y → ¬ P x → ¬ P y) :
    ∀ {l : List γ}, l.IsChain R → (∀ x ∈ l.head?, ¬ P x) → (l.map f).IsChain (· ≥ ·)
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.isChain_singleton _
  | x :: y :: l, hl, hx => by
    rw [List.isChain_cons_cons] at hl
    have hPx : ¬ P x := hx x rfl
    have hPy : ¬ P y := h₃ hl.1 hPx
    have ih := isChain_ge_of_phase P f h₂ h₃ hl.2 (by simpa using hPy)
    rw [List.map_cons] at ih
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    exact ⟨h₂ hl.1 hPy, ih⟩

private theorem exists_unimodal_of_phase {γ : Type*} {R : γ → γ → Prop} (P : γ → Prop)
    (f : γ → β) (h₁ : ∀ ⦃x y⦄, R x y → P y → P x ∧ f x ≤ f y)
    (h₂ : ∀ ⦃x y⦄, R x y → ¬ P y → f y ≤ f x) (h₃ : ∀ ⦃x y⦄, R x y → ¬ P x → ¬ P y) :
    ∀ {l : List γ}, l ≠ [] → l.IsChain R → ∃ u b w, l.map f = u ++ b :: w ∧
      (u ++ [b]).IsChain (· ≤ ·) ∧ (b :: w).IsChain (· ≥ ·)
  | [], h, _ => (h rfl).elim
  | [x], _, _ => ⟨[], f x, [], rfl, List.isChain_singleton _, List.isChain_singleton _⟩
  | x :: y :: l, _, hl => by
    rw [List.isChain_cons_cons] at hl
    by_cases hy : P y
    · obtain ⟨u, b, w, heq, hu, hw⟩ :=
        exists_unimodal_of_phase P f h₁ h₂ h₃ (List.cons_ne_nil _ _) hl.2
      refine ⟨f x :: u, b, w, by simp [heq], ?_, hw⟩
      have hhead : (u ++ [b]).head? = some (f y) := by
        have : ((y :: l).map f).head? = some (f y) := rfl
        rw [heq] at this
        cases u <;> simpa using this
      rw [List.cons_append, List.isChain_cons]
      refine ⟨fun z hz => ?_, hu⟩
      rw [hhead, Option.mem_some_iff] at hz
      subst hz
      exact (h₁ hl.1 hy).2
    · have hge := isChain_ge_of_phase P f h₂ h₃ hl.2 (by simpa using hy)
      refine ⟨[], f x, (y :: l).map f, rfl, List.isChain_singleton _, ?_⟩
      rw [List.map_cons] at hge ⊢
      exact List.isChain_cons_cons.2 ⟨h₂ hl.1 hy, hge⟩

-- Let `R` be a step relation and `P` a phase of its states that is entered only from itself, is
-- never re-entered once left, inside which steps do not lower the value `f`, and outside which
-- steps do not raise it. Then along every `R`-chain the values of `f` change direction at most
-- once.
theorem reversalCount_map_le_one_of_phase {γ : Type*} {R : γ → γ → Prop} (P : γ → Prop)
    (f : γ → β) (h₁ : ∀ ⦃x y⦄, R x y → P y → P x ∧ f x ≤ f y)
    (h₂ : ∀ ⦃x y⦄, R x y → ¬ P y → f y ≤ f x) (h₃ : ∀ ⦃x y⦄, R x y → ¬ P x → ¬ P y)
    {l : List γ} (hl : l.IsChain R) : reversalCount (l.map f) ≤ 1 := by
  rcases eq_or_ne l [] with rfl | hne
  · simp [reversalCount]
  · obtain ⟨u, b, w, heq, hu, hw⟩ := exists_unimodal_of_phase P f h₁ h₂ h₃ hne hl
    rw [heq]
    exact reversalCount_le_one_of_isChain hu hw

end reversalCount

namespace OneWayCounterMachine

variable {ι Q α : Type*}

/-- **Reversal-bounded counter machine.** For a natural number $l$, a one-way counter machine $M$
is $l$-reversal-bounded when, along every accepting computation $C_0, \dots, C_n$ of $M$ on every
input word, every counter changes direction at most $l$ times: for each counter $i$, the reversal
count of the sequence of its values in $C_0, \dots, C_n$ (the number of times it turns from
increasing to decreasing or back, once steps that leave the counter unchanged are dropped) is at
most $l$. Computations that do not accept are not constrained.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density]. -/
def IsReversalBounded (M : OneWayCounterMachine ι Q α) (l : ℕ) : Prop :=
  ∀ (w : List α) (cs : List (Config ι Q α)), M.IsAcceptingComputation w cs →
    ∀ i, reversalCount (cs.map fun c => c.counters i) ≤ l

/-- **Deterministic counter machine.** A one-way counter machine is deterministic when its
transition relation $\delta$ is a partial function: for every state $q$, tape symbol $a$ (an input
letter or the right end-marker) and zero-test vector $z$ (which counters are zero), the set
$\delta(q, a, z)$ of the transitions from $q$ reading $a$ with zero tests $z$ has at most one
element.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density]. -/
def IsDeterministic (M : OneWayCounterMachine ι Q α) : Prop :=
  ∀ q a z, (M.trans q a z).Subsingleton

/-- **Real-time counter machine.** A one-way counter machine with transition relation $\delta$ is
real-time when every transition moves the input head right: for every state $q$, tape symbol $a$
(an input letter or the right end-marker) and zero-test vector $z$ (which counters are zero), every
transition $(p, d, e) \in \delta(q, a, z)$, with next state $p$, head move $d$ and counter
increments $e$, has $d = \mathrm{R}$, the move of the input head one cell to the right (rather than
$\mathrm{S}$, which keeps it in place).

Source: introduced here. -/
def IsRealTime (M : OneWayCounterMachine ι Q α) : Prop :=
  ∀ ⦃q a z p d e⦄, (p, d, e) ∈ M.trans q a z → d = Move.right

end OneWayCounterMachine

/-- **The class $\mathrm{NCM}(k, l)$.** For natural numbers $k$ and $l$ and an input alphabet
$\alpha$, $\mathrm{NCM}(k, l)$ is the set of the languages $L(M)$ over $\alpha$ of the
$l$-reversal-bounded one-way $k$-counter machines $M$ with a finite set of states, where $L(M)$
consists of the words that $M$ accepts. The machines may be nondeterministic.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density], where the input alphabet is finite. -/
def NCM (α : Type*) (k l : ℕ) : Set (Language α) :=
  {L | ∃ (Q : Type) (_ : Finite Q) (M : OneWayCounterMachine (Fin k) Q α),
    M.IsReversalBounded l ∧ Acceptor.language M = L}

/-- **The class $\mathrm{DCM}(k, l)$.** For natural numbers $k$ and $l$ and an input alphabet
$\alpha$, $\mathrm{DCM}(k, l)$ is the set of the languages $L(M)$ over $\alpha$ of the
deterministic $l$-reversal-bounded one-way $k$-counter machines $M$ with a finite set of states,
where $L(M)$ consists of the words that $M$ accepts and a deterministic machine has at most one
transition for each state, tape symbol and zero-test vector.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density], where the input alphabet is finite. -/
def DCM (α : Type*) (k l : ℕ) : Set (Language α) :=
  {L | ∃ (Q : Type) (_ : Finite Q) (M : OneWayCounterMachine (Fin k) Q α),
    M.IsDeterministic ∧ M.IsReversalBounded l ∧ Acceptor.language M = L}

/-- **The class $\mathrm{NCM}$.** For an input alphabet $\alpha$, $\mathrm{NCM}$ is the union of the
classes $\mathrm{NCM}(k, l)$ over all natural numbers $k$ and $l$: the languages over $\alpha$
accepted by some $l$-reversal-bounded one-way $k$-counter machine with a finite set of states, for
some $k$ and $l$.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density], where the input alphabet is finite. -/
def NCMUnion (α : Type*) : Set (Language α) :=
  ⋃ (k : ℕ) (l : ℕ), NCM α k l

/-- **The class $\mathrm{DCM}$.** For an input alphabet $\alpha$, $\mathrm{DCM}$ is the union of the
classes $\mathrm{DCM}(k, l)$ over all natural numbers $k$ and $l$: the languages over $\alpha$
accepted by some deterministic $l$-reversal-bounded one-way $k$-counter machine with a finite set
of states, for some $k$ and $l$.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density], where the input alphabet is finite. -/
def DCMUnion (α : Type*) : Set (Language α) :=
  ⋃ (k : ℕ) (l : ℕ), DCM α k l

/-- **The class $\mathrm{NCA}$.** For an input alphabet $\alpha$, $\mathrm{NCA}$ is the set of the
languages $L(M)$ over $\alpha$ of the one-way $1$-counter machines $M$ with a finite set of states,
with no bound on the reversals of the counter, where $L(M)$ consists of the words that $M$
accepts. The machines may be nondeterministic.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density], where the input alphabet is finite. -/
def NCA (α : Type*) : Set (Language α) :=
  {L | ∃ (Q : Type) (_ : Finite Q) (M : OneWayCounterMachine (Fin 1) Q α), Acceptor.language M = L}

/-! ### Simulating reversals with one-reversal counters -/

namespace OneWayCounterMachine

variable {ι ι' Q α : Type*}

section reindex

-- The machine `M` with its counters renamed along `σ`.
private def reindex (M : OneWayCounterMachine ι Q α) (σ : ι ≃ ι') :
    OneWayCounterMachine ι' Q α where
  trans q a z := {x | (x.1, x.2.1, x.2.2 ∘ σ) ∈ M.trans q a (z ∘ σ)}
  init := M.init
  accept := M.accept
  nonneg_of_zero := by
    intro q a z p d e h i hz
    simpa using M.nonneg_of_zero h (σ.symm i) (by simpa using hz)

-- A configuration with its counters renamed along `σ`.
private def Config.reindex (σ : ι ≃ ι') (c : Config ι Q α) : Config ι' Q α :=
  ⟨c.state, c.tape, c.counters ∘ σ.symm⟩

private theorem step_reindex {M : OneWayCounterMachine ι Q α} (σ : ι ≃ ι')
    {c d : Config ι Q α} (h : M.Step c d) :
    (M.reindex σ).Step (Config.reindex σ c) (Config.reindex σ d) := by
  cases h with
  | @stay q p a t c c' e h hc =>
    refine Step.stay (e := e ∘ σ.symm) ?_ fun i => hc (σ.symm i)
    change (p, Move.stay, e ∘ σ.symm ∘ σ) ∈
      M.trans q a ((fun i => decide (c (σ.symm i) ≠ 0)) ∘ σ)
    simpa [Function.comp_def] using h
  | @right q p a t c c' e h hc =>
    refine Step.right (e := e ∘ σ.symm) ?_ fun i => hc (σ.symm i)
    change (p, Move.right, e ∘ σ.symm ∘ σ) ∈
      M.trans q a ((fun i => decide (c (σ.symm i) ≠ 0)) ∘ σ)
    simpa [Function.comp_def] using h

private theorem step_of_step_reindex {M : OneWayCounterMachine ι Q α} (σ : ι ≃ ι')
    {c d : Config ι' Q α} (h : (M.reindex σ).Step c d) :
    M.Step (Config.reindex σ.symm c) (Config.reindex σ.symm d) := by
  cases h with
  | @stay q p a t c c' e h hc =>
    exact Step.stay (e := e ∘ σ) h fun i => hc (σ i)
  | @right q p a t c c' e h hc =>
    exact Step.right (e := e ∘ σ) h fun i => hc (σ i)

private theorem language_reindex (M : OneWayCounterMachine ι Q α) (σ : ι ≃ ι') :
    Acceptor.language (M.reindex σ) = Acceptor.language M := by
  ext w
  constructor
  · rintro ⟨c, hc, hacc, htape⟩
    exact ⟨Config.reindex σ.symm c, Relation.ReflTransGen.lift (Config.reindex σ.symm)
      (fun _ _ h => step_of_step_reindex σ h) _ _ hc, hacc, htape⟩
  · rintro ⟨c, hc, hacc, htape⟩
    exact ⟨Config.reindex σ c, Relation.ReflTransGen.lift (Config.reindex σ)
      (fun _ _ h => step_reindex σ h) _ _ hc, hacc, htape⟩

private theorem IsDeterministic.reindex {M : OneWayCounterMachine ι Q α}
    (hM : M.IsDeterministic) (σ : ι ≃ ι') : (M.reindex σ).IsDeterministic := by
  rintro q a z ⟨p, d, e⟩ hx ⟨p', d', e'⟩ hy
  have h := hM q a (z ∘ σ) hx hy
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, he⟩ := h
  have : e = e' := funext fun i => by simpa using congrFun he (σ.symm i)
  rw [this]

private theorem IsReversalBounded.reindex {M : OneWayCounterMachine ι Q α} {l : ℕ}
    (hM : M.IsReversalBounded l) (σ : ι ≃ ι') : (M.reindex σ).IsReversalBounded l := by
  rintro w cs ⟨hhead, hchain, c, hc, hacc, htape⟩ i
  have hcs : M.IsAcceptingComputation w (cs.map (Config.reindex σ.symm)) := by
    refine ⟨?_, List.isChain_map_of_isChain _ (fun _ _ h => step_of_step_reindex σ h) hchain,
      Config.reindex σ.symm c, ?_, hacc, htape⟩
    · rw [List.head?_map, hhead]
      rfl
    · rw [List.getLast?_map, Option.mem_def.1 hc]
      rfl
  have := hM w _ hcs (σ.symm i)
  simpa [List.map_map, Function.comp_def, Config.reindex] using this

end reindex

section oneReversal

variable {n : ℕ}

-- The first index `t ≤ j` whose zero test reads nonzero.
private def firstNonzero (j : Fin (n + 1)) (z : Fin (n + 1) → Bool) : Option (Fin (n + 1)) :=
  (List.finRange (n + 1)).find? fun t => decide (t ≤ j) && z t

private theorem firstNonzero_spec {j t : Fin (n + 1)} {z : Fin (n + 1) → Bool}
    (h : firstNonzero j z = some t) : t ≤ j ∧ z t = true := by
  simpa using List.find?_some h

private theorem exists_firstNonzero {j t : Fin (n + 1)} {z : Fin (n + 1) → Bool} (ht : t ≤ j)
    (hz : z t = true) : ∃ t', firstNonzero j z = some t' := by
  rw [← Option.isSome_iff_exists, Option.isSome_iff_ne_none]
  intro h
  rw [firstNonzero, List.find?_eq_none] at h
  exact h t (List.mem_finRange t) (by simp [ht, hz])

-- The phase of a simulated counter is the index `j` of the one-reversal counter that receives its
-- increments and whether its last strict change was a decrease. One step of the simulated counter
-- by `s` updates the phase and gives the increments of the `n + 1` simulating counters, whose zero
-- tests are `z`; `none` when the simulation stops.
private def phaseStep (j : Fin (n + 1)) (down : Bool) (z : Fin (n + 1) → Bool) :
    SignType → Option ((Fin (n + 1) × Bool) × (Fin (n + 1) → SignType))
  | .zero => some ((j, down), 0)
  | .pos =>
    if down then
      if h : j.val + 1 < n + 1 then some ((⟨j.val + 1, h⟩, false), Pi.single ⟨j.val + 1, h⟩ 1)
      else none
    else some ((j, false), Pi.single j 1)
  | .neg => (firstNonzero j z).map fun t => ((j, true), Pi.single t (-1))

private theorem phaseStep_cases {j : Fin (n + 1)} {down : Bool} {z : Fin (n + 1) → Bool}
    {s : SignType} {p : Fin (n + 1) × Bool} {f : Fin (n + 1) → SignType}
    (h : phaseStep j down z s = some (p, f)) :
    (s = 0 ∧ p.1 = j ∧ p.2 = down ∧ f = 0) ∨
      (s = 1 ∧ down = true ∧ (p.1 : ℕ) = j + 1 ∧ p.2 = false ∧ f = Pi.single p.1 1) ∨
      (s = 1 ∧ down = false ∧ p.1 = j ∧ p.2 = false ∧ f = Pi.single j 1) ∨
      (s = -1 ∧ p.1 = j ∧ p.2 = true ∧ ∃ t, t ≤ j ∧ z t = true ∧ f = Pi.single t (-1)) := by
  cases s with
  | zero =>
    simp only [phaseStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  | pos =>
    cases down with
    | true =>
      simp only [phaseStep, ↓reduceIte] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
      · simp at h
    | false =>
      simp only [phaseStep, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
  | neg =>
    simp only [phaseStep, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨t, ht, rfl, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inr
      ⟨rfl, rfl, rfl, t, (firstNonzero_spec ht).1, (firstNonzero_spec ht).2, rfl⟩))

private theorem sum_phaseStep {j : Fin (n + 1)} {down : Bool} {z : Fin (n + 1) → Bool}
    {s : SignType} {p : Fin (n + 1) × Bool} {f : Fin (n + 1) → SignType}
    (h : phaseStep j down z s = some (p, f)) : ∑ t, (f t : ℤ) = s := by
  rcases phaseStep_cases h with ⟨rfl, -, -, rfl⟩ | ⟨rfl, -, -, -, rfl⟩ | ⟨rfl, -, -, -, rfl⟩ |
      ⟨rfl, -, -, t, -, -, rfl⟩
  · simp
  · rw [Finset.sum_eq_single p.1 (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · rw [Finset.sum_eq_single t (fun b _ hb => by simp [hb]) (by simp)]
    simp

-- The simulating machine: each counter `i` of `M` becomes the `n + 1` counters `(i, t)`, each of
-- which first only increases and then only decreases. The state records the phase of every counter.
private def oneReversal (M : OneWayCounterMachine ι Q α) (n : ℕ) :
    OneWayCounterMachine (ι × Fin (n + 1)) (Q × (ι → Fin (n + 1) × Bool)) α where
  trans s a z := {x | ∃ e : ι → SignType,
    (x.1.1, x.2.1, e) ∈ M.trans s.1 a (fun i => decide (∃ t, z (i, t) = true)) ∧
      ∀ i, phaseStep (s.2 i).1 (s.2 i).2 (fun t => z (i, t)) (e i) =
        some (x.1.2 i, fun t => x.2.2 (i, t))}
  init := (M.init, fun _ => (0, false))
  accept := {s | s.1 ∈ M.accept}
  nonneg_of_zero := by
    rintro ⟨q, ph⟩ a z ⟨p, ph'⟩ d e' ⟨e, -, he⟩ ⟨i, t⟩ hz
    rcases phaseStep_cases (he i) with ⟨-, -, -, hf⟩ | ⟨-, -, -, -, hf⟩ | ⟨-, -, -, -, hf⟩ |
        ⟨-, -, -, t₀, -, ht₀, hf⟩
    · have := congrFun hf t
      simp only at this
      rw [this]
      rfl
    · have := congrFun hf t
      simp only at this
      rw [this, Pi.single_apply]
      split_ifs <;> decide
    · have := congrFun hf t
      simp only at this
      rw [this, Pi.single_apply]
      split_ifs <;> decide
    · have := congrFun hf t
      simp only at this
      rw [this, Pi.single_apply]
      split_ifs with h
      · subst h
        simp_all
      · decide

private theorem decide_exists_ne_zero (C : ι × Fin (n + 1) → ℕ) (i : ι) :
    decide (∃ t, decide (C (i, t) ≠ 0) = true) = decide (∑ t, C (i, t) ≠ 0) := by
  simp [Finset.sum_eq_zero_iff]

-- The configuration of `M` that a configuration of the simulating machine stands for: each counter
-- of `M` is the sum of its simulating counters.
private def proj (c : Config (ι × Fin (n + 1)) (Q × (ι → Fin (n + 1) × Bool)) α) :
    Config ι Q α :=
  ⟨c.state.1, c.tape, fun i => ∑ t, c.counters (i, t)⟩

private theorem sum_counters_eq {C C' : ι × Fin (n + 1) → ℕ} {e' : ι × Fin (n + 1) → SignType}
    {i : ι} {s : SignType} (hc : ∀ x, (C' x : ℤ) = C x + e' x) (hs : ∑ t, (e' (i, t) : ℤ) = s) :
    ((∑ t, C' (i, t) : ℕ) : ℤ) = ((∑ t, C (i, t) : ℕ) : ℤ) + s := by
  push_cast
  simp only [hc, Finset.sum_add_distrib, hs]

private theorem step_proj {M : OneWayCounterMachine ι Q α}
    {c d : Config (ι × Fin (n + 1)) (Q × (ι → Fin (n + 1) × Bool)) α}
    (h : (M.oneReversal n).Step c d) : M.Step (proj c) (proj d) := by
  cases h with
  | @stay s p a t C C' e' h hc =>
    obtain ⟨e, hmem, hph⟩ := h
    refine Step.stay (e := e) ?_ fun i => sum_counters_eq hc (sum_phaseStep (hph i))
    simpa [proj, decide_exists_ne_zero] using hmem
  | @right s p a t C C' e' h hc =>
    obtain ⟨e, hmem, hph⟩ := h
    refine Step.right (e := e) ?_ fun i => sum_counters_eq hc (sum_phaseStep (hph i))
    simpa [proj, decide_exists_ne_zero] using hmem

private theorem language_oneReversal_subset (M : OneWayCounterMachine ι Q α) (n : ℕ) (w : List α)
    (hw : w ∈ Acceptor.language (M.oneReversal n)) : w ∈ Acceptor.language M := by
  obtain ⟨c, hc, hacc, htape⟩ := hw
  refine ⟨proj c, ?_, hacc, htape⟩
  have := Relation.ReflTransGen.lift proj (fun _ _ h => step_proj h) _ _ hc
  simp only [Function.onFun] at this
  convert this using 2 <;> simp [proj, oneReversal]

private theorem IsDeterministic.oneReversal {M : OneWayCounterMachine ι Q α}
    (hM : M.IsDeterministic) (n : ℕ) : (M.oneReversal n).IsDeterministic := by
  rintro s a z ⟨⟨p, ph⟩, d, e'⟩ ⟨e, hx, hxph⟩ ⟨⟨p₂, ph₂⟩, d₂, e'₂⟩ ⟨e₂, hy, hyph⟩
  have h := hM _ _ _ hx hy
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hi : ∀ i, ph i = ph₂ i ∧ (fun t => e' (i, t)) = fun t => e'₂ (i, t) := fun i => by
    have := (hxph i).symm.trans (hyph i)
    simpa only [Option.some.injEq, Prod.mk.injEq] using this
  have hph : ph = ph₂ := funext fun i => (hi i).1
  have he : e' = e'₂ := funext fun x => congrFun (hi x.1).2 x.2
  rw [hph, he]

-- Each simulating counter changes direction at most once, along every computation.
private theorem isReversalBounded_oneReversal (M : OneWayCounterMachine ι Q α) (n : ℕ) :
    (M.oneReversal n).IsReversalBounded 1 := by
  rintro w cs ⟨-, hchain, -⟩ ⟨i, t⟩
  -- The counter `(i, t)` may increase only while the phase of `i` is before `t`, or at `t` and
  -- not yet decreasing.
  have key : ∀ {c d : Config (ι × Fin (n + 1)) (Q × (ι → Fin (n + 1) × Bool)) α},
      (M.oneReversal n).Step c d → ∃ (s : SignType) (f : Fin (n + 1) → SignType),
        phaseStep (c.state.2 i).1 (c.state.2 i).2 (fun t => decide (c.counters (i, t) ≠ 0)) s =
          some (d.state.2 i, f) ∧ ∀ t, (d.counters (i, t) : ℤ) = c.counters (i, t) + f t := by
    intro c d h
    cases h with
    | @stay s p a t C C' e' h hc =>
      obtain ⟨e, -, hph⟩ := h
      exact ⟨e i, _, hph i, fun t => hc (i, t)⟩
    | @right s p a t C C' e' h hc =>
      obtain ⟨e, -, hph⟩ := h
      exact ⟨e i, _, hph i, fun t => hc (i, t)⟩
  refine reversalCount_map_le_one_of_phase
    (fun c => ((c.state.2 i).1 : ℕ) < t ∨ (((c.state.2 i).1 : ℕ) = t ∧ (c.state.2 i).2 = false))
    (fun c => c.counters (i, t)) ?_ ?_ ?_ hchain
  · intro c d h hP
    obtain ⟨s, f, hps, hcnt⟩ := key h
    have hct := hcnt t
    rcases phaseStep_cases hps with ⟨-, hj, hd, rfl⟩ | ⟨-, hd, hj, hd', rfl⟩ |
        ⟨-, hd, hj, hd', rfl⟩ | ⟨-, hj, hd', t₀, ht₀, -, rfl⟩
    · rw [hj, hd] at hP
      exact ⟨hP, by simp at hct; omega⟩
    · rw [hd'] at hP
      refine ⟨Or.inl (by omega), ?_⟩
      rw [Pi.single_apply] at hct
      split_ifs at hct <;> simp at hct <;> omega
    · rw [hj, hd'] at hP
      refine ⟨by rw [hd]; simpa using hP, ?_⟩
      rw [Pi.single_apply] at hct
      split_ifs at hct <;> simp at hct <;> omega
    · rw [hj, hd'] at hP
      have hlt : ((c.state.2 i).1 : ℕ) < t := by simpa using hP
      refine ⟨Or.inl hlt, ?_⟩
      have hne : t ≠ t₀ := by
        rintro rfl
        exact absurd ht₀ (not_le.2 (Fin.lt_def.2 hlt))
      simp [hne] at hct
      omega
  · intro c d h hP
    obtain ⟨s, f, hps, hcnt⟩ := key h
    have hct := hcnt t
    rcases phaseStep_cases hps with ⟨-, -, -, rfl⟩ | ⟨-, -, -, hd', rfl⟩ |
        ⟨-, -, hj, hd', rfl⟩ | ⟨-, -, -, t₀, -, -, rfl⟩
    · simp at hct
      omega
    · have hne : t ≠ (d.state.2 i).1 := fun h => hP (Or.inr ⟨by rw [h], hd'⟩)
      simp [hne] at hct
      omega
    · have hne : t ≠ (c.state.2 i).1 := fun h => hP (Or.inr ⟨by rw [hj, h], hd'⟩)
      simp [hne] at hct
      omega
    · rw [Pi.single_apply] at hct
      split_ifs at hct <;> simp at hct <;> omega
  · intro c d h hP hP'
    obtain ⟨s, f, hps, -⟩ := key h
    rcases phaseStep_cases hps with ⟨-, hj, hd, -⟩ | ⟨-, hd, hj, hd', -⟩ |
        ⟨-, hd, hj, hd', -⟩ | ⟨-, hj, hd', -⟩
    · rw [hj, hd] at hP'
      exact hP hP'
    · rw [hd] at hP
      rw [hd'] at hP'
      exact hP (Or.inl (by omega))
    · rw [hj, hd'] at hP'
      rw [hd] at hP
      exact hP (by simpa using hP')
    · rw [hj, hd'] at hP'
      exact hP (Or.inl (by simpa using hP'))

-- The invariant tying the phase `(j, down)` and the simulating counters `C` of one counter of `M`
-- to its value `x` and to the list `v` of its values so far.
private def CounterInv (j : Fin (n + 1)) (down : Bool) (C : Fin (n + 1) → ℕ) (x : ℕ)
    (v : List ℕ) : Prop :=
  ∑ t, C t = x ∧ (∀ t : Fin (n + 1), (j : ℕ) < t → C t = 0) ∧
    (down = true ↔ lastDir v = some false) ∧
    2 * (j : ℕ) + (if down then 1 else 0) = reversalCount v ∧ (lastDir v = none → x = 0) ∧
    v.getLast? = some x

private theorem counterInv_step {l : ℕ} {j : Fin (l / 2 + 1)} {down : Bool}
    {C : Fin (l / 2 + 1) → ℕ} {x y : ℕ} {s : SignType} {v : List ℕ}
    (hinv : CounterInv j down C x v) (hy : (y : ℤ) = x + s) (hs : x = 0 → 0 ≤ s)
    (hbound : reversalCount (v ++ [y]) ≤ l) :
    ∃ p f, phaseStep j down (fun t => decide (C t ≠ 0)) s = some (p, f) ∧
      ∃ C' : Fin (l / 2 + 1) → ℕ, (∀ t, (C' t : ℤ) = C t + f t) ∧
        CounterInv p.1 p.2 C' y (v ++ [y]) := by
  obtain ⟨hsum, hzero, hdown, hrev, hnone, hlast⟩ := hinv
  have hrc := reversalCount_concat hlast y
  have hld := lastDir_concat hlast y
  -- The new simulating counters, once the increments `f` add up to `s` and make none negative.
  have mk : ∀ (f : Fin (l / 2 + 1) → SignType), (∀ t, 0 ≤ (C t : ℤ) + f t) →
      ∑ t, (f t : ℤ) = s → ∃ C' : Fin (l / 2 + 1) → ℕ, (∀ t, (C' t : ℤ) = C t + f t) ∧
        ∑ t, C' t = y := fun f hf hfs => by
    refine ⟨fun t => ((C t : ℤ) + f t).toNat, fun t => Int.toNat_of_nonneg (hf t), ?_⟩
    have : ((∑ t, ((C t : ℤ) + f t).toNat : ℕ) : ℤ) = y := by
      push_cast
      simp only [Int.toNat_of_nonneg (hf _), Finset.sum_add_distrib, hfs, hy, ← hsum]
      push_cast
      rfl
    exact_mod_cast this
  -- Increments at one index `t₀` leave the simulating counters beyond the phase at zero.
  have beyond : ∀ (C' : Fin (l / 2 + 1) → ℕ) (t₀ : Fin (l / 2 + 1)) (a : SignType) (k : ℕ),
      (∀ t, (C' t : ℤ) = C t + ((Pi.single t₀ a : Fin (l / 2 + 1) → SignType) t : ℤ)) →
      (t₀ : ℕ) ≤ k → (j : ℕ) ≤ k → ∀ t : Fin (l / 2 + 1), k < t → C' t = 0 := by
    intro C' t₀ a k hC' ht₀ hj t ht
    have h1 := hC' t
    have h2 := hzero t (by omega)
    have hne : t ≠ t₀ := by rintro rfl; omega
    simp [hne, h2] at h1
    omega
  cases s with
  | zero =>
    have hxy : y = x := by simp at hy; omega
    subst hxy
    refine ⟨(j, down), 0, rfl, C, fun t => by simp, hsum, hzero, ?_, ?_, ?_, by simp⟩
    · simpa [hld] using hdown
    · simpa [hrc] using hrev
    · simpa [hld] using hnone
  | pos =>
    have hxy : y = x + 1 := by simp at hy; omega
    subst hxy
    cases down with
    | true =>
      have hd : lastDir v = some false := hdown.1 rfl
      have hr : reversalCount (v ++ [x + 1]) = reversalCount v + 1 := by simp [hrc, hd]
      have hj : (j : ℕ) + 1 < l / 2 + 1 := by simp at hrev; omega
      have hps : phaseStep j true (fun t => decide (C t ≠ 0)) .pos =
          some ((⟨j + 1, hj⟩, false), Pi.single ⟨j + 1, hj⟩ 1) := by
        simp only [phaseStep, ↓reduceIte, hj, ↓reduceDIte]
      obtain ⟨C', hC', hsum'⟩ := mk _ (fun t => by
        rw [Pi.single_apply]; split_ifs <;> simp; omega) (sum_phaseStep hps)
      refine ⟨_, _, hps, C', hC', hsum', beyond C' _ 1 _ hC' le_rfl (by simp), ?_, ?_,
        by simp [hld], by simp⟩
      · simp [hld]
      · simp at hrev
        simp [hr]
        omega
    | false =>
      have hd : lastDir v ≠ some false := fun h => by simpa using hdown.2 h
      have hr : reversalCount (v ++ [x + 1]) = reversalCount v := by
        rw [hrc]
        rcases h : lastDir v with _ | _ | _
        · simp
        · exact absurd h hd
        · simp
      have hps : phaseStep j false (fun t => decide (C t ≠ 0)) .pos =
          some ((j, false), Pi.single j 1) := by
        simp only [phaseStep, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨C', hC', hsum'⟩ := mk _ (fun t => by
        rw [Pi.single_apply]; split_ifs <;> simp; omega) (sum_phaseStep hps)
      refine ⟨_, _, hps, C', hC', hsum', beyond C' _ 1 _ hC' le_rfl le_rfl, ?_, ?_,
        by simp [hld], by simp⟩
      · simp [hld]
      · simp at hrev
        simp [hr]
        omega
  | neg =>
    have hx : x ≠ 0 := fun h => absurd (hs h) (by decide)
    have hxy : y + 1 = x := by simp at hy; omega
    subst hxy
    obtain ⟨t, ht⟩ : ∃ t, C t ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      exact hx (by rw [← hsum]; exact Finset.sum_eq_zero fun t _ => hcon t)
    have htj : t ≤ j := by
      by_contra h
      rw [not_le, Fin.lt_def] at h
      exact ht (hzero t h)
    obtain ⟨t₀, ht₀⟩ :=
      exists_firstNonzero (z := fun t => decide (C t ≠ 0)) htj (by simpa using ht)
    obtain ⟨ht₀j, ht₀C⟩ := firstNonzero_spec ht₀
    simp only [decide_eq_true_eq] at ht₀C
    have hps : phaseStep j down (fun t => decide (C t ≠ 0)) .neg =
        some ((j, true), Pi.single t₀ (-1)) := by
      simp only [phaseStep, ht₀, Option.map_some]
    obtain ⟨C', hC', hsum'⟩ := mk _ (fun t => by
      rw [Pi.single_apply]
      split_ifs with h
      · subst h; simp; omega
      · simp) (sum_phaseStep hps)
    refine ⟨_, _, hps, C', hC', hsum', beyond C' _ (-1) _ hC' (Fin.le_def.1 ht₀j) le_rfl, ?_,
      ?_, by simp [hld], by simp⟩
    · simp [hld]
    · have hr : reversalCount (v ++ [y]) = 2 * (j : ℕ) + 1 := by
        rw [hrc, ← hrev]
        rcases h : lastDir v with _ | _ | _
        · exact absurd (hnone h) hx
        · have : down = true := hdown.2 h
          simp [this]
        · have : down = false := by
            cases down
            · rfl
            · simpa [h] using hdown.1 rfl
          simp [this]
      simp [hr]

-- The invariant tying a configuration of the simulating machine to a configuration of `M` and to
-- the lists of the values of the counters of `M` so far.
private def SimInv {l : ℕ}
    (D : Config (ι × Fin (l / 2 + 1)) (Q × (ι → Fin (l / 2 + 1) × Bool)) α)
    (c : Config ι Q α) (vs : ι → List ℕ) : Prop :=
  D.state.1 = c.state ∧ D.tape = c.tape ∧
    ∀ i, CounterInv (D.state.2 i).1 (D.state.2 i).2 (fun t => D.counters (i, t)) (c.counters i)
      (vs i)

private theorem exists_step_of_simInv {M : OneWayCounterMachine ι Q α} {l : ℕ}
    {D : Config (ι × Fin (l / 2 + 1)) (Q × (ι → Fin (l / 2 + 1) × Bool)) α}
    {c c' : Config ι Q α} {vs : ι → List ℕ} (hinv : SimInv D c vs) (h : M.Step c c')
    (hbound : ∀ i, reversalCount (vs i ++ [c'.counters i]) ≤ l) :
    ∃ D', (M.oneReversal (l / 2)).Step D D' ∧ SimInv D' c' fun i => vs i ++ [c'.counters i] := by
  obtain ⟨⟨q₀, ph⟩, tape, C⟩ := D
  obtain ⟨hq, htape, hcnt⟩ := hinv
  cases h with
  | @stay q p a t cc cc' e h hc =>
    simp only at hq htape hcnt
    subst hq htape
    have hside : ∀ i, cc i = 0 → 0 ≤ e i := fun i hi => M.nonneg_of_zero h i (by simp [hi])
    choose pr f hps C' hC' hinv' using
      fun i => counterInv_step (hcnt i) (hc i) (hside i) (hbound i)
    have hz : (fun i => decide (∃ t, decide (C (i, t) ≠ 0) = true)) =
        fun i => decide (cc i ≠ 0) := funext fun i => by
      rw [decide_exists_ne_zero, (hcnt i).1]
    exact ⟨⟨(p, pr), a :: t, fun x => C' x.1 x.2⟩,
      Step.stay (e := fun x => f x.1 x.2) ⟨e, hz ▸ h, hps⟩ fun x => hC' x.1 x.2,
      rfl, rfl, hinv'⟩
  | @right q p a t cc cc' e h hc =>
    simp only at hq htape hcnt
    subst hq htape
    have hside : ∀ i, cc i = 0 → 0 ≤ e i := fun i hi => M.nonneg_of_zero h i (by simp [hi])
    choose pr f hps C' hC' hinv' using
      fun i => counterInv_step (hcnt i) (hc i) (hside i) (hbound i)
    have hz : (fun i => decide (∃ t, decide (C (i, t) ≠ 0) = true)) =
        fun i => decide (cc i ≠ 0) := funext fun i => by
      rw [decide_exists_ne_zero, (hcnt i).1]
    exact ⟨⟨(p, pr), t, fun x => C' x.1 x.2⟩,
      Step.right (e := fun x => f x.1 x.2) ⟨e, hz ▸ h, hps⟩ fun x => hC' x.1 x.2,
      rfl, rfl, hinv'⟩

-- The initial configuration of `M` on the input `w`.
private abbrev initCfg (M : OneWayCounterMachine ι Q α) (w : List α) : Config ι Q α :=
  ⟨M.init, w.map some ++ [none], fun _ => 0⟩

-- Every computation of `M` from the initial configuration on `w` whose counters switch direction
-- at most `l` times is followed by a computation of the simulating machine.
private theorem exists_reach_of_isChain {M : OneWayCounterMachine ι Q α} {l : ℕ} (w : List α)
    (cs : List (Config ι Q α)) (hchain : (M.initCfg w :: cs).IsChain M.Step)
    (hbound : ∀ i, reversalCount ((M.initCfg w :: cs).map fun c => c.counters i) ≤ l) :
    ∃ D, Relation.ReflTransGen (M.oneReversal (l / 2)).Step ((M.oneReversal (l / 2)).initCfg w) D ∧
      SimInv D ((M.initCfg w :: cs).getLast (List.cons_ne_nil _ _))
        fun i => (M.initCfg w :: cs).map fun c => c.counters i := by
  induction cs using List.reverseRecOn with
  | nil =>
    refine ⟨_, Relation.ReflTransGen.refl, rfl, rfl, fun i => ?_⟩
    refine ⟨by simp, fun t _ => rfl, ?_, rfl, fun _ => rfl, rfl⟩
    simp [oneReversal, lastDir_singleton]
  | append_singleton cs c' ih =>
    rw [← List.cons_append, List.isChain_append] at hchain
    obtain ⟨hchain, -, hlast⟩ := hchain
    have hstep : M.Step ((M.initCfg w :: cs).getLast (List.cons_ne_nil _ _)) c' :=
      hlast _ (List.getLast_mem_getLast? _) c' rfl
    have hmap : ∀ i, (M.initCfg w :: (cs ++ [c'])).map (fun c => c.counters i) =
        (M.initCfg w :: cs).map (fun c => c.counters i) ++ [c'.counters i] := fun i => by simp
    obtain ⟨D, hreach, hinv⟩ := ih hchain fun i =>
      (reversalCount_le_reversalCount_append _ [c'.counters i]).trans
        ((hmap i).symm ▸ hbound i)
    obtain ⟨D', hstep', hinv'⟩ :=
      exists_step_of_simInv hinv hstep fun i => (hmap i).symm ▸ hbound i
    refine ⟨D', hreach.tail hstep', ?_⟩
    have hl : (M.initCfg w :: (cs ++ [c'])).getLast (List.cons_ne_nil _ _) = c' := by simp
    rw [hl]
    convert hinv' using 1
    funext i
    exact hmap i

private theorem language_subset_oneReversal {M : OneWayCounterMachine ι Q α} {l : ℕ}
    (hM : M.IsReversalBounded l) (w : List α) (hw : w ∈ Acceptor.language M) :
    w ∈ Acceptor.language (M.oneReversal (l / 2)) := by
  obtain ⟨cs, hhead, hchain, c, hc, hacc, htape⟩ :=
    accepts_iff_exists_isAcceptingComputation.1 hw
  cases cs with
  | nil => simp at hhead
  | cons c₀ cs =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    obtain ⟨D, hreach, hq, htape', -⟩ := exists_reach_of_isChain w cs hchain
      fun i => hM w _ ⟨rfl, hchain, c, hc, hacc, htape⟩ i
    have hlast : (M.initCfg w :: cs).getLast (List.cons_ne_nil _ _) = c := by
      rw [Option.mem_def, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hc
      exact Option.some.inj hc
    refine ⟨D, hreach, ?_, ?_⟩
    · change D.state.1 ∈ M.accept
      rw [hq, hlast]
      exact hacc
    · rw [htape', hlast]
      exact htape

end oneReversal

end OneWayCounterMachine

/-- **One-reversal counters simulate reversal-bounded counters.** For natural numbers $k$ and $l$
and an input alphabet $\alpha$,
$\mathrm{NCM}(k, l) \subseteq \mathrm{NCM}(k (\lfloor l/2 \rfloor + 1), 1)$, where
$\lfloor l/2 \rfloor + 1 = \lceil (l+1)/2 \rceil$: every language over $\alpha$ accepted by an
$l$-reversal-bounded one-way $k$-counter machine with a finite set of states is accepted by a
$1$-reversal-bounded one-way counter machine with $k (\lfloor l/2 \rfloor + 1)$ counters and a
finite set of states.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density], which states that $\lceil (l+1)/2 \rceil$ counters
with one reversal each can simulate one counter with $l \ge 1$ reversals and cites for it
[O. H. Ibarra, *Reversal-bounded multicounter machines and their decision
problems*][ibarra1978reversal] (not read; unverified); the proof is derived here. -/
theorem NCM_subset_NCM_mul (α : Type*) (k l : ℕ) : NCM α k l ⊆ NCM α (k * (l / 2 + 1)) 1 := by
  rintro L ⟨Q, hQ, M, hM, rfl⟩
  refine ⟨Q × (Fin k → Fin (l / 2 + 1) × Bool), inferInstance,
    (M.oneReversal (l / 2)).reindex finProdFinEquiv,
    (OneWayCounterMachine.isReversalBounded_oneReversal M _).reindex _, ?_⟩
  rw [OneWayCounterMachine.language_reindex]
  ext w
  exact ⟨OneWayCounterMachine.language_oneReversal_subset M _ w,
    OneWayCounterMachine.language_subset_oneReversal hM w⟩

/-- **One-reversal counters simulate reversal-bounded counters, deterministically.** For natural
numbers $k$ and $l$ and an input alphabet $\alpha$,
$\mathrm{DCM}(k, l) \subseteq \mathrm{DCM}(k (\lfloor l/2 \rfloor + 1), 1)$, where
$\lfloor l/2 \rfloor + 1 = \lceil (l+1)/2 \rceil$: every language over $\alpha$ accepted by a
deterministic $l$-reversal-bounded one-way $k$-counter machine with a finite set of states is
accepted by a deterministic $1$-reversal-bounded one-way counter machine with
$k (\lfloor l/2 \rfloor + 1)$ counters and a finite set of states.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density], which states
$\mathrm{DCM}(1, l) \subseteq \mathrm{DCM}(\lceil (l+1)/2 \rceil, 1)$ for $l \ge 1$, through the
simulation of one counter by one-reversal counters for which it cites
[O. H. Ibarra, *Reversal-bounded multicounter machines and their decision
problems*][ibarra1978reversal] (not read; unverified), and that undecidability transfers from $k$
counters with $l$ reversals each to $k \lceil (l+1)/2 \rceil$ counters with one reversal each; the
proof is derived here. -/
theorem DCM_subset_DCM_mul (α : Type*) (k l : ℕ) : DCM α k l ⊆ DCM α (k * (l / 2 + 1)) 1 := by
  rintro L ⟨Q, hQ, M, hdet, hM, rfl⟩
  refine ⟨Q × (Fin k → Fin (l / 2 + 1) × Bool), inferInstance,
    (M.oneReversal (l / 2)).reindex finProdFinEquiv, (hdet.oneReversal _).reindex _,
    (OneWayCounterMachine.isReversalBounded_oneReversal M _).reindex _, ?_⟩
  rw [OneWayCounterMachine.language_reindex]
  ext w
  exact ⟨OneWayCounterMachine.language_oneReversal_subset M _ w,
    OneWayCounterMachine.language_subset_oneReversal hM w⟩

/-- **Three reversals of one counter by two one-reversal counters.** For every input alphabet
$\alpha$, $\mathrm{DCM}(1, 3) \subseteq \mathrm{DCM}(2, 1)$: every language over $\alpha$ accepted
by a deterministic $3$-reversal-bounded one-way $1$-counter machine with a finite set of states is
accepted by a deterministic $1$-reversal-bounded one-way $2$-counter machine with a finite set of
states.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density], which obtains it from the simulation of one counter
by one-reversal counters, for which it cites [O. H. Ibarra, *Reversal-bounded multicounter machines
and their decision problems*][ibarra1978reversal] (not read; unverified); the proof is derived
here. -/
theorem DCM_one_three_subset_DCM_two_one (α : Type*) : DCM α 1 3 ⊆ DCM α 2 1 :=
  DCM_subset_DCM_mul α 1 3

end Cslib.Automata
