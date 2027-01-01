/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.Congruences.Syntactic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Computability.Language
public import Mathlib.LinearAlgebra.Matrix.Notation
public import PhyslibExt.QuantumInfo.Channels

/-!
# One-way quantum finite automata

Source: A. Ambainis and A. Yakaryılmaz, "Automata and quantum computing", in
J.-É. Pin (ed.), *Handbook of Automata Theory*, EMS Press, 2021;
https://arxiv.org/abs/1507.01988, Section 4, before Section 4.1.
-/

@[expose] public section

namespace Cslib.Automata.OneWayQuantumFiniteAutomataWanted

open scoped BigOperators Computability

/-- The marked input, with `false` the left end-marker and `true` the right end-marker. -/
def markedWord {α : Type*} (w : List α) : List (α ⊕ Bool) :=
  Sum.inr false :: w.map Sum.inl ++ [Sum.inr true]

/-- The three models: measure-once, measure-many, and mixed-state channels.
In the measure-many model the non-halting states are the complement of the two disjoint
halting sets. -/
inductive Dynamics (α Q : Type*) [Fintype Q] [DecidableEq Q] (accepting : Finset Q) where
  | measureOnce (transition : (α ⊕ Bool) → Matrix.unitaryGroup Q ℂ)
  | measureMany (transition : (α ⊕ Bool) → Matrix.unitaryGroup Q ℂ)
      (rejecting : Finset Q) (disjoint : Disjoint accepting rejecting)
  | mixed (transition : (α ⊕ Bool) → CPTPMap Q Q)

/-- A one-way quantum finite automaton with finite input alphabet and finite basis.
The initial basis state also witnesses that the basis is nonempty. -/
structure OneWayQFA (α Q : Type*) [Fintype α] [Fintype Q] [DecidableEq Q] where
  initial : Q
  accepting : Finset Q
  dynamics : Dynamics α Q accepting

/-- Born weight of a set of basis outcomes; vectors may be unnormalized. -/
noncomputable def basisWeight {Q : Type*} (accepting : Finset Q) (v : Q → ℂ) : ℝ :=
  ∑ q ∈ accepting, Complex.normSq (v q)

/-- Acceptance accumulated by a measure-many computation. The surviving vector is
unnormalized, so its squared norm already carries the probability of reaching the next step.
A non-halting branch remaining after the final symbol rejects, contributing zero. -/
noncomputable def measureManyWeight {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (transition : (α ⊕ Bool) → Matrix.unitaryGroup Q ℂ)
    (accepting rejecting : Finset Q) : List (α ⊕ Bool) → (Q → ℂ) → ℝ
  | [], _ => 0
  | σ :: rest, v =>
      let v' := (transition σ).val.mulVec v
      basisWeight accepting v' +
        measureManyWeight transition accepting rejecting rest
          (fun q => if q ∈ accepting ∨ q ∈ rejecting then 0 else v' q)

/-- The acceptance weight obtained by reading the marked word from the initial basis state.
Measure-once uses only a final standard-basis measurement; measure-many adds the acceptance
weights of the halting branches at every step; mixed states evolve by CPTP superoperators
and are measured in the standard basis at the end. -/
noncomputable def OneWayQFA.acceptanceWeight {α Q : Type*}
    [Fintype α] [Fintype Q] [DecidableEq Q] (M : OneWayQFA α Q) (w : List α) : ℝ :=
  match M.dynamics with
  | .measureOnce transition =>
      basisWeight M.accepting
        ((markedWord w).foldl (fun v σ => (transition σ).val.mulVec v)
          (Ket.basis M.initial).vec)
  | .measureMany transition rejecting _ =>
      measureManyWeight transition M.accepting rejecting (markedWord w)
        (Ket.basis M.initial).vec
  | .mixed transition =>
      let ρ := (markedWord w).foldl (fun ρ σ => transition σ ρ)
        (MState.pure (Ket.basis M.initial))
      ∑ q ∈ M.accepting, (ρ.m q q).re

/-- Bounded-error recognition: one uniform error bound strictly below one half separates
members from nonmembers. The error bound is nonnegative, as in the source's convention. -/
def OneWayQFA.RecognizesWithBoundedError {α Q : Type*}
    [Fintype α] [Fintype Q] [DecidableEq Q] (M : OneWayQFA α Q) (L : Language α) : Prop :=
  ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 / 2 ∧
    (∀ w : List α, w ∈ L → 1 - ε ≤ M.acceptanceWeight w) ∧
    (∀ w : List α, w ∉ L → M.acceptanceWeight w ≤ ε)

/-- **Acceptance probabilities of one-way quantum finite automata.** For a finite alphabet
`α` and finite, nonempty basis `Q`, an automaton starts at `|initial⟩` and reads the left
end-marker, the input symbols in order, and the right end-marker. Its acceptance function
`f_M` takes values in `[0, 1]` and equals `acceptanceWeight` on every word.

`Dynamics.measureOnce` is the Moore–Crutchfield model: all transitions are unitary and
the final Born weight on `accepting` is the acceptance probability.
`Dynamics.measureMany` is the Kondacs–Watrous model: each unitary is followed by the
projective measurement into accepting, rejecting and non-halting subspaces. Acceptance
and rejection halt immediately, only the non-halting branch continues, and any such branch
left after the right end-marker rejects. `Dynamics.mixed` permits CPTP superoperators on
density operators, followed by final standard-basis measurement.

`RecognizesWithBoundedError` requires some `0 ≤ ε < 1/2`, uniformly over all words, with
`f_M(w) ≥ 1 - ε` on the language and `f_M(w) ≤ ε` off it. Finiteness of the input alphabet,
normalization of quantum states, nonnegativity of the error, and the final rejection
convention for the measure-many model follow the source.

Source: A. Ambainis and A. Yakaryılmaz, "Automata and quantum computing", in J.-É. Pin
(ed.), *Handbook of Automata Theory*, EMS Press, 2021; https://arxiv.org/abs/1507.01988,
Section 4 (before Section 4.1), models (1), (2), and (5), and the acceptance criteria. -/
def_wanted acceptance_probability {α Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA α Q) :
    {f : List α → Prob //
      (∀ w : List α, (f w : ℝ) = M.acceptanceWeight w) ∧
      (∀ L : Language α, M.RecognizesWithBoundedError L ↔
        ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 / 2 ∧
          (∀ w : List α, w ∈ L → 1 - ε ≤ (f w : ℝ)) ∧
          (∀ w : List α, w ∉ L → (f w : ℝ) ≤ ε))}

/-- **Regularity and state bounds for bounded-error one-way quantum finite automata.**
Fix a real $ε < 1/2$. Consider any one-way quantum finite automaton over a finite alphabet,
with a finite basis of $n$ states with decidable equality, an initial basis state and an
accepting set. The two pure models use unitary transitions, with measurement at the end or
after each step. In the latter case the rejecting set is disjoint from the accepting set.
The mixed model uses completely positive trace-preserving maps and a final measurement.
Suppose the acceptance weight on the marked input is at least $1-ε$ on every word in a
language $L$ and at most $ε$ on every word outside $L$. Then $L$ is regular.
For some natural number $C$ depending only on $ε$, a deterministic finite automaton for $L$
can use at most $2^{Cn}$ states in the measure-once and measure-many cases, or $2^{Cn^2}$
states in the mixed case.

If the error may vary, even unary two-state measure-once automata require arbitrarily large
deterministic automata. For every prime $p ≥ 5$ (hence odd), take state zero as both the
initial and the sole accepting state, use identity transitions on the two markers and
rotate by $θ = 2π/p$ per letter.
Its acceptance weight at length $j$ is $\cos^2(θj)$. It recognizes the lengths for which
this exceeds $1/2$ with bounded error, and the least number of deterministic states is $p$.

With bounded error (some uniform $0 ≤ ε < 1/2$ as above), the three models do not all
recognize the same languages over finite alphabets. Moore–Crutchfield automata (measure-once)
recognize exactly the regular languages whose syntactic monoid is finite and every element
of it is a unit. Kondacs–Watrous automata (measure-many, rejecting any branch still running
after the right marker) cannot recognize the regular language of binary words ending in
`true`. In the language classes, finite bases are numbered from zero.

Source: ATLAS, *Bounded-error quantum finite automata recognize only regular languages*
(`af_655623d7b22a5af0554475d9`), including the general fixed-error bounds and prime example.
For the bounds at error $1/3$ and the language classes the page cites A. Ambainis and
A. Yakaryılmaz, *Automata and quantum computing*, in J.-É. Pin (ed.), *Handbook of Automata
Theory*, EMS Press, 2021, arXiv:1507.01988, §4.1, Theorems 4.4 and 4.6, and
§4.3 (not read; unverified). -/
theorem_wanted bounded_error_recognition_and_state_bounds :
    (∀ ε : ℝ, ε < 1 / 2 → ∃ C : ℕ,
      ∀ (α Q : Type*) [instα : Fintype α] [instQ : Fintype Q] [decQ : DecidableEq Q]
        (M : OneWayQFA α Q) (L : Language α),
        (∀ w : List α, w ∈ L → 1 - ε ≤ M.acceptanceWeight w) →
        (∀ w : List α, w ∉ L → M.acceptanceWeight w ≤ ε) →
        let n := Fintype.card Q
        let d := match M.dynamics with
          | .measureOnce _ | .measureMany .. => n
          | .mixed _ => n ^ 2
        L.IsRegular ∧ ∃ (k : ℕ) (D : DFA α (Fin k)), D.accepts = L ∧ k ≤ 2 ^ (C * d)) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p →
      let θ := 2 * Real.pi / p
      let L : Language Unit := {w | 1 / 2 < Real.cos (θ * w.length) ^ 2}
      (∃ U : (Unit ⊕ Bool) → Matrix.unitaryGroup (Fin 2) ℂ,
        (∀ b, U (.inr b) = 1) ∧
        (U (.inl ())).val =
          (!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]).map Complex.ofReal ∧
        let M : OneWayQFA Unit (Fin 2) := ⟨0, {0}, .measureOnce U⟩
        (∀ w, M.acceptanceWeight w = Real.cos (θ * w.length) ^ 2) ∧
        M.RecognizesWithBoundedError L) ∧
      IsLeast {k : ℕ | ∃ D : DFA Unit (Fin k), D.accepts = L} p) ∧
    (∀ B : ℕ, ∃ (M : OneWayQFA Unit (Fin 2)) (L : Language Unit),
      (∃ U, M.dynamics = .measureOnce U) ∧ M.RecognizesWithBoundedError L ∧
      ∀ (k : ℕ) (D : DFA Unit (Fin k)), D.accepts = L → B < k) ∧
    let once {α : Type} [instα : Fintype α] (L : Language α) : Prop :=
      ∃ (n : ℕ) (M : OneWayQFA α (Fin n)), M.RecognizesWithBoundedError L ∧
        ∃ U, M.dynamics = .measureOnce U
    let many {α : Type} [instα : Fintype α] (L : Language α) : Prop :=
      ∃ (n : ℕ) (M : OneWayQFA α (Fin n)), M.RecognizesWithBoundedError L ∧
        ∃ U R h, M.dynamics = .measureMany U R h
    let mixed {α : Type} [instα : Fintype α] (L : Language α) : Prop :=
      ∃ (n : ℕ) (M : OneWayQFA α (Fin n)), M.RecognizesWithBoundedError L ∧
        ∃ T, M.dynamics = .mixed T
    (∀ (α : Type) [instα : Fintype α] (L : Language α), once L ↔
      L.IsRegular ∧ Finite (Cslib.Language.SyntacticMonoid L) ∧
        ∀ x : Cslib.Language.SyntacticMonoid L, IsUnit x) ∧
    (let L : Language Bool := {w | w.getLast? = some true}
     L.IsRegular ∧ ¬ many L) ∧
    ¬ ∀ (α : Type) [instα : Fintype α] (L : Language α), (once L ↔ many L) ∧ (many L ↔ mixed L)

end Cslib.Automata.OneWayQuantumFiniteAutomataWanted
