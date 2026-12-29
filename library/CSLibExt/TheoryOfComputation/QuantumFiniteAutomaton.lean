/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.EndMarkedInput
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Realtime quantum finite automata

A realtime quantum finite automaton reads its input once, from left to right, between the
end-markers `⊢` and `⊣`. It applies, for each symbol read, a superoperator given by Kraus
operators to the density matrix of its register, and measures acceptance after the right
end-marker. Its semantics consists of the density after each list of extended symbols, the
acceptance probability of each input word, and the nondeterministic and universal languages.

## Main declarations

* `RealtimeQFA`: realtime quantum finite automata.
* `RealtimeQFASemantics`: the semantics of a realtime quantum finite automaton, with the
  conditions it satisfies.
* `quantum_finite_automaton_semantics`: a semantics of every realtime quantum finite automaton.
* `instSubsingletonRealtimeQFASemantics`: any two semantics of an automaton are equal.

## Implementation notes

`quantum_finite_automaton_semantics` keeps the name, binder names and docstring of the wanted
definition it replaces, so that its page keeps its link (hence `nolint defsWithUnderscore` on
it). `RealtimeQFA` and `RealtimeQFASemantics` move here unchanged, so their pages keep their
links too; their data fields carry no docstrings, as before. The density after reading a list of
extended symbols is the left fold of the Kraus updates `ρ ↦ ∑ E ρ E†`, starting from the initial
basis projector. Each update keeps the density positive semidefinite, and by Kraus completeness
it keeps the trace. For an orthogonal projection `P` and a density `ρ`, `tr(P ρ) = tr(P ρ P†)`
is the trace of a positive semidefinite matrix, hence a nonnegative real number. The acceptance
probability is the real part of `tr(P_a ρ)`, and it is at most one because
`tr(P_a ρ) + tr(P_r ρ) = tr ρ = 1`. Conversely, the conditions of a semantics determine the
density by induction on the list read, and then the acceptance probability and both languages.
-/

@[expose] public section

namespace TheoryOfComputation.QuantumFiniteAutomatonWanted

open scoped BigOperators ComplexOrder
open Cslib.RealtimeA1CAWanted (ExtSym extendInput)

/-- A realtime quantum finite automaton over a finite alphabet `Alphabet`, with a finite basis
`Q` of its register: a chosen initial basis state; for each extended symbol (each letter and
each end-marker) a finite family of Kraus operators `E` with `∑ E†E = I`; and two
complementary orthogonal projections, the accepting and the rejecting outcome of the final
measurement. -/
structure RealtimeQFA (Alphabet Q : Type*) [Fintype Alphabet] [Fintype Q] [DecidableEq Q] where
  initialBasis : Q
  krausCount : ExtSym Alphabet → ℕ
  kraus : (σ : ExtSym Alphabet) → Fin (krausCount σ) → Matrix Q Q ℂ
  kraus_complete : ∀ σ, ∑ k, (kraus σ k).conjTranspose * kraus σ k = 1
  accepting : Matrix Q Q ℂ
  rejecting : Matrix Q Q ℂ
  accepting_hermitian : accepting.IsHermitian
  rejecting_hermitian : rejecting.IsHermitian
  accepting_idempotent : accepting * accepting = accepting
  rejecting_idempotent : rejecting * rejecting = rejecting
  measurement_orthogonal : accepting * rejecting = 0
  measurement_complete : accepting + rejecting = 1

attribute [nolint docBlame] RealtimeQFA.initialBasis RealtimeQFA.krausCount RealtimeQFA.kraus
  RealtimeQFA.accepting RealtimeQFA.rejecting

/-- The semantics of a realtime QFA `M`: a density for each list of extended symbols read so
far, starting from the initial basis projector and updated by `ρ ↦ ∑ E ρ E†` over the Kraus
family of each symbol read, each positive semidefinite with trace one; the acceptance
probability `p(w)`, a real number in `[0, 1]` equal to the trace of the accepting projection
times the density after reading `⊢w⊣` (`extendInput`); the nondeterministic language
`{w | 0 < p(w)}`; and the universal language `{w | p(w) = 1}`. -/
structure RealtimeQFASemantics {Alphabet Q : Type*} [Fintype Alphabet] [Fintype Q] [DecidableEq Q]
    (M : RealtimeQFA Alphabet Q) where
  density : List (ExtSym Alphabet) → Matrix Q Q ℂ
  density_initial : density [] = Matrix.single M.initialBasis M.initialBasis 1
  density_step : ∀ (xs : List (ExtSym Alphabet)) (σ : ExtSym Alphabet),
    density (xs ++ [σ]) =
      ∑ k, M.kraus σ k * density xs * (M.kraus σ k).conjTranspose
  density_positive : ∀ xs, (density xs).PosSemidef
  density_trace : ∀ xs, (density xs).trace = 1
  acceptanceProbability : List Alphabet → ℝ
  acceptance_eq : ∀ w, (acceptanceProbability w : ℂ) =
    (M.accepting * density (extendInput w)).trace
  acceptance_bounds : ∀ w, 0 ≤ acceptanceProbability w ∧ acceptanceProbability w ≤ 1
  nondeterministicLanguage : Set (List Alphabet)
  nondeterministic_eq : nondeterministicLanguage = {w | 0 < acceptanceProbability w}
  universalLanguage : Set (List Alphabet)
  universal_eq : universalLanguage = {w | acceptanceProbability w = 1}

attribute [nolint docBlame] RealtimeQFASemantics.density RealtimeQFASemantics.acceptanceProbability
  RealtimeQFASemantics.nondeterministicLanguage RealtimeQFASemantics.universalLanguage

/-- **Realtime quantum finite automata.** For every finite input alphabet and finite
register with a distinguished initial basis state, Kraus completeness and a complete
two-outcome projective measurement determine density evolution and acceptance semantics.
The initial density is the basis-state outer product; each symbol acts in input order.
Both end-markers are processed, and acceptance is measured only after the right marker.
Nondeterministic acceptance means positive probability; universal acceptance means
probability one. Density positivity, trace one, and probability bounds express the
standard density-matrix and probability conditions.

Source: H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and
Abuzer Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime
automata", Logical Methods in Computer Science 15(3), 2019, paper 22,
doi:10.23638/LMCS-15(3:22)2019; arXiv:1407.0334v5, Section 4. -/
@[nolint defsWithUnderscore]
noncomputable def quantum_finite_automaton_semantics {Alphabet Q : Type*}
    [Fintype Alphabet] [Fintype Q] [DecidableEq Q] (M : RealtimeQFA Alphabet Q) :
    RealtimeQFASemantics M :=
  let density : List (ExtSym Alphabet) → Matrix Q Q ℂ := fun xs =>
    xs.foldl (fun ρ σ => ∑ k, M.kraus σ k * ρ * (M.kraus σ k).conjTranspose)
      (Matrix.single M.initialBasis M.initialBasis 1)
  have density_step (xs : List (ExtSym Alphabet)) (σ : ExtSym Alphabet) :
      density (xs ++ [σ]) = ∑ k, M.kraus σ k * density xs * (M.kraus σ k).conjTranspose := by
    simp only [density, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have density_positive (xs : List (ExtSym Alphabet)) : (density xs).PosSemidef := by
    induction xs using List.reverseRecOn with
    | nil =>
      rw [show density [] = Matrix.single M.initialBasis M.initialBasis 1 from rfl,
        ← Matrix.diagonal_single]
      exact Matrix.PosSemidef.diagonal (Pi.single_nonneg.2 zero_le_one)
    | append_singleton xs σ ih =>
      rw [density_step]
      exact Matrix.posSemidef_sum _ fun k _ => ih.mul_mul_conjTranspose_same _
  have density_trace (xs : List (ExtSym Alphabet)) : (density xs).trace = 1 := by
    induction xs using List.reverseRecOn with
    | nil => exact Matrix.trace_single_eq_same _ _
    | append_singleton xs σ ih =>
      rw [density_step, Matrix.trace_sum]
      simp_rw [Matrix.trace_mul_cycle (M.kraus σ _)]
      rw [← Matrix.trace_sum, ← Finset.sum_mul, M.kraus_complete, Matrix.one_mul, ih]
  have trace_nonneg (w : List Alphabet) {P : Matrix Q Q ℂ} (hP : P.IsHermitian)
      (hPP : P * P = P) : 0 ≤ (P * density (extendInput w)).trace := by
    have h : (P * density (extendInput w)).trace =
        (P * density (extendInput w) * P.conjTranspose).trace := by
      rw [hP.eq, Matrix.trace_mul_cycle, hPP]
    rw [h]
    exact ((density_positive _).mul_mul_conjTranspose_same P).trace_nonneg
  { density
    density_initial := rfl
    density_step
    density_positive
    density_trace
    acceptanceProbability := fun w => (M.accepting * density (extendInput w)).trace.re
    acceptance_eq := fun w => by
      have h := Complex.nonneg_iff.1 (trace_nonneg w M.accepting_hermitian
        M.accepting_idempotent)
      exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, h.2])
    acceptance_bounds := fun w => by
      have hP := Complex.nonneg_iff.1 (trace_nonneg w M.accepting_hermitian
        M.accepting_idempotent)
      have hR := Complex.nonneg_iff.1 (trace_nonneg w M.rejecting_hermitian
        M.rejecting_idempotent)
      have hsum : (M.accepting * density (extendInput w)).trace +
          (M.rejecting * density (extendInput w)).trace = 1 := by
        rw [← Matrix.trace_add, ← Matrix.add_mul, M.measurement_complete, Matrix.one_mul,
          density_trace]
      have hre := congrArg Complex.re hsum
      rw [Complex.add_re, Complex.one_re] at hre
      exact ⟨hP.1, by linarith [hR.1]⟩
    nondeterministicLanguage := {w | 0 < (M.accepting * density (extendInput w)).trace.re}
    nondeterministic_eq := rfl
    universalLanguage := {w | (M.accepting * density (extendInput w)).trace.re = 1}
    universal_eq := rfl }

/-- **Uniqueness of the semantics of a realtime QFA.** Let $M$ be a realtime quantum finite
automaton over a finite alphabet $\Sigma$ with end-markers $\vdash$ and $\dashv$, with a finite
basis $Q$ of its register, initial basis state $q_0$, Kraus operators
$E_{\sigma,1}, \dots, E_{\sigma,l_\sigma}$ for each symbol $\sigma$ of
$\Sigma \cup \{\vdash, \dashv\}$, and accepting projection $P_a$. A semantics of $M$ consists of
a complex $Q \times Q$ matrix $\rho(x)$ for each list $x$ of symbols of
$\Sigma \cup \{\vdash, \dashv\}$, a real number $p(w)$ for each word $w \in \Sigma^*$, and two
sets $L_N$ and $L_U$ of words, such that
$\rho(\varepsilon) = |q_0\rangle\langle q_0|$ for the empty list $\varepsilon$,
$\rho(x\sigma) = \sum_k E_{\sigma,k}\,\rho(x)\,E_{\sigma,k}^\dagger$ for the list $x\sigma$
that extends $x$ by $\sigma$, each $\rho(x)$ is positive semidefinite with trace $1$,
$p(w) = \operatorname{Tr}(P_a\,\rho(\vdash w \dashv))$ and $0 \le p(w) \le 1$ for every $w$,
$L_N = \{w : p(w) > 0\}$ and $L_U = \{w : p(w) = 1\}$. Any two semantics of $M$ are equal.

Source: derived here. -/
instance instSubsingletonRealtimeQFASemantics {Alphabet Q : Type*} [Fintype Alphabet]
    [Fintype Q] [DecidableEq Q] (M : RealtimeQFA Alphabet Q) :
    Subsingleton (RealtimeQFASemantics M) where
  allEq S T := by
    obtain ⟨d, d0, ds, -, -, p, pe, -, n, rfl, u, rfl⟩ := S
    obtain ⟨d', d0', ds', -, -, p', pe', -, n', rfl, u', rfl⟩ := T
    obtain rfl : d = d' := by
      funext xs
      induction xs using List.reverseRecOn with
      | nil => rw [d0, d0']
      | append_singleton xs σ ih => rw [ds, ds', ih]
    obtain rfl : p = p' := funext fun w => Complex.ofReal_injective ((pe w).trans (pe' w).symm)
    rfl

end TheoryOfComputation.QuantumFiniteAutomatonWanted
