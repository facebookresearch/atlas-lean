/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import CSLibExt.Algorithms.SAT.TwoSAT.Basic
public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplificationDefs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# Boolean gap-2CSP in polynomial time

Exact satisfiability supplies a uniform separator for Boolean binary constraint promises.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.BooleanGapTwoCSP

open MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory

/-- Well-formed binary constraint instances over the Boolean alphabet. -/
def boolean_instance (I : CSPInstance) : Prop :=
  CSPWellFormed I ∧ I.2.1 = 2

/-- A well-formed Boolean instance belongs to this set if some assignment satisfies every
constraint. With no constraints, every assignment has value one. -/
def satisfiable_instances : Set CSPInstance :=
  {I | boolean_instance I ∧ ∃ assign, cspVal I assign = 1}

/-- Boolean instances for which every assignment violates at least a `τ(n)` fraction
of the constraint entries, where `n` is the number of variables. -/
def gap_no_instances (τ : ℕ → ℝ) : Set CSPInstance :=
  {I | boolean_instance I ∧ ∀ assign, (cspVal I assign : ℝ) ≤ 1 - τ I.1}

/-- A language separates an instance promise when it accepts the canonical encoding
of each yes-instance and rejects the canonical encoding of each no-instance. -/
def separates (S : Set (List Bool)) (yes no : Set CSPInstance) : Prop :=
  (∀ I ∈ yes, bitEncode I ∈ S) ∧ (∀ I ∈ no, bitEncode I ∉ S)

/-- Promise polynomial time under the canonical encoding: the promise sets are disjoint
and separated by a language in multi-tape polynomial time. The sets need not be decidable. -/
def PromiseP (yes no : Set CSPInstance) : Prop :=
  Disjoint yes no ∧ ∃ S : Set (List Bool),
    S ∈ Cslib.Turing.MultiTapeTM.Classes.P ∧ separates S yes no

/-- Languages with nonadaptive Boolean PCPs using at most two proof queries, perfect
completeness, and a constant positive soundness gap. On inputs of length `n`, the verifier uses
exactly `c * (Nat.log2 (n + 1) + 1)` random bits. Query positions and verdicts are
polynomial-time computable under the canonical encodings. -/
def constant_gap_two_query_pcp : DecisionComplexityClass :=
  {L | ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℕ,
    ∃ queries : List Bool × List Bool → List ℕ,
    ∃ verdict : List Bool × List Bool × List Bool → Bool,
    IsPolyTime queries ∧ IsPolyTime verdict ∧
    (∀ x rand, (queries (x, rand)).length ≤ 2) ∧
    ∀ x,
      (L x = true → ∃ proof : ℕ → Bool,
        ∀ rand : Fin (c * (Nat.log2 (x.length + 1) + 1)) → Bool,
          verdict (x, List.ofFn rand, (queries (x, List.ofFn rand)).map proof) = true) ∧
      (L x = false → ∀ proof : ℕ → Bool,
        (Set.ncard {rand : Fin (c * (Nat.log2 (x.length + 1) + 1)) → Bool |
          verdict (x, List.ofFn rand, (queries (x, List.ofFn rand)).map proof) = true} : ℝ) ≤
            (1 - δ) * (2 : ℝ) ^ (c * (Nat.log2 (x.length + 1) + 1)))}

open Classical in
/-- **Boolean gap-2CSP is decidable in polynomial time.** One language `S` in deterministic
multi-tape polynomial time decides exact satisfiability of Boolean binary constraint graphs
and separates every promise with satisfiable yes-instances and unsatisfiable no-instances.
Thus every positive real threshold function gives a promise in `PromiseP`, with the same
separator, without any computability assumption on the threshold or promise sets.

Malformed bitstrings and malformed or non-Boolean instances are rejected. Constraints and
allowed-pair tables retain their list representation, including multiplicities and repeated
endpoints. Empty constraint lists have value one. Polynomial time is measured in encoded
bitstring length, with binary natural-number encoding, rather than the declared vertex count.

For the complexity-theoretic consequence, if all languages in `NP` have constant-gap,
logarithmic-randomness, Boolean PCPs with at most two queries and perfect completeness, then
`P = NP`. These classes use the canonical multi-stack model; polynomial-time computability
of the characteristic function of `S` is stated explicitly alongside multi-tape membership.

Source: O. Goldreich, "Computational Complexity: A Conceptual Perspective", Cambridge
University Press, 2008. -/
public theorem_wanted boolean_gap_two_csp_mem_promise_p :
    ∃ S : Set (List Bool),
      S ∈ Cslib.Turing.MultiTapeTM.Classes.P ∧
      IsPolyTime (fun w : List Bool => if w ∈ S then true else false) ∧
      (∀ w : List Bool, w ∈ S ↔ ∃ I : CSPInstance,
        bitDecode w = some I ∧ I ∈ satisfiable_instances) ∧
      (∀ yes no : Set CSPInstance,
        (∀ I ∈ yes, I ∈ satisfiable_instances) →
        (∀ I ∈ no, boolean_instance I ∧ ¬ ∃ assign, cspVal I assign = 1) →
        separates S yes no ∧ PromiseP yes no) ∧
      (∀ τ : ℕ → ℝ, (∀ n, 0 < τ n) →
        separates S satisfiable_instances (gap_no_instances τ) ∧
          PromiseP satisfiable_instances (gap_no_instances τ)) ∧
      (NP ⊆ constant_gap_two_query_pcp → P = NP)

end MetaMathlibExt.Complexity.BooleanGapTwoCSP
