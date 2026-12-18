/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SIMULTANEOUS INCONGRUENCES is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [AN2] SIMULTANEOUS
INCONGRUENCES;
L. J. Stockmeyer and A. R. Meyer, "Word problems requiring exponential time
(preliminary report)", Proceedings of the 5th Annual ACM Symposium on Theory of
Computing (STOC 1973), 1-9, doi:10.1145/800125.804029.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Data.Int.ModEq

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimultaneousIncongruences

/-!
# SIMULTANEOUS INCONGRUENCES is NP-complete

INSTANCE: a collection `{(a₁, b₁), ..., (aₙ, bₙ)}` of ordered pairs of positive integers, with
`aᵢ ≤ bᵢ` for `1 ≤ i ≤ n`. QUESTION: is there an integer `x` such that, for `1 ≤ i ≤ n`,
`x ≢ aᵢ (mod bᵢ)`?

The collection is a list of pairs `(aᵢ, bᵢ)`; repeated pairs do not change the question.
Incongruence is Mathlib's `Int.ModEq`, negated.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- An instance: the list of pairs `(aᵢ, bᵢ)`. -/
abbrev SimultaneousIncongruencesInstance := List (ℕ × ℕ)

/-- Well-formedness of an instance: every pair `(aᵢ, bᵢ)` consists of positive integers with
`aᵢ ≤ bᵢ` (so `bᵢ` is positive as well). -/
def WellFormed (i : SimultaneousIncongruencesInstance) : Prop :=
  ∀ p ∈ i, 0 < p.1 ∧ p.1 ≤ p.2

/-- Some integer `x` satisfies `x ≢ aᵢ (mod bᵢ)` for every pair `(aᵢ, bᵢ)`. -/
def SimultaneousIncongruencesFeasible (i : SimultaneousIncongruencesInstance) : Prop :=
  ∃ x : ℤ, ∀ p ∈ i, ¬ x ≡ (p.1 : ℤ) [ZMOD (p.2 : ℤ)]

open Classical in
/-- SIMULTANEOUS INCONGRUENCES as a decision problem over bitstrings. -/
noncomputable def simultaneousIncongruencesDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SimultaneousIncongruencesInstance) x with
  | some i => decide (WellFormed i ∧ SimultaneousIncongruencesFeasible i)
  | none => false

/-- **SIMULTANEOUS INCONGRUENCES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted simultaneousIncongruences_mem_NP :
    simultaneousIncongruencesDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SIMULTANEOUS INCONGRUENCES.** The reduction is polynomial-time and preserves
the decision on every bit string.

Underlying noncongruence hardness: Bach and Shallit, *Algorithmic Number Theory*, vol. 1, Theorem
5.5.7, as stated in Défossez, Haase, Mansutti and Pérez, *Integer Programming with GCD Constraints*
(2024), §1, after Theorem 1.1; compare the residue construction in the proof of Stockmeyer and Meyer
(1973), Theorem 6.1. -/
public theorem_wanted satDec_polyManyOneRed_simultaneousIncongruences :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec simultaneousIncongruencesDec

end MetaMathlibExt.Complexity.NPComplete.SimultaneousIncongruences
