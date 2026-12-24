/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.Order.Ring.Abs
public import CSLibExt.Complexity.NPComplete.WeakPartitionDefs

/-!
# WEAK PARTITION with coefficients bounded by a fixed K: definitions

These are the definitions of WEAK PARTITION with coefficients bounded by a fixed `K` used by
`CSLibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficientsHardness` and
`CSLibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficientsMemNP`.

Fix a positive integer `K`.
INSTANCE: a finite set `A = {a₁, …, aₙ}` and a size `s(a) ∈ ℤ⁺` for each `a ∈ A`.
QUESTION: is there an integer vector `(x₁, …, xₙ)`, not all `xᵢ = 0`, with `|xᵢ| ≤ K` for all
`i` and `∑ᵢ xᵢ · s(aᵢ) = 0`?

Johnson's column restates WEAK PARTITION (problem [9]) as this equation with `|xᵢ| ≤ 1` and
records that it remains NP-complete when the `|xᵢ|` may be as large as `K`, for any fixed `K`,
citing van Emde Boas. Van Emde Boas proves Theorem 1 (BOUNDED HOMOGENEOUS LINEAR EQUATION is
NP-complete) by a reduction from PARTITION that takes the bound `K` as a parameter, so it gives
a reduction for each fixed `K`; the sizes it constructs are positive. For `K = 1` the question
is WEAK PARTITION (`A₁ = {aᵢ : xᵢ = 1}`, `A₂ = {aᵢ : xᵢ = -1}`). The problem is in NP because a
vector with `|xᵢ| ≤ K` is a certificate of polynomial size.

The instance type and the well-formedness condition (every size is positive) are those of
`CSLibExt.Complexity.NPComplete.WeakPartitionDefs`: the elements of `A` are the positions
`Fin n` of the list of sizes. The parameter `K` is fixed, as in the source, so there is one
decision problem for each `K`. Sizes are encoded in binary.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 3 (1982),
182-195, doi:10.1016/0196-6774(82)90018-9, problem [9] WEAK PARTITION, comment ("This problem
remains NP-complete even if we allow solutions with |xᵢ| as large as K, for any fixed K");
P. van Emde Boas, "Another NP-complete partition problem and the complexity of computing short
vectors in a lattice", Report 81-04, Department of Mathematics, University of Amsterdam (1981),
Theorem 1 (BOUNDED HOMOGENEOUS LINEAR EQUATION).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficients

open MetaMathlibExt.Complexity.NPComplete.Partition (PartitionInstance)
open MetaMathlibExt.Complexity.NPComplete.WeakPartition (WellFormed)

/-- Some nonzero integer vector `x` with `|xᵢ| ≤ K` for all `i` satisfies
`∑ᵢ xᵢ · s(aᵢ) = 0`. -/
def WeakPartitionBoundedCoefficientsFeasible (K : ℕ) (i : PartitionInstance) : Prop :=
  ∃ x : Fin i.length → ℤ, x ≠ 0 ∧ (∀ j, |x j| ≤ K) ∧ ∑ j, x j * (i.get j : ℤ) = 0

open Classical in
/-- WEAK PARTITION with coefficients bounded by `K` as a decision problem over bitstrings. -/
noncomputable def weakPartitionBoundedCoefficientsDec (K : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PartitionInstance) x with
  | some i => decide (WellFormed i ∧ WeakPartitionBoundedCoefficientsFeasible K i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficients
