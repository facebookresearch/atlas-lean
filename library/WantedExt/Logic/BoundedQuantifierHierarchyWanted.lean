/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Logics.FirstOrder.BoundedArithmetic
public import MathlibExt.Computability.SemialgebraicInstance

/-!
# Bounded quantifier hierarchy and the polynomial hierarchy

In the standard model `ℕ` of Buss's language `L₂`, for every `i ≥ 1` and every arity `k ≥ 1`,
the relations `R ⊆ ℕ^k` defined by `Σ^b_i`-formulas (respectively `Π^b_i`-formulas) with free
variables indexed by `Fin k` are those whose binary encodings form a problem in `Σ^p_i`
(respectively `Π^p_i`); hence, for every `k ≥ 1`, the relations `R ⊆ ℕ^k` defined by bounded
formulas (formulas in `Σ^b_i` for some `i`) are those in the polynomial hierarchy.

A tuple `v : Fin k → ℕ` is encoded by the canonical bitstring encoding of `Fin k → ℕ` (the list of
the binary numerals of its entries, each in a self-delimiting block), and a relation
`R ⊆ ℕ^k` gives the decision problem that accepts exactly the encodings of the tuples in `R`.
-/

@[expose] public section

namespace WantedExt.Logic.BoundedQuantifierHierarchyWanted

open FirstOrder FirstOrder.Language Cslib.Logic.FOL.BoundedArithmetic
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding Cslib.Complexity.Classes

/-- **Bounded quantifier hierarchy and the polynomial hierarchy (Wrathall; Stockmeyer; Buss).**
In the standard model `ℕ` of Buss's language `L₂`:

1. for every `i ≥ 1` and every arity `k ≥ 1`, a relation `R ⊆ ℕ^k` is defined in `ℕ` by a
   `Σ^b_i`-formula of `L₂` with free variables indexed by `Fin k` if and only if the set of
   binary encodings of the tuples in `R` belongs to `Σ^p_i`, and it is defined by a
   `Π^b_i`-formula if and only if that set belongs to `Π^p_i`;
2. consequently, for every `k ≥ 1`, `R` is defined by a bounded formula (one in `Σ^b_i` for some
   `i`) if and only if the set of binary encodings of its tuples belongs to the polynomial
   hierarchy `PH`.

The set of binary encodings of the tuples in `R` is the decision problem `encoded k R` that
accepts a bitstring `x` exactly when `x = bitEncode v` for some `v ∈ R`, where `bitEncode` is main's
canonical bitstring encoding of `Fin k → ℕ`.

Sources:
- S. R. Buss, *Bounded Arithmetic*, Bibliopolis, Naples, 1986, Chapter 1, Section 1.3 and
  Chapter 2 (not read; unverified).
- [J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge
  University Press, 1995, Chapter 3, Theorem 3.2.2](https://doi.org/10.1017/CBO9780511529948)
  (not read; unverified).
- [C. Wrathall, "Complete sets and the polynomial-time hierarchy", *Theoretical Computer
  Science* 3(1):23–33, 1976, Section 3](https://doi.org/10.1016/0304-3975(76)90062-1)
  (not read; unverified). -/
public theorem_wanted definable_bounded_iff_polynomialHierarchy :
    let encoded : (k : ℕ) → Set (Fin k → ℕ) → DecisionProblem := fun _ R x =>
      @decide (∃ v ∈ R, bitEncode v = x) (Classical.propDecidable _)
    (∀ i : ℕ, 1 ≤ i → ∀ k : ℕ, 1 ≤ k → ∀ R : Set (Fin k → ℕ),
      ((∃ φ : BussLanguage.Formula (Fin k), IsSigmaB i φ ∧ ∀ v, v ∈ R ↔ φ.Realize v) ↔
          encoded k R ∈ SigmaK i) ∧
        ((∃ φ : BussLanguage.Formula (Fin k), IsPiB i φ ∧ ∀ v, v ∈ R ↔ φ.Realize v) ↔
          encoded k R ∈ PiK i)) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ R : Set (Fin k → ℕ),
      ((∃ φ : BussLanguage.Formula (Fin k), (∃ i, IsSigmaB i φ) ∧ ∀ v, v ∈ R ↔ φ.Realize v) ↔
        encoded k R ∈ PH)

end WantedExt.Logic.BoundedQuantifierHierarchyWanted
