/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructures
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Canonical arc diagrams and returns
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures (IsStructure)
open MetaMathlibExt (PartialChordDiagram)
open Filter
open scoped Asymptotics

variable {n : ℕ}

/-- A `k`-crossing has distinct increasing left endpoints followed by distinct increasing
right endpoints, paired in the same order.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§1 (definition of a `k`-crossing). -/
def HasCrossing (D : PartialChordDiagram n) (k : ℕ) : Prop :=
  ∃ l r : Fin k → Fin n, StrictMono l ∧ StrictMono r ∧
    (∀ s t, l s < r t) ∧ ∀ t, D.val (l t) = r t

/-- A `k`-noncrossing diagram with minimum arc length four and minimum stack length `σ`.
The arc and stack requirements are those of `TopologicalRNAStructures.IsStructure`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§1 (definition of a `k`-noncrossing, `σ`-canonical structure). -/
def IsCanonical (D : PartialChordDiagram n) (k σ : ℕ) : Prop :=
  ¬ HasCrossing D k ∧ IsStructure 4 σ D

/-- The one-based position `i` is a return when it is the right endpoint of an arc and
no arc crosses the cut immediately after it. The endpoint condition excludes gaps.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§1 and §4 (irreducible subdiagrams and their right endpoints). -/
def HasReturn (D : PartialChordDiagram n) (i : ℕ) : Prop :=
  (∃ j : Fin n, j.val + 1 = i ∧ D.val j < j) ∧
    ∀ j : Fin n, j.val < i → (D.val j).val < i

/-- The number `Tₖ,σ(n)` of canonical diagrams at length `n`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§4 (the coefficients of the total generating function). -/
noncomputable def diagramCount (k σ n : ℕ) : ℕ :=
  Nat.card {D : PartialChordDiagram n // IsCanonical D k σ}

/-- The number of canonical diagrams at length `n` with a return at one-based position `i`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§4 (the count `aᵢ(n)`). -/
noncomputable def returnCount (k σ n i : ℕ) : ℕ :=
  Nat.card {D : PartialChordDiagram n // IsCanonical D k σ ∧ HasReturn D i}

/-- Probability of a return at one-based position `i` under uniform sampling at length `n`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§4 (return counts). Uniform sampling divides that count by `Tₖ,σ(n)`, not by the total over
all positions in equation (7.7). -/
noncomputable def returnProbability (k σ n i : ℕ) : ℝ :=
  (returnCount k σ n i : ℝ) / (diagramCount k σ n : ℝ)

/-- The count asymptotics use the exponent `(k-1)² + (k-1)/2`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§4, Proposition 2. -/
noncomputable def exponent (k : ℕ) : ℝ := ((k : ℝ) - 1) ^ 2 + ((k : ℝ) - 1) / 2

end WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted
