/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Rat.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Simple and double Hurwitz numbers

Hurwitz numbers count automorphism-weighted degree-`d` branched covers of `ℙ¹` with prescribed
ramification. By the monodromy correspondence they are counts of factorizations in the symmetric
group `S_d`, divided by `d!`. This file defines them in that combinatorial form: the connected
numbers require the monodromy to act transitively on `{1, …, d}`, the disconnected ones drop
that requirement, and the labeled numbers multiply by the automorphism counts `|Aut μ|` of the
prescribed profiles. The geometric count of covers, and its equality with these monodromy counts,
are not formalized here.

A ramification profile `μ ⊢ d` is a `Nat.Partition d`, and `σ ∈ S_d` has cycle type `μ` when
`σ.partition.parts = μ.parts` (fixed points counted as parts `1`).
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.Hurwitz

open Equiv

variable {d : ℕ}

/-- A family of permutations of `{1, …, d}` acts transitively when the subgroup it generates
moves any point to any other. -/
def IsTransitive {ι : Type*} (σ : ι → Perm (Fin d)) : Prop :=
  ∀ a b : Fin d, ∃ g ∈ Subgroup.closure (Set.range σ), g a = b

/-- `|Aut μ| = ∏_k m_k(μ)!`, where `m_k(μ)` is the multiplicity of the part `k` in `μ`. -/
def autCard (μ : Nat.Partition d) : ℕ :=
  ∏ k ∈ μ.parts.toFinset, (μ.parts.count k).factorial

/-- The length `r = 2g + d + ℓ(μ) - 2` of the tuples of transpositions in the connected simple
Hurwitz number, with subtraction truncated at zero. For a connected genus-`g` degree-`d` cover
with profile `μ` over `∞` whose other branch points are all simple, it is the number of these
other branch points (Riemann–Hurwitz). -/
def simpleBranchCount (g : ℕ) (μ : Nat.Partition d) : ℕ :=
  2 * g + d + μ.parts.card - 2

/-- The **disconnected simple Hurwitz number** `h•_{r;μ}`: `1/d!` times the number of `r`-tuples
of transpositions in `S_d` whose product has cycle type `μ`. -/
noncomputable def disconnectedSimpleHurwitz (r : ℕ) (μ : Nat.Partition d) : ℚ :=
  (Nat.card {τ : Fin r → Perm (Fin d) //
      (∀ j, (τ j).IsSwap) ∧ (List.ofFn τ).prod.partition.parts = μ.parts} : ℚ) /
    d.factorial

/-- **Connected simple Hurwitz number.** For genus `g` and a profile `μ ⊢ d`, with
`r = 2g - 2 + d + ℓ(μ)`, `h_{g;μ}` is `1/d!` times the number of `r`-tuples `(τ₁, …, τ_r)` of
transpositions in `S_d` whose product `τ₁ ⋯ τ_r` has cycle type `μ` and which generate a
subgroup acting transitively on `{1, …, d}`. The source's range is `d ≥ 1`; at `d = 0` the
definition is a convention (for `g = 0` and the empty profile it equals `1`), not a count of
covers.

Source: [R. Cavalieri, P. Johnson and H. Markwig, *Tropical Hurwitz numbers* (§2, Definition 2.1
and the following paragraphs on simple Hurwitz numbers and monodromy, p. 244)]
[cavalieri2010tropical]. -/
noncomputable def connectedSimpleHurwitz (g : ℕ) (μ : Nat.Partition d) : ℚ :=
  (Nat.card {τ : Fin (simpleBranchCount g μ) → Perm (Fin d) //
      (∀ j, (τ j).IsSwap) ∧ (List.ofFn τ).prod.partition.parts = μ.parts ∧ IsTransitive τ} : ℚ) /
    d.factorial

/-- The labeled simple Hurwitz number `H^lab_{g;μ} = |Aut μ| · h_{g;μ}`. -/
noncomputable def labeledSimpleHurwitz (g : ℕ) (μ : Nat.Partition d) : ℚ :=
  autCard μ * connectedSimpleHurwitz g μ

/-- The length `r = 2g + ℓ(μ) + ℓ(ν) - 2` of the tuples of transpositions in the connected double
Hurwitz number, with subtraction truncated at zero. For a connected genus-`g` cover with profiles
`μ` over `0` and `ν` over `∞` whose other branch points are all simple, it is the number of these
other branch points (Riemann–Hurwitz). -/
def doubleBranchCount (g : ℕ) (μ ν : Nat.Partition d) : ℕ :=
  2 * g + μ.parts.card + ν.parts.card - 2

/-- The **disconnected double Hurwitz number** `H•_r(μ, ν)`: `1/d!` times the number of tuples
`(σ, τ₁, …, τ_r)` with `σ` of cycle type `μ`, each `τ_j` a transposition, and `σ τ₁ ⋯ τ_r` of cycle
type `ν`. -/
noncomputable def disconnectedDoubleHurwitz (r : ℕ) (μ ν : Nat.Partition d) : ℚ :=
  (Nat.card {p : Perm (Fin d) × (Fin r → Perm (Fin d)) //
      p.1.partition.parts = μ.parts ∧ (∀ j, (p.2 j).IsSwap) ∧
        (p.1 * (List.ofFn p.2).prod).partition.parts = ν.parts} : ℚ) /
    d.factorial

/-- **Connected double Hurwitz number.** For genus `g` and profiles `μ, ν ⊢ d`, with
`r = 2g - 2 + ℓ(μ) + ℓ(ν)`, `H_g(μ, ν)` is `1/d!` times the number of tuples
`(σ, τ₁, …, τ_r) ∈ C_μ × T_d^r` with `σ τ₁ ⋯ τ_r ∈ C_ν` whose entries generate a subgroup acting
transitively on `{1, …, d}`. The source's range is `d ≥ 1`; at `d = 0` the definition is a
convention, not a count of covers.

Source: [R. Cavalieri, P. Johnson and H. Markwig, *Tropical Hurwitz numbers* (§2, Definition 2.1
and the following paragraphs on double Hurwitz numbers and monodromy, p. 244)]
[cavalieri2010tropical]. -/
noncomputable def connectedDoubleHurwitz (g : ℕ) (μ ν : Nat.Partition d) : ℚ :=
  (Nat.card {p : Perm (Fin d) × (Fin (doubleBranchCount g μ ν) → Perm (Fin d)) //
      p.1.partition.parts = μ.parts ∧ (∀ j, (p.2 j).IsSwap) ∧
        (p.1 * (List.ofFn p.2).prod).partition.parts = ν.parts ∧
        IsTransitive (Option.elim · p.1 p.2)} : ℚ) /
    d.factorial

/-- The labeled double Hurwitz number `H^lab_g(μ, ν) = |Aut μ| |Aut ν| H_g(μ, ν)`. -/
noncomputable def labeledDoubleHurwitz (g : ℕ) (μ ν : Nat.Partition d) : ℚ :=
  autCard μ * autCard ν * connectedDoubleHurwitz g μ ν

end MathlibExt.AlgebraicGeometry.Hurwitz
