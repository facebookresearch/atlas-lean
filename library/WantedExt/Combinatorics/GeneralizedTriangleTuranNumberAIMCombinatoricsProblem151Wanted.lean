/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Turán numbers of the books B(5,2) and B(6,2) (AimPL, Hypergraph Turán problem, Problem 2.1)

AimPL, Hypergraph Turán problem, Problem 2.1: the book `B_{k,m}` has `m` edges sharing `k - 1`
common points plus one edge containing the remaining `m` points and otherwise disjoint. Frankl and
Füredi determined the Turán densities of `B_{5,2}` and `B_{6,2}` by blowing up a small design.
Determine `ex(n, B_{5,2})` and `ex(n, B_{6,2})` exactly for all large `n`.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.Combinatorics.SetFamily.UniformHypergraph
public import MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151

@[expose] public section

namespace MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted

/-!
Source: AimPL: Hypergraph Turán problem, Problem 2.1 (Frankl-Füredi),
http://aimpl.org/hypergraphturan/2/. UnsolvedMath record UM-20001026 (`AIM-COMBINATORICS-0151`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`B_{k,2}` is the generalized triangle `𝒯_k`: edges `D₁, D₂, D₃` with `|D₁ ∩ D₂| = k - 1`, `D₁ △ D₂ ⊆
D₃` and `D₃` disjoint from `D₁ ∩ D₂`. The designs are the Steiner systems `S(4, 5, 11)` and `S(5, 6,
12)` (each unique up to isomorphism), stated existentially. A blow-up of a design along `φ : Fin n →
Fin m` has as edges the `k`-sets that `φ` maps injectively onto a block. 'Determine exactly' is
answered as Norin and Yepremyan do: for large `n`, `ex(n, 𝒯_k)` is the largest size of an `n`-vertex
blow-up of the design.
-/

/-- **Turán number of $\mathcal{T}_6$ via blow-ups of $S(5, 6, 12)$.** There exist a Steiner system
$D$ of type $S(5, 6, 12)$ on $\{0, \dots, 11\}$ and an $n_0 \in \mathbb{N}$ such that for every
$n \ge n_0$, the Turán number $\mathrm{ex}(n, \mathcal{T}_6)$ of the generalized triangle
$\mathcal{T}_6$ (the book $B_{6,2}$) equals the largest number of edges of a $6$-uniform blow-up
of $D$ along a map $\{0, \dots, n-1\} \to \{0, \dots, 11\}$.

Source: AimPL Problem 2.1 (Hypergraph Turán problem), case `k = 6`. -/
def generalizedTriangleSixTuranNumber : Prop :=
  ∃ D : Finset (Finset (Fin 12)), IsSteinerSystem 5 6 12 D ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀, generalizedTriangleTuranNumber 6 n = maxBlowUpSize D 6 n

/--
**Norin–Yepremyan theorem for $\mathcal{T}_6$.** There exist a Steiner system $D$ of type
$S(5, 6, 12)$ on $\{0, \dots, 11\}$ and an $n_0 \in \mathbb{N}$ such that for every $n \ge n_0$,
the Turán number $\mathrm{ex}(n, \mathcal{T}_6)$ of the generalized triangle $\mathcal{T}_6$ (the
book $B_{6,2}$) equals the largest number of edges of a $6$-uniform blow-up of $D$ along a map
$\{0, \dots, n-1\} \to \{0, \dots, 11\}$.

Norin and Yepremyan proved more: for all large $n$, every extremal $\mathcal{T}_6$-free
$6$-uniform hypergraph on $n$ vertices is a blow-up of $S(5, 6, 12)$ (the Frankl–Füredi
construction).

Source: AimPL: Hypergraph Turán problem,
Problem 2.1 (Frankl-Füredi), http://aimpl.org/hypergraphturan/2/; resolution: S. Norin and L.
Yepremyan, Turán number of generalized triangles, J. Combin. Theory Ser. A 146 (2017), 312-343,
arXiv:1501.01913, Theorem 1.1: there is n0 such that for all n ≥ n0, ex(n, 𝒯_r) = ex(n, Σ_r) for r =
5, 6, and the extremal graphs are blow-ups of the unique (11, 5, 4) and (12, 6, 5) Steiner systems;
the blow-ups are the Frankl-Füredi lower-bound constructions named in the AimPL problem,
https://doi.org/10.1016/j.jcta.2016.09.003.
-/
public theorem_wanted generalizedTriangleSixTuranNumber_holds : generalizedTriangleSixTuranNumber

end MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted
