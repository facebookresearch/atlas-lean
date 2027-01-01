/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Log
public import MathlibExt.Logic.StabbingPlanesProofSystem

/-!
# Stabbing planes refutations of graph parity formulas

An edge numbering identifies the variables of the proof system with the edges of the graph.
For a set `A` of incident edges assigned one, the clause excluding that local assignment is
`∑ i ∉ A, xᵢ + ∑ i ∈ A, (1 - xᵢ) ≥ 1`, with both sums restricted to incident edges.
Moving the constant terms to the right gives threshold `1 - A.card` in the integers.
-/

namespace MathlibExt.Logic.StabbingPlanesProofSystemWanted

open Classical in
/-- **Stabbing planes refute Tseitin formulas in quasi-polynomial size.**
There is a natural constant $C$ such that for every connected simple graph on $n$ vertices,
with any numbering of its $m$ edges and any binary vertex charges of odd total weight, the
following holds. At each vertex of degree $d$, exclude each assignment of the incident bits
whose sum has the wrong parity by a clause with a negative literal for each one and a positive
literal for each zero. There are at most $2^{d-1}$ such clauses (natural subtraction), each of
width $d$. A bit assignment satisfies these clauses at the vertex exactly when the incident
sum has the prescribed parity. No bit assignment satisfies their union. This union has a
stabbing planes refutation with at most $2^{C L^2 + \Delta}$ nodes and depth at most
$\Delta L^2$, where $\Delta$ is the maximum degree and $L = \lceil\log_2 n\rceil$.
For a single vertex the odd charge gives the empty clause and the depth bound is zero.

Source: [P. Beame, N. Fleming, R. Impagliazzo, A. Kolokolova, D. Pankratov,
T. Pitassi and R. Robere, *Stabbing Planes*
(p. 7 and Theorem 6, p. 8)][beame2023stabbing] (not read; unverified). -/
public theorem_wanted tseitin_refutation_quasipolynomial :
    ∃ C : ℕ, ∀ (n m : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
      ∀ (edge : Fin m ≃ ↥G.edgeSet) (charge : Fin n → Fin 2),
        (∑ v, (charge v).val) % 2 = 1 →
        let incident := fun v : Fin n => Finset.univ.filter fun i => v ∈ (edge i).val
        let clauses := fun v : Fin n =>
          let bad := (incident v).powerset.filter fun A => A.card % 2 ≠ (charge v).val
          bad.image fun A =>
            ((fun i => if i ∈ incident v then (if i ∈ A then -1 else 1) else 0 : Fin m → ℤ),
              1 - (A.card : ℤ))
        let F := Finset.univ.biUnion clauses
        let bits := fun x : Fin m → Fin 2 => fun i => ((x i).val : ℝ)
        let L := Nat.clog 2 n
        (∀ v, (clauses v).card ≤ 2 ^ (G.degree v - 1) ∧
          (∀ s ∈ clauses v, (Finset.univ.filter fun i => s.1 i ≠ 0).card = G.degree v) ∧
          ∀ x, polytopeOf (clauses v) (bits x) ↔
            (∑ i ∈ incident v, (x i).val) % 2 = (charge v).val) ∧
        (¬ ∃ x, polytopeOf F (bits x)) ∧
        ∃ T : SPTree m, (stabbing_planes_refutation m F).val.1 T ∧
          treeSize T ≤ 2 ^ (C * L ^ 2 + G.maxDegree) ∧ treeDepth T ≤ G.maxDegree * L ^ 2

end MathlibExt.Logic.StabbingPlanesProofSystemWanted
