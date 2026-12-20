/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.ToricCode

/-! # Length and Pauli supports of nontrivial cycles on a square torus -/

namespace Cslib.CodingTheory.ToricCode

open scoped BigOperators Matrix

private def edgeBit {L : ℕ} (s : Finset (Edge L)) (e : Edge L) : ZMod 2 :=
  if e ∈ s then 1 else 0

private def isNontrivialCycle {L : ℕ} (s : Finset (Edge L))
    (incident cellBoundary : ZMod L → ZMod L → Finset (Edge L)) : Prop :=
  (∀ x y, ((s ∩ incident x y).card : ZMod 2) = 0) ∧
    ¬ ∃ cells : Finset (ZMod L × ZMod L), ∀ e,
      edgeBit s e = ∑ p ∈ cells, edgeBit (cellBoundary p.1 p.2) e

-- A dual edge has the perpendicular direction to the primal edge it crosses.
private def orientedEdges {L : ℕ} (s : Finset (Edge L)) (dual vertical : Bool) : Finset (Edge L) :=
  s.filter fun e => e.2 = if dual then !vertical else vertical

private def windsAround {L : ℕ} (s : Finset (Edge L)) (dual : Bool) : Prop :=
  ∃ vertical : Bool,
    (∀ r : ZMod L,
      (((orientedEdges s dual vertical).filter
        (fun e => (if vertical then e.1.2 else e.1.1) = r)).card : ZMod 2) = 1) ∧
    L ≤ (orientedEdges s dual vertical).card

private def actsAsNontrivialLogical {L : ℕ} (hL : 2 ≤ L) (P : PauliGroup (2 * L ^ 2)) : Prop :=
  (∀ ψ ∈ toricCode L hL, P.toMatrix *ᵥ ψ ∈ toricCode L hL) ∧
    ¬ ∃ c : ℂ, ∀ ψ ∈ toricCode L hL, P.toMatrix *ᵥ ψ = c • ψ

/-- **Homologically nontrivial torus cycles have length at least `L`.** On the `L × L`
periodic square lattice with `L ≥ 2`, a cycle is a finite edge set incident evenly at every
vertex. A boundary is the sum modulo two of the plaquette boundaries of a set of faces. On
the dual lattice, use the same qubit labels for the crossing dual edges: plaquettes give
incidence at dual vertices, and stars are the boundaries of dual faces.

A cycle which is not a boundary has odd crossing parity at every horizontal slice or at
every vertical slice, so it has at least `L` edges in the corresponding direction, and at
least `L` in total. This holds on both lattices. The phase-zero pure `Z` or pure `X` Pauli
on the respective support preserves the toric code and acts nonscalarly on it exactly when
the support is such a nonboundary cycle.

Sources: E. Dennis, A. Kitaev, A. Landahl, and J. Preskill, *Topological quantum memory*,
<https://arxiv.org/abs/quant-ph/0110143>, §III.A for the cycle/boundary and logical-operator
correspondence on both lattices and for the shortest nontrivial length; §V.B before Eq. (55)
for the length bound on a homologically nontrivial self-avoiding path. The source does not prove
the slice-parity conclusion: odd crossing parity at every slice in one direction, and at least
`L` edges in that direction, for an arbitrary nonboundary cycle. -/
public theorem_wanted nontrivialCycle_length_ge (L : ℕ) (hL : 2 ≤ L) (s : Finset (Edge L)) :
    letI : NeZero L := ⟨by omega⟩
    let m : Fin (2 * L ^ 2) → ZMod 2 := fun i => edgeBit s ((edgeEquiv L).symm i)
    let primal := isNontrivialCycle s star plaquette
    let dual := isNontrivialCycle s plaquette star
    (primal → L ≤ s.card ∧ windsAround s false) ∧
    (dual → L ≤ s.card ∧ windsAround s true) ∧
    (primal ↔ actsAsNontrivialLogical hL ⟨0, 0, m⟩) ∧
    (dual ↔ actsAsNontrivialLogical hL ⟨0, m, 0⟩)

end Cslib.CodingTheory.ToricCode
