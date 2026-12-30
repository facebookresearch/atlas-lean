/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Finprod
public import MathlibExt.Combinatorics.HamidouneReverseConnectivity
public import WantedExt.GraphTheory.LongDirectedCyclesErdosPosaOpenGardenProblem52200Wanted

/-!
# The degree constraints on atoms give a path and disjoint cycles

In the reduction that Ghosh, Hofman and Lasota propose in Section 9 for the undecidability of
finitary integer solvability of orbit-finite systems of linear inequalities, there is one
unknown $e_{\alpha\beta}$ for each ordered pair of distinct atoms, with value $0$ or $1$. The
pairs with value $1$ are the arcs of a directed graph on the atoms. When only finitely many
unknowns are nonzero, constraints on the in-degree $p(\alpha)$ and the out-degree $q(\alpha)$ of
every atom force that graph, with its isolated vertices dropped, to be a directed path from a
fixed atom $\iota$ to a fixed atom $\zeta$ together with vertex-disjoint directed cycles. This
file states that decomposition.

## Main statements

* `Cslib.Nominal.OrbitFiniteSystems.exists_path_and_cycles_of_degree_constraints`.

## Implementation notes

* The atoms form a countably infinite type `𝔸 : Type`. The entries are a function
  `e : 𝔸 → 𝔸 → ℕ` read on ordered pairs of distinct atoms; its values on the diagonal play no role.
* The directed graph is a Mathlib `Digraph` on `𝔸`. Directed paths and directed cycles are the
  declarations of the page's prerequisites: `IsDirectedPath`, from
  `MathlibExt.Combinatorics.HamidouneReverseConnectivity` (lists of distinct vertices, each joined
  to the next by an arc), and `IsDirectedCycle`, from
  `WantedExt.GraphTheory.LongDirectedCyclesErdosPosaOpenGardenProblem52200Wanted` (distinct
  vertices `c 0, …, c (m - 1)` with an arc from each `c i` to `c (i + 1)`, indices modulo `m`). A
  cycle is given by the list of its vertices `c`, read through `c.get`. Both declarations take a
  vertex type in `Type`. The arcs of a path are its consecutive pairs, and those of a cycle also
  include the pair of its last and first vertices.

## References

* [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
  (arXiv:2302.00802v4: Section 9)][ghosh2024orbitv4], published as [A. Ghosh, P. Hofman and
  S. Lasota, *Orbit-finite linear programming*][ghosh2025orbit] (not read; unverified).
-/

public section

set_option autoImplicit false

namespace Cslib.Nominal.OrbitFiniteSystems

open MathlibExt.Combinatorics.HamidouneReverseConnectivityAIMCombinatoricsProblem191Wanted
  (IsDirectedPath)
open MathlibExt.GraphTheory.LongDirectedCyclesErdosPosaOpenGardenProblem52200Wanted
  (IsDirectedCycle)

/-- **The degree constraints on atoms give a path and disjoint cycles.** Let $\mathbb A$ be a
countably infinite set of atoms and let $\iota \ne \zeta$ be two atoms. For each ordered pair of
distinct atoms $\alpha, \beta$ let $e_{\alpha\beta}$ be a natural number at most $1$, only finitely
many of them nonzero, and write $p(\alpha) = \sum_{\beta \ne \alpha} e_{\beta\alpha}$ and
$q(\alpha) = \sum_{\beta \ne \alpha} e_{\alpha\beta}$. Suppose that
$(p(\iota), q(\iota)) = (0, 1)$, that $(p(\zeta), q(\zeta)) = (1, 0)$ and that
$p(\alpha) = q(\alpha) \le 1$ at every other atom $\alpha$. Let $G$ be the directed graph on
$\mathbb A$ with an arc from $\alpha$ to $\beta$ exactly when $\alpha \ne \beta$ and
$e_{\alpha\beta} = 1$. Then there are a directed path $P$ of $G$ from $\iota$ to $\zeta$ and
finitely many directed cycles of $G$, each with at least two vertices, such that the path and the
cycles have pairwise disjoint sets of vertices and the arcs of $G$ are exactly the arcs of the path
and of the cycles.

Source: [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(arXiv:2302.00802v4: Section 9, p. 29, the inequalities (42)–(44) and the paragraph after
(44))][ghosh2024orbitv4], published as [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear
programming*][ghosh2025orbit] (not read; unverified); the ATLAS roadmap page *The degree
constraints on atoms give a path and disjoint cycles*, which states that each cycle has at least
two vertices. -/
public theorem_wanted exists_path_and_cycles_of_degree_constraints :
    ∀ {𝔸 : Type} [Infinite 𝔸] [Countable 𝔸] (ι ζ : 𝔸) (e : 𝔸 → 𝔸 → ℕ),
      ι ≠ ζ →
      (∀ α β, α ≠ β → e α β ≤ 1) →
      {x : 𝔸 × 𝔸 | x.1 ≠ x.2 ∧ e x.1 x.2 ≠ 0}.Finite →
      (∑ᶠ (β : 𝔸) (_ : β ≠ ι), e β ι) = 0 → (∑ᶠ (β : 𝔸) (_ : β ≠ ι), e ι β) = 1 →
      (∑ᶠ (β : 𝔸) (_ : β ≠ ζ), e β ζ) = 1 → (∑ᶠ (β : 𝔸) (_ : β ≠ ζ), e ζ β) = 0 →
      (∀ α, α ≠ ι → α ≠ ζ →
        (∑ᶠ (β : 𝔸) (_ : β ≠ α), e β α) = (∑ᶠ (β : 𝔸) (_ : β ≠ α), e α β) ∧
          (∑ᶠ (β : 𝔸) (_ : β ≠ α), e α β) ≤ 1) →
      let G : Digraph 𝔸 := ⟨fun α β => α ≠ β ∧ e α β = 1⟩
      ∃ (P : List 𝔸) (C : List (List 𝔸)),
        IsDirectedPath G P ∧ P.head? = some ι ∧ P.getLast? = some ζ ∧
        (∀ c ∈ C, 2 ≤ c.length ∧ IsDirectedCycle G c.get) ∧
        (P :: C).flatten.Nodup ∧
        ∀ α β, G.Adj α β ↔ [α, β] <:+: P ∨ ∃ c ∈ C, [α, β] <:+: c ++ c.take 1

end Cslib.Nominal.OrbitFiniteSystems
