/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.DeathBirthMoran
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Death-Birth fixation on the cycle

Statements about the death-Birth fixation probability `ρ_{C_N}(r)` of the cycle `C_N`: its closed
form for `N ≥ 3`, and, for `N ≥ 4`, that it lies strictly below the complete graph's fixation
probability `ρ_{K_N}(r)` for every fitness `r > 0` with `r ≠ 1`. `fixationProb` is the fixation
probability of `DeathBirthMoran`, for a single mutant placed at a uniformly random vertex; both
graphs carry unit weights, given by the adjacency matrices of Mathlib's `SimpleGraph.cycleGraph N`
and `SimpleGraph.completeGraph (Fin N)`. The cycle with unit weights is isothermal
(`DeathBirthIsothermal.isIsothermal_adjMatrix_cycleGraph`).

## References

* [B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny, D. Parke,
  G. Lippner and Y. A. Dementieva, *Transient amplifiers of selection and reducers of fixation for
  death-Birth updating on graphs* (Methods, "Model", Eqs. (1) and (3) and the definition of a
  reducer of fixation; Results, "Weak-selection Isothermal Theorem", the paragraph after
  Eq. (12))][allen2020transient] (not read; unverified)
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.DeathBirthIsothermalWanted

open Domains.Biology.Ecology.DeathBirthMoran (fixationProb)

/-- **Death-Birth fixation probability on the cycle.** Let $N \ge 3$ and let $C_N$ be the cycle
on the vertices $0, \dots, N - 1$ in which the vertices $i$ and $i \pm 1 \bmod N$ are joined by
edges of weight $1$. For every mutant fitness $r > 0$ with $r \ne 1$, the probability that a single
mutant of fitness $r$, placed at a uniformly random vertex of $C_N$, reaches fixation under
death-Birth updating (a uniformly chosen individual dies and a neighbour, chosen with probability
proportional to fitness times edge weight, places its offspring in the vacancy) is
$$\rho_{C_N}(r) = \frac{2(r - 1)}{3r - 1 + r^{-(N-3)} - 3r^{-(N-2)}}.$$

Source: [B. Allen et al., *Transient amplifiers of selection and reducers of fixation for
death-Birth updating on graphs* (Methods, "Model",
Eq. (3))][allen2020transient] (not read; unverified). -/
theorem_wanted fixationProb_cycleGraph {N : ℕ} (hN : 3 ≤ N) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    fixationProb ((SimpleGraph.cycleGraph N).adjMatrix ℝ) r =
      2 * (r - 1) / (3 * r - 1 + r⁻¹ ^ (N - 3) - 3 * r⁻¹ ^ (N - 2))

/-- **The cycle is a reducer of fixation under death-Birth updating.** Let $N \ge 4$, let $C_N$ be
the cycle on the vertices $0, \dots, N - 1$ in which the vertices $i$ and $i \pm 1 \bmod N$ are
joined by edges of weight $1$, and let $K_N$ be the complete graph on these vertices, with all edge
weights $1$. For every mutant fitness $r > 0$ with $r \ne 1$, $\rho_{C_N}(r) < \rho_{K_N}(r)$,
where $\rho_G(r)$ is the probability that a single mutant of fitness $r$, placed at a uniformly
random vertex of the graph $G$, reaches fixation under death-Birth updating: the right side is the
death-Birth fixation probability of the complete graph. In the source's terms the cycle is a
reducer of fixation (not read; unverified). The source states the inequality for the cycle without
a bound on $N$ (not read; unverified), and gives $\rho_{K_N}(r)$ in closed form
(Eq. (1)) (not read; unverified); that closed form is not proved equal to $\rho_{K_N}(r)$ here.

Source: [B. Allen et al., *Transient amplifiers of selection and reducers of fixation for
death-Birth updating on graphs* (Methods, "Model", Eq. (1), the definition of a reducer of
fixation and the sentence before Eq. (3); Results, "Weak-selection Isothermal Theorem", the
paragraph after Eq. (12))][allen2020transient] (not read; unverified). -/
theorem_wanted fixationProb_cycleGraph_lt_completeGraph {N : ℕ} (hN : 4 ≤ N) :
    ∀ r : ℝ, 0 < r → r ≠ 1 → fixationProb ((SimpleGraph.cycleGraph N).adjMatrix ℝ) r <
      fixationProb ((SimpleGraph.completeGraph (Fin N)).adjMatrix ℝ) r

end WantedExt.Biology.Ecology.DeathBirthIsothermalWanted
