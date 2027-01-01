/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BdDbMoran
public import Domains.Biology.Ecology.BirthDeathMoran

/-!
# The Moran process on two dispersal graphs

Two connected simple graphs `G_A` and `G_B` on the same finite set `V` of `N` sites carry the
offspring of two types: each site holds one individual, a mutant (type `A`, reproductive rate
`r_A`) or a resident (type `B`, reproductive rate `r_B`). In each step an individual is chosen to
reproduce with probability proportional to its rate, and the offspring of an individual of type `X`
at `i` replaces the individual at `j` with probability `m^X_ij = 1 / deg_{G_X}(i)` if `i` and `j`
are adjacent in `G_X`, and `0` otherwise. Mutant offspring move along `G_A` and resident offspring
along `G_B`.

## Main definitions

* `transitionMatrix GA GB hA hB rA rB`: the transition matrix of the process on mutant sets.
* `fixationProb GA GB hA hB r`: the neutral fixation probability `ρ(G_A, G_B)` of a single mutant
  at a uniformly random site.

## Conventions

* A state, a point of `{0, 1}^N`, is the set `S ⊆ V` of the sites that hold a mutant.
* The dispersal weights are `Domains.Biology.Ecology.BirthDeathMoran.dispersal`, and the process
  on mutant sets is `Domains.Biology.Ecology.BdDbMoran.replacementMatrix` of the weights of the
  pairs (parent, replaced site); the fixation probability from a mutant set is
  `Domains.Biology.Ecology.BdDbMoran.fixationProbFrom`, the limit of `Pⁿ(S, V)`.
-/

@[expose] public section

open Finset

namespace Domains.Biology.Ecology.TwoGraphDispersalMoran

open Domains.Biology.Ecology.BirthDeathMoran (dispersal fitness)
open Domains.Biology.Ecology.BdDbMoran (replacementMatrix fixationProbFrom)

/-- **Transition matrix of the Moran process on two dispersal graphs.** Let $G_A$ and $G_B$ be two
connected undirected graphs on the same set $V$ of $N$ sites, each site holding one individual of
type $A$ (mutant) or $B$ (resident), with reproductive rates $r_A$ and $r_B$. The dispersal matrix
of $G_X$, $X \in \{A, B\}$, is $m^X_{ij} = 1 / \deg_{G_X}(i)$ if $i$ and $j$ are adjacent in $G_X$
and $0$ otherwise. In each step one individual is chosen to reproduce with probability
proportional to its rate; if it has type $X$ and sits at $i$, its offspring replaces the
individual at $j$ with probability $m^X_{ij}$. A state is the set $S$ of the sites holding a
mutant, and the entry at $(S, T)$ is the sum, over the pairs $(i, j)$ whose replacement leads from
$S$ to $T$, of $f_S(i) / \sum_k f_S(k) \cdot m^{X_i}_{ij}$, where $f_S(i)$ is $r_A$ for $i \in S$
and $r_B$ otherwise, and $X_i$ is the type of the individual at $i$.

The connectedness of $G_A$ and $G_B$ is kept as hypotheses that the formula does not use. The
formula accepts any real rates, with $x / 0$ read as $0$. The offspring of an individual at a site
with no neighbour is placed on that site; a connected graph has such a site only when $N = 1$.
Reading $\{0, 1\}^N$ as the subsets of $V$ and these two conventions are introduced here.

Source: as defined on the repository page *Moran process on two dispersal graphs*
(`moran-process-on-two-dispersal-graphs.md` in `moran-process-with-type-dependent-dispersal`
under `evolutionary-dynamics-on-graphs` in `moran-processes-and-fixation-on-graphs` under
`graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models`),
which credits [J. Tkadlec, K. Kaveh, K. Chatterjee and M. A. Nowak, *Evolutionary dynamics of
mutants that modify population structure*][tkadlec2023mutants] (not read; unverified). -/
noncomputable def transitionMatrix {V : Type*} [Fintype V] [DecidableEq V] (GA GB : SimpleGraph V)
    [DecidableRel GA.Adj] [DecidableRel GB.Adj] (_hA : GA.Connected) (_hB : GB.Connected)
    (rA rB : ℝ) : Matrix (Finset V) (Finset V) ℝ :=
  replacementMatrix fun S i j =>
    fitness (fun _ => rA) (fun _ => rB) S i / (∑ k, fitness (fun _ => rA) (fun _ => rB) S k) *
      if i ∈ S then dispersal GA i j else dispersal GB i j

/-- **Neutral fixation probability on two dispersal graphs.** For two connected undirected graphs
$G_A$ and $G_B$ on the same set $V$ of $N$ sites, $\rho(G_A, G_B)$ is the probability that a single
mutant at a uniformly random site takes over in the Moran process on the two dispersal graphs
(`transitionMatrix`), in the neutral case $r_A = r_B = r$:

$$\rho(G_A, G_B) = \frac1N \sum_{v \in V} \rho_{\{v\}},$$

where $\rho_S$ is the limit as $n \to \infty$ of the entry $P^n(S, V)$ of the $n$-th power of the
transition matrix $P$ at the all-mutant state $V$
(`Domains.Biology.Ecology.BdDbMoran.fixationProbFrom`).

The definition takes the common rate $r$ as an argument and accepts any real $r$. Where the limit
does not exist, the value is unspecified; reading the probability of taking over as this limit is
introduced here.

Source: as defined on the repository page *Moran process on two dispersal graphs*
(`moran-process-on-two-dispersal-graphs.md` in `moran-process-with-type-dependent-dispersal`
under `evolutionary-dynamics-on-graphs` in `moran-processes-and-fixation-on-graphs` under
`graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models`),
which credits [J. Tkadlec, K. Kaveh, K. Chatterjee and M. A. Nowak, *Evolutionary dynamics of
mutants that modify population structure*][tkadlec2023mutants] (not read; unverified). -/
noncomputable def fixationProb {V : Type*} [Fintype V] [DecidableEq V] (GA GB : SimpleGraph V)
    [DecidableRel GA.Adj] [DecidableRel GB.Adj] (hA : GA.Connected) (hB : GB.Connected) (r : ℝ) :
    ℝ :=
  (∑ v, fixationProbFrom (transitionMatrix GA GB hA hB r r) {v}) / Fintype.card V

end Domains.Biology.Ecology.TwoGraphDispersalMoran
