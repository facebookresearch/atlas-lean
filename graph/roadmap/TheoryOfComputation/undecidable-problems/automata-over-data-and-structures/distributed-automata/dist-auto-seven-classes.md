# Distributed automata with schedulers collapse into seven classes of distinct expressive power

**Distributed automata with schedulers collapse into seven classes of distinct expressive
power.**

A distributed machine over a labeling alphabet `Λ` with counting bound `β ≥ 1` is a tuple
`M = (Q, δ₀, δ, Y, N)` with finite states `Q`, initialization `δ₀ : Λ → Q`, transition `δ` from a
state and a neighborhood count `Q → {0, …, β}`, and disjoint accepting/rejecting states `Y, N`.
On a nonempty finite connected undirected unweighted labeled graph, each vertex starts in `δ₀` of
its label; a configuration maps vertices to states, and each step a selection of vertices moves to
`δ` of its state and neighborhood count (neighbors per state, capped at `β`). A schedule selects
every vertex infinitely often; a run accepts (rejects) when all agents are eventually always in `Y`
(in `N`). A scheduler gives permitted selections and permitted schedules per graph; a distributed
automaton is a machine with a scheduler where on every graph all permitted runs agree. Four
parameters give classes `xysz`: detection `d` (`β = 1`) or `D` (`β > 1`); acceptance `a` (halting:
`Y, N` absorbing) or `A` (stable consensus); selection synchronous (all vertices), liberal `s`
(any set) or exclusive `S` (one vertex); fairness weak `f` (every schedule with permitted
selections) or strong `F` (exactly the strongly fair schedules). Three letters `xyz` mean liberal
selection. This is the Esparza-Reiter framework on undirected graphs with adversarial scheduling,
distinct from the synchronous Kuusisto-Reiter model on directed graphs. Vertices, states and
labels are formalized in `Type`, which suffices for the finite structures involved. Labeling
alphabets are finite, as in the source. Expressive power is compared as the family of decidable
graph languages across finite alphabets: every parameter combination has the same power as one of
the seven liberal-selection classes `daf`, `Daf`, `dAf`, `DAf`, `DaF`, `dAF`, `DAF`, uniformly in
the alphabet (a single representative class for all finite alphabets), while any two distinct
representatives are separated by some finite alphabet on which their powers differ. Pairwise
distinctness cannot hold alphabet by alphabet: over the empty alphabet there are no labeled graphs
(graphs are nonempty), so every class has the same trivial power there.

## Sources

- F. T. Principato, J. Esparza and P. Czerner, "Undecidability of the emptiness problem for weak models of distributed computing", Theoretical Computer Science 1067 (2026), article 115757, doi:10.1016/j.tcs.2026.115757, read in arXiv:2504.07339v1 (2025), Section 2 and the hierarchy diagram; the seven-class collapse is due to J. Esparza and F. Reiter, "A classification of weak asynchronous models of distributed computing", CONCUR 2020, doi:10.4230/LIPIcs.CONCUR.2020.10, Theorems 4, 5, 6, 7 and 11 with Figure 4 for the collapse and Section 6 for the separations.
