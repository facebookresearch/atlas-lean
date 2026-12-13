# NO bitstrings of small-set expansion

A bitstring is a NO bitstring for `SSE(η, δ)` when it
decodes, with the canonical bitstring encoding of a natural number paired with a list of pairs of
natural numbers, to a NO instance: a vertex count and a pair list whose graph (the pairs read in
either orientation as the edges of a simple graph on `{0, …, n - 1}`, with loops and pairs having an
endpoint at least `n` discarded) is `d`-regular with `d ≥ 1` on a nonempty vertex set and in which
every nonempty vertex subset of measure `δ` has expansion at least `1 - η`, for any reals `η` and
`δ`. A bitstring that does not decode is not a NO bitstring. The sources' NO case (Raghavendra and
Steurer, Problem 1; Raghavendra, Steurer and Tulsiani, Problem 5.3) is about a regular graph and
positive constants `η` and `δ`, with sets of measure exactly `δ`.

## Remarks

Raghavendra and Steurer (Section 1, Problem 1 and Conjecture 1.3) state Gap-Small-Set Expansion $(\eta, \delta)$ for "a graph $G$ and constants $\eta, \delta > 0$", restricting attention to regular graphs, with $\Phi_G(\delta) = \min_{\mu(S) = \delta} \Phi(S)$ and $\mu(S) = |S|/n$. Raghavendra, Steurer and Tulsiani (Section 1 and Problem 5.3) state Small-Set Expansion $(\eta, \delta)$ for "a regular graph $G = (V, E)$", and give the NO case as "No: All sets $S \subseteq V$ with $\mu(S) = \delta$ are highly expanding having $\Phi_G(S) \ge 1 - \eta$." This definition extends the source case to all real $\eta$ and $\delta$ and to raw inputs: the input is a vertex count $n$ with a list of pairs of natural numbers, read as a simple undirected graph on $\{0, \dots, n - 1\}$ with loops and pairs having an endpoint at least $n$ discarded, and the set $S$ is nonempty. At $\delta = 0$ the NO condition holds for every admissible graph, as no nonempty set has measure $0$. A bitstring must also decode, with the canonical bitstring encoding, to such an input; one that does not decode is neither a YES nor a NO bitstring.

## Sources

- P. Raghavendra and D. Steurer, "Graph expansion and the unique games conjecture", STOC (2010); P. Raghavendra, D. Steurer and M. Tulsiani, "Reductions between expansion problems", CCC (2012).
