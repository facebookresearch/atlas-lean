# Post correspondence reduces to cut-point nonemptiness

Given a finite list of pairs of binary words $(u_i,v_i)$, one can construct a [probabilistic automaton](probabilistic-automata-and-cut-point-languages.md) with rational transitions, a single rejecting start state and input alphabet the indices of the list. For every index word $x=i_1\cdots i_m$, its acceptance probability is **above** $1/7$ if $m>0$ and

$$
u_{i_1}\cdots u_{i_m}=v_{i_1}\cdots v_{i_m},
$$

and **below** $1/7$ otherwise. Thus the words accepted with either comparison at $1/7$ are exactly the nonempty solutions of the [Post correspondence problem](../../../undecidable-problems/post-correspondence-problem/pcp.md). The reduction concerns nonemptiness: a solvable instance gives a nonempty language, not an empty one. The [undecidability of binary Post correspondence](../../../undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md) is a separate result.

In Rote's construction, each pair gives a matrix. Multiplication concatenates the top and bottom words separately; after coding bits by the digit pairs $11$ and $12$, the equality test is positive on equal strings and negative on unequal ones, never zero. Equation (10) turns this sign test into comparison with $1/7$ using stochastic matrices $D_i$ and an initial row distribution $\pi$. Its empty product would also pass. To exclude just that word, start instead in a new nonaccepting state: on the first letter $i$ go to the old states with distribution $\pi D_i$, and thereafter use the old transitions. This preserves every nonempty word's probability and gives the empty word probability zero.

## Depends on

- [The Post correspondence problem](../../../undecidable-problems/post-correspondence-problem/pcp.md)
- [Probabilistic automata and cut-point languages](probabilistic-automata-and-cut-point-languages.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Linear representations of recognizable series](linear-representations-of-recognizable-series.md)

## Sources

- Günter Rote, [“Probabilistic Finite Automaton Emptiness Is Undecidable for a Fixed Automaton”](https://doi.org/10.4230/LIPIcs.MFCS.2025.86), *MFCS 2025*, LIPIcs 345, article 86, §§1.4 and 2.1–2.7: Lemmas 3–4 (concatenation and equality detection), §2.3 (the empty sequence), and Eq. (10) (the rational stochastic representation).
- The first-letter transition from a new rejecting start state is written as a block matrix in Rote, [“Probabilistic Finite Automaton Emptiness is undecidable”](https://arxiv.org/abs/2405.03035v2), §5.3, pp. 17–18.
