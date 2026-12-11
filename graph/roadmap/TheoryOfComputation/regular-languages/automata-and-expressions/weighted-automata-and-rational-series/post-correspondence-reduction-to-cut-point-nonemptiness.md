# Cut-point nonemptiness encodes Neary's five-pair instances

Consider the five-pair binary [Post correspondence instances](../../../undecidable-problems/post-correspondence-problem/the-post-correspondence-problem-is-undecidable-f.md) used in Rote's proof of Theorem 1(a): Neary's construction with the end marker specified in §2.8, footnote 3. Write the pairs as $(u_i,v_i)$ for $1\le i\le5$. A solution is a nonempty sequence of indices for which the top and bottom concatenations agree. In this family, every primitive solution (one that is not a concatenation of shorter solutions) ends with tile $5$ and uses it nowhere else.

From such an instance one can compute a seven-state [probabilistic automaton](probabilistic-automata-and-cut-point-languages.md) with a rational initial distribution, one accepting state, and four positive doubly stochastic rational transition matrices. The original instance has a solution if and only if the automaton accepts some word over $\{1,2,3,4\}$ with probability greater than $1/7$. The equivalence also holds with probability at least $1/7$.

Rote reverses the component words of every tile. Reading a primitive solution in reverse now puts its only occurrence of tile $5$ first. Let $D_i$ be the matrix for reversed tile $i$, $\pi$ the initial row distribution in Eq. (10), and $f$ the column indicator of the accepting state. Equation (10) by itself also accepts the empty tile sequence. Instead, the automaton starts with distribution $\pi D_5$. For a word $x$ over the four remaining indices, let $D_x$ be its matrix product, with $D_{\varepsilon}$ the identity. Its probability $(\pi D_5)D_x f$ exceeds $1/7$ exactly when the tile sequence $5x$ matches in the reversed instance, and is strictly below $1/7$ otherwise. Even an empty $x$ represents one tile, not an empty PCP solution.

## Depends on

- [The Post correspondence problem](../../../undecidable-problems/post-correspondence-problem/pcp.md)
- [The Post correspondence problem is undecidable for five pairs of words](../../../undecidable-problems/post-correspondence-problem/the-post-correspondence-problem-is-undecidable-f.md)
- [Probabilistic automata and cut-point languages](probabilistic-automata-and-cut-point-languages.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Linear representations of recognizable series](linear-representations-of-recognizable-series.md)

## Sources

- Günter Rote, [“Probabilistic Finite Automaton Emptiness Is Undecidable for a Fixed Automaton”](https://doi.org/10.4230/LIPIcs.MFCS.2025.86), *MFCS 2025*, LIPIcs 345, article 86: §1.4 (PCP), Theorem 1(a), Lemmas 3–4 and §2.3 (concatenation, equality detection, and why no tie occurs), Eq. (10) in §2.7 (including the empty product), and §§2.8–2.9 (the five-pair family, reversal, and absorbing the first matrix into the initial distribution).
