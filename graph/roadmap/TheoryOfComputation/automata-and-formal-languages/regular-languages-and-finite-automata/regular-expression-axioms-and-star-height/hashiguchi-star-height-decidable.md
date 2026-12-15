# Hashiguchi's decidability of star height

The star height of a regular language is computable: given an automaton and a number, one can decide whether the language has a regular expression of at most that star height.

**Theorem (Hashiguchi, 1988).** There is an algorithm that, given a finite automaton $\mathcal{A}$ over a finite alphabet $\Sigma$ and $k \in \mathbb{N}$, decides whether the star height $h(L(\mathcal{A}))$ (the least star height of a regular expression over $\Sigma$ with union, concatenation and Kleene star denoting $L(\mathcal{A})$) is at most $k$. Consequently $h(L)$ is computable from any finite automaton for $L$.

## Expansion

The star height here is the ordinary one, with union, concatenation and star but no complement; for the generalized star height, which allows complement, decidability is open. Hashiguchi's 1988 proof decides whether $h(L(\mathcal{A})) \le k$ through limitedness-type problems for finite automata with distance functions, building on his limitedness theorem for distance automata and on his algorithm for relative star height; the reduction there is intricate. Kirsten later gave a different, simpler reduction: from $\mathcal{A}$ and $k$ he constructs a *nested distance desert automaton*, a generalization of distance automata whose runs update a family of nested counters, each transition incrementing or resetting counters at given levels, and shows that $h(L(\mathcal{A})) \le k$ if and only if this automaton is limited; he then proves limitedness decidable for nested distance desert automata by an algebraic method extending the one for distance automata. In both routes the final step is a limitedness decision. Since every regular language is denoted by an expression of star height at most the number of states of any automaton accepting it (by state elimination along an elimination order of the states), checking $k = 0, 1, 2, \dots$ up to that bound computes $h(L)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Star height of regular expressions and languages, and the bound of $h(L)$ by the number of states of an automaton for $L$.
- Distance automata and the decidability of their limitedness.
- The reduction of the question $h(L) \le k$ to limitedness, either Hashiguchi's or Kirsten's via nested distance desert automata.
- Decidability of limitedness for the automata produced by the chosen reduction (nested distance desert automata in Kirsten's route).

## Depends on

- [Star height of a regular expression](../star-height/regular-star-height.md)

## Proof depends on

- [Star height of a regular expression](../star-height/regular-star-height.md)
- [Hashiguchi's limitedness theorem for distance automata](../../tree-weighted-and-data-automata/weighted-automata-and-rational-series/tropical-automata-and-matrices/hashiguchi-limitedness-distance-automata.md)

## Sources

- K. Hashiguchi, "Algorithms for determining relative star height and star height", *Information and Computation* 78 (1988), 124–169, [https://doi.org/10.1016/0890-5401(88)90033-8](https://doi.org/10.1016/0890-5401(88)90033-8) (main theorem: decidability of star height).
- D. Kirsten, "Distance desert automata and the star height problem", *RAIRO – Theoretical Informatics and Applications* 39(3) (2005), 455–509, [https://doi.org/10.1051/ita:2005027](https://doi.org/10.1051/ita:2005027) (main results: the reduction of star height to limitedness of nested distance desert automata and the decidability of their limitedness, as stated in the abstract).
