# Accepted digit expansions describe two-tape attractors

Take a two-tape automaton and its associated affine graph-directed system, with digit bijections $\delta_1,\delta_2$ and bases $b_1,b_2$ as in the construction. Let $(X_p)_{p\in Q}$ be the unique family of nonempty compact subsets of $[0,1]^2$ satisfying $X_p=\bigcup_{e:p\to r}f_e(X_r)$ for every $p\in Q$, where the union runs over all transitions out of $p$ and $r$ is the destination of $e$. For a pair of infinite tape words $a_k=(a_{k,j})_{j\ge 1}$ with $a_{k,j}\in A_k$ for $k\in\{1,2\}$, set

$$
\Delta(a_1,a_2)=\left(\sum_{j=1}^{\infty}\delta_1(a_{1,j})b_1^{-j},\ \sum_{j=1}^{\infty}\delta_2(a_{2,j})b_2^{-j}\right).
$$

Call $(a_1,a_2)$ accepted from $q\in Q$ if there is an infinite sequence of transitions starting at $q$, with each destination equal to the next source, whose concatenated labels give $a_k$ on tape $k$ for each $k\in\{1,2\}$. Then $X_q$ is exactly the set of values $\Delta(a_1,a_2)$ of pairs accepted from $q$. Thus a point with more than one expansion belongs to $X_q$ if at least one of its expansions is accepted.

## Depends on

- [Affine graph-directed system of a multi-tape automaton](automaton-affine-gifs.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

None.

## Sources

- T. Jolivet and J. Kari, "Undecidable properties of self-affine sets and multi-tape automata", Mathematical Foundations of Computer Science 2014 (MFCS 2014), LNCS 8634, Springer, 2014, doi:10.1007/978-3-662-44522-8_30; arXiv:1401.0705v2, Section 3, Proposition 3.3.
