# Bounded degree can force one extra recursive color

For every integer $k\ge 2$ there exists a highly recursive graph $G$ satisfying

$$
\Delta(G)\le 2k-2,\qquad \chi(G)=k,\qquad \chi_r(G)=k+1.
$$

Thus $G$ admits an ordinary $k$-coloring but no computable one with $k$ colors. It does admit a computable coloring with $k+1$ colors.

## Remarks

Gasarch reports Bean's construction and attributes the same bound by different methods to Manaster and Rosenstein. He also records Schmerl's regularization remark: the bounded-degree witness can be replaced by a highly recursive graph in which **every** vertex has degree $2k-2$, with both chromatic numbers unchanged. Regularity is a choice of witness, not a property required of Bean's graph.

## Expansion

Gasarch states these results without proof in §5.7.3. The missing construction must produce the finite neighborhood lists effectively, keep every degree at most $2k-2$, and establish both chromatic numbers. The proof of the general upper bound in §5.4 does not supply that witness.

## Depends on

- [Highly recursive graphs](highly-recursive-graphs.md)
- [The recursive chromatic number](recursive-chromatic-number.md)

## Proof depends on

## Sources

- W. Gasarch, [A survey of recursive combinatorics](https://www.cs.umd.edu/~gasarch/papers/rcombsur.pdf), *Handbook of Recursive Mathematics*, vol. 2 (1998), §5.7.3, “Regular Graphs,” second paragraph, p. 49 of the author's copy. The bounded-degree result and regularization remark are unnumbered. The primary works are cited here through the survey: Bean, *Effective coloration* [10]; Manaster and Rosenstein, *Effective matchmaking and k-chromatic graphs* [119]; Schmerl, *Recursive colorings of graphs* [145].
