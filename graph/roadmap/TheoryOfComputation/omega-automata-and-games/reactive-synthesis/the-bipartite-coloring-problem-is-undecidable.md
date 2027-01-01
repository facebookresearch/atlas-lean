# The bipartite coloring problem is undecidable

Following Gimbert, write $[n] = \{0, \dots, n - 1\}$ and fix a finite set $C$ of colors. A *finite bipartite $C$-coloring* is a function $f \colon [n] \times [m] \to C$ with $n$ and $m$ positive integers; its *initial* and *final colors* are $f(0, 0)$ and $f(n - 1, m - 1)$. The coloring induces three subsets of $C^2$:

- its *squares* $(f(x, y), f(x + 1, y + 1))$ for $(x, y) \in [n - 1] \times [m - 1]$;
- its *upper-triangles* $(f(x, y), f(x + 1, y))$ for $(x, y) \in [n - 1] \times [m]$;
- its *lower-triangles* $(f(x, y), f(x, y + 1))$ for $(x, y) \in [n] \times [m - 1]$.

A *coloring constraint* $(C_i, C_f, S, UT, LT)$ consists of sets $C_i, C_f \subseteq C$ of allowed initial and final colors and sets $S, UT, LT \subseteq C^2$ of forbidden squares, upper-triangles and lower-triangles. A coloring satisfies the constraint if its initial color lies in $C_i$, its final color lies in $C_f$, and none of its squares lies in $S$, none of its upper-triangles in $UT$ and none of its lower-triangles in $LT$. The *bipartite coloring problem* asks, given $C$ and a coloring constraint, whether some finite bipartite $C$-coloring satisfies the constraint.

**Theorem (Gimbert).** The bipartite coloring problem is undecidable: no multi-stack Turing machine decides, given a finite set $C \subseteq \mathbb{N}$ of colors and a coloring constraint, coded together as a natural number by a primitive recursive coding, whether some finite bipartite $C$-coloring satisfies the constraint.

## Remarks

Gimbert reduces the binary Post correspondence problem with both words of every tile nonempty to these constraints; the constructed instances admit only square solutions, $n = m$ (Section 2, Theorem 2.4).

## Depends on

- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem over two letters with nonempty words is undecidable](../../undecidable-problems/post-correspondence-problem/pcp-with-nonempty-words-over-two-letters-is-undecidable.md)

## Proof sketch

Gimbert characterizes a solution of an instance of the binary Post correspondence problem with both words of every tile nonempty by local conditions on the grid of pairs of positions in the top and the bottom concatenations (Lemma 2.5), and expresses these conditions as allowed initial and final colors and forbidden patterns, so that the constraint is satisfiable exactly when the instance has a solution.

## Sources

- H. Gimbert, "Distributed Asynchronous Games With Causal Memory are Undecidable", *Logical Methods in Computer Science* 18(3), 2022, article 30, doi:10.46298/lmcs-18(3:30)2022; read as arXiv:2110.14768v6, <https://arxiv.org/abs/2110.14768v6>: in the numbering of that version, Section 2, with Definitions 2.1, 2.2 and 2.3, Theorem 2.4 with its proof, and Lemma 2.5.
