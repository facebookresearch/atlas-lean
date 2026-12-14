# The bipartite coloring problem is undecidable

Following Gimbert, write $[n] = \{0, \dots, n - 1\}$ and fix a finite set $C$ of colors. A *finite bipartite $C$-coloring* is a function $f \colon [n] \times [m] \to C$ with $n$ and $m$ positive integers; its *initial* and *final colors* are $f(0, 0)$ and $f(n - 1, m - 1)$. The coloring induces three subsets of $C^2$:

- its *squares* $(f(x, y), f(x + 1, y + 1))$ for $(x, y) \in [n - 1] \times [m - 1]$;
- its *upper-triangles* $(f(x, y), f(x + 1, y))$ for $(x, y) \in [n - 1] \times [m]$;
- its *lower-triangles* $(f(x, y), f(x, y + 1))$ for $(x, y) \in [n] \times [m - 1]$.

A *coloring constraint* $(C_i, C_f, S, UT, LT)$ consists of sets $C_i, C_f \subseteq C$ of allowed initial and final colors and sets $S, UT, LT \subseteq C^2$ of forbidden squares, upper-triangles and lower-triangles. A coloring satisfies the constraint if its initial color lies in $C_i$, its final color lies in $C_f$, and none of its squares lies in $S$, none of its upper-triangles in $UT$ and none of its lower-triangles in $LT$. The *bipartite coloring problem* asks, given $C$ and a coloring constraint, whether some finite bipartite $C$-coloring satisfies the constraint.

**Theorem (Gimbert).** The bipartite coloring problem is undecidable: no multi-stack Turing machine decides, given a finite set $C \subseteq \mathbb{N}$ of colors and a coloring constraint, coded together as a natural number by a primitive recursive coding, whether some finite bipartite $C$-coloring satisfies the constraint.

## Remarks

The source's claims beyond the statement above. Its Theorem 2.4 reads: "There is an effective reduction from the Post Correspondence Problem to the bipartite coloring problem." The source adds: "Remark that the reduction generates coloring constraints which allow only solutions $f \colon [n] \times [m] \to C$ such that $n = m$ (if any)" (Section 2).

## Depends on

- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)

## Proof sketch

Gimbert characterizes a solution of an instance of the Post correspondence problem by local conditions on the grid of pairs of positions in the top and the bottom concatenations (Lemma 2.5), and expresses these conditions as allowed initial and final colors and forbidden patterns, so that the constraint is satisfiable exactly when the instance has a solution.

## Sources

- H. Gimbert, "Distributed Asynchronous Games With Causal Memory are Undecidable", *Logical Methods in Computer Science* 18(3), 2022, article 30, doi:10.46298/lmcs-18(3:30)2022; read as arXiv:2110.14768v6, <https://arxiv.org/abs/2110.14768v6>: Section 2, with Definitions 2.1, 2.2 and 2.3, Theorem 2.4 with its proof and Lemma 2.5, and the sentence after the proof ("A direct consequence of Theorem 2.4 is that the bipartite coloring problem is undecidable"), in the numbering of that version.
