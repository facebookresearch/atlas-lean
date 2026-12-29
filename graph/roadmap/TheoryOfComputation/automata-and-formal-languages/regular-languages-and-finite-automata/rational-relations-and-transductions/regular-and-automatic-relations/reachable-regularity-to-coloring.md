# From reachable regularity to regular coloring of connected graphs

Fix an integer $k \ge 2$. From a well-founded reversible Turing machine $T$ one can
construct a connected automatic graph that has a $k$-regular coloring if and only if the
language $\mathrm{Reach}_T$ of configurations reachable from the blank tape is regular.
Connectivity here ignores edge directions.

For $k=2$, let $C_T$ be the set of configuration words, $I$ the subset without predecessors
and $c_0$ the initial word. Use two new letters $B,R$ as prefixes, giving vertices $Bc,Rc$
for each $c \in C_T$. The edges are precisely

- $Bc \to Rc$ for every $c \in C_T$;
- $Rc \to Bd$ for each machine step $c \to d$;
- $Bc_0 \to Bd$ for each $d \in I \setminus \{c_0\}$.

For $k>2$, adjoin a clique on $k-2$ new vertices and draw edges from each of them to every
old vertex incident with an edge.

## Depends on

- [Reversible Turing machines and their configuration graphs](reversible-machine-configurations.md)
- [Automatic graphs and regular colorings](regular-colorings.md)
- [Automatic structure](../../../../undecidable-problems/automata-over-data-and-structures/isomorphism-of-automatic-structures/automatic-structure.md)
- [Regular relations](regular-relations.md)

## Proof depends on

- [Automatic presentations of configuration graphs](automatic-configuration-graphs.md)
- [Finding the vertices without predecessors in an automatic graph](vertices-without-predecessors.md)
- [Regular languages are closed under left quotients by arbitrary languages](../../closure-properties-and-constructions/closure-properties-of-regular-languages/left-quotient-set.md)
- [Finite languages are regular](../../finite-languages/of-finite.md)

## Sources

- P. Barceló, D. Figueira and R. Morvan, *Separating Automatic Relations*, MFCS 2023, full version [arXiv:2305.08727v2](https://arxiv.org/abs/2305.08727v2), §4.2, proof of Theorem 4.4, lower bound and Figure 2, p. 9.
