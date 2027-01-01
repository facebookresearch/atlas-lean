# The Brin–Thompson group 2V embeds effectively as rational homeomorphisms

Let $B=\{0,1\}$ be discrete, let $C=B^{\mathbb N}$ have the product topology, and set $A=B\times B$. Let $\pi:A^{\mathbb N}\to C\times C$ be the homeomorphism that splits a stream of pairs into its two coordinate streams. The assignment $f\mapsto\pi^{-1}\circ f\circ\pi$ is an injective homomorphism from $2V$, acting on $C\times C$, into the group of homeomorphisms of $A^{\mathbb N}$ under composition, and every map in its image is rational.

For every $f\in 2V$, a representing transducer is obtained by the same finite construction from any table for $f$ that bijectively matches two finite partitions of $C\times C$ into binary prefix rectangles. The rectangle with prefixes $(\alpha,\beta)$ is $\{(\alpha x,\beta y):x,y\in C\}$, where the prefixes are finite binary words and juxtaposition denotes concatenation. A row $(\alpha,\beta)\mapsto(\gamma,\delta)$ represents the rule $(\alpha x,\beta y)\mapsto(\gamma x,\delta y)$. Choose $L$ to be the largest length of a domain prefix in either coordinate. Refine each row to $(\alpha u,\beta v)\mapsto(\gamma u,\delta v)$ for all binary words $u,v$ of lengths $L-|\alpha|$ and $L-|\beta|$, respectively. The transducer reads the first $L$ pairs without output to select a refined row, then initializes two buffers to that row's range prefixes. If $L=0$, it starts with the range prefixes of the unique row. For every subsequent input pair, it appends one bit to each buffer, emits their first bits as one pair, and removes those bits. The resulting transducer is nondegenerate and represents $\pi^{-1}\circ f\circ\pi$.

## Depends on

- [Brin–Thompson group nV](brin-thompson-group.md)
- [Asynchronous transducers and their rational maps](asynchronous-transducer.md)
- [Group](../../../../GroupTheory/group-basics/group.md)
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)

## Proof depends on

- [Rational maps can be selected effectively by a complete prefix code](rational-prefix-dispatch.md)
- [A transducer for prefixing the coordinates of a paired stream](rational-coordinate-prefixing.md)

## Sources

- J. Belk and C. Bleak, "Some undecidability results for asynchronous transducers and the Brin–Thompson group 2V", Transactions of the American Mathematical Society 369 (2017), 3157–3172, doi:10.1090/tran/6963; arXiv:1405.0982v1, Theorem 5.2 and Proposition 5.5, pp. 10–11.
