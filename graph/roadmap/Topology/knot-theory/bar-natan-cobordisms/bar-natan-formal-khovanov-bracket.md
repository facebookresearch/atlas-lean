# Bar-Natan's formal Khovanov bracket and TQFT recovery

The formal Khovanov bracket $\llbracket T \rrbracket$ assigns to an oriented tangle diagram $T$ with boundary $B$ a bounded cochain complex in $\operatorname{Kom}(\operatorname{Mat}(\mathcal{C}\mathrm{ob}^3_{\bullet/l}(B)))$ whose image under the Khovanov 2D TQFT functor recovers $C^{\bullet,\bullet}(D)$.

Let $T \subset D^2$ be an oriented tangle diagram with $c = n_+(T) + n_-(T)$ crossings and boundary $\partial T = B$ ($|B|$ even). For each smoothing state $\alpha \in \{0, 1\}^c$, let $T_\alpha$ be the crossingless planar smoothing object in $\mathcal{C}\mathrm{ob}^3_{\bullet/l}(B)$. The *formal Khovanov bracket* $\llbracket T \rrbracket$ is the cochain complex with degree-$i$ object

$$
\llbracket T \rrbracket^i = \bigoplus_{\substack{\alpha \in \{0,1\}^c \\ |\alpha| = i + n_-(T)}} T_\alpha\{|\alpha| + n_+(T) - 2n_-(T)\},
$$

and differential $d^i$ given on each cube edge $\xi : \alpha \to \beta$ by $\varepsilon(\xi) S_\xi$, where $S_\xi : T_\alpha \to T_\beta$ is the elementary saddle cobordism supported over the disk of the changed crossing (and vertical curtains elsewhere) and $\varepsilon(\xi)$ is the standard hypercube sign assignment. Because saddles supported over disjoint disks commute by ambient isotopy in $D^2 \times [0,1]$, every $2$-face of the signed cube anticommutes, so $d^2 = 0$ and every edge has shifted quantum degree $0$.

When $B = \emptyset$ (so $T = D$ is a link diagram), the symmetric monoidal 2D TQFT functor $\mathcal{F}_A : \mathcal{C}\mathrm{ob}^3_{\bullet/l}(\emptyset) \to \operatorname{GrMod}_{\mathbb{Z}}$ sending a circle to $A = \mathbb{Z}[X]/(X^2)$, a dot to multiplication by $X$, cups/caps to $\iota, \varepsilon$, and saddles to $m, \Delta$ is well-defined on the local quotient and satisfies $\mathcal{F}_A(\llbracket D \rrbracket) = C^{\bullet,\bullet}(D; \mathbb{Z})$.

## Depends on

- [Bar-Natan local relations: sphere, dot, neck-cutting, torus, and 4Tu](bar-natan-local-relations-and-neck-cutting.md)
- [Khovanov bigraded cochain complex and Khovanov homology](../khovanov-homology/khovanov-bigraded-chain-complex.md)

## Proof depends on

- [Bar-Natan local relations: sphere, dot, neck-cutting, torus, and 4Tu](bar-natan-local-relations-and-neck-cutting.md)
- [Khovanov's graded rank-two Frobenius algebra](../khovanov-homology/khovanov-graded-frobenius-algebra.md)
- [Face commutativity of the resolution cube and sign assignments](../khovanov-homology/cube-face-commutativity-and-sign-assignment.md)

## Sources

- D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Geom. Topol. 9 (2005), 1443-1499, Section 2, Section 6, and Section 9, [doi:10.2140/gt.2005.9.1443](https://doi.org/10.2140/gt.2005.9.1443).
