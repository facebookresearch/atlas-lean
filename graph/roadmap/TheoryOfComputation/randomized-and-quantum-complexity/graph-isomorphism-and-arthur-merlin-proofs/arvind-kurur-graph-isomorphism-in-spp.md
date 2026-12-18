# Arvind–Kurur: graph isomorphism is in SPP

Arvind and Kurur proved that graph isomorphism lies in SPP, the class of languages whose characteristic function is a GapP function, so graph isomorphism is low for PP and for all modular counting classes.

**Theorem (Arvind–Kurur, 2006).** $\mathrm{GapP}$ is the class of functions $f : \{0,1\}^* \to \mathbb{Z}$ of the form $f(x) = \mathrm{acc}_M(x) - \mathrm{rej}_M(x)$ for a polynomial-time nondeterministic Turing machine $M$, and $\mathrm{SPP}$ is the class of languages $L$ for which some $f \in \mathrm{GapP}$ satisfies $f(x) = 1$ for $x \in L$ and $f(x) = 0$ for $x \notin L$. Then the graph isomorphism problem $\mathrm{GI} = \{(G, H) : G \cong H\}$ is in $\mathrm{SPP}$. Consequently $\mathrm{GI}$ is low for $\mathrm{PP}$, $\mathrm{C_{=}P}$, $\oplus\mathrm{P}$ and $\mathrm{Mod}_k\mathrm{P}$ for every $k \ge 2$: for each such class $\mathcal{C}$, $\mathcal{C}^{\mathrm{GI}} = \mathcal{C}$.

## Expansion

Arvind and Kurur show that a generating set of the automorphism group $\mathrm{Aut}(G)$ can be computed in $\mathrm{FP}^{\mathrm{SPP}}$, using an $\mathrm{SPP}$ oracle in a way that keeps all queries unambiguous. They follow the pointwise stabilizer chain $\mathrm{Aut}(G) = G^{(0)} \ge G^{(1)} \ge \cdots \ge G^{(n)} = 1$ and compute coset representatives level by level; the key step builds a $\mathrm{GapP}$ function that, given a candidate partial generating set, counts coset representatives with a correction (via the orbit–stabilizer relation and the known group order) so that the count is exactly $0$ or $1$. Since $\mathrm{SPP}$ is closed under such $\mathrm{FP}^{\mathrm{SPP}}$ computations ($\mathrm{SPP}^{\mathrm{SPP}} = \mathrm{SPP}$), deciding $G \cong H$ via the automorphism group of $G \sqcup H$ is in $\mathrm{SPP}$; lowness follows from the known lowness of $\mathrm{SPP}$ for these counting classes.

Key unstated prerequisites needed before this node is ready for formalization:

- $\mathrm{GapP}$ functions, $\mathrm{SPP}$ and the lowness of $\mathrm{SPP}$ for $\mathrm{PP}$, $\mathrm{C_{=}P}$ and modular classes.
- Pointwise stabilizer chains and computation of permutation group generators.
- Reduction of graph isomorphism to automorphism group computation.

## Depends on

None.

## Proof depends on

- [Graph isomorphism is in NP and coAM](graph-iso-in-np-coam.md)

## Sources

- V. Arvind and P. P. Kurur, "Graph isomorphism is in SPP", Information and Computation 204(5) (2006), 835–852, [doi:10.1016/j.ic.2006.02.002](https://doi.org/10.1016/j.ic.2006.02.002) (main theorem).
