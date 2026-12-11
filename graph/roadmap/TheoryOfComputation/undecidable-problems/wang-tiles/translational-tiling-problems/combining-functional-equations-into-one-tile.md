# Combining the functional equations into a single tiling equation

The proof of Proposition 6.3 of Greenfeld and Tao passes from functions on a finitely generated abelian group $G$ with values in a finite abelian group $H$ to sets in $G\times H$. The graph $A=\{(x,\alpha(x)):x\in G\}$ of a function satisfies

$$
A\oplus(\{0\}\times H)=G\times H.
$$

Conversely this tiling equation forces $A$ to be the graph of a function: there is exactly one point of $A$ over each $x\in G$. In the system in the proof, the equation for the $i$th functional constraint has target $G\times E'_i$; the shift $h_{ij}$ in the function argument contributes the shift $-h_{ij}$ on the tile side.

## Depends on

- [Weak expressibility by functional equations with subsets](weak-expressibility-by-functional-equations.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Proof depends on

- [Solvability of layered tiling equations](solvability-of-layered-tiling-equations.md)

## Expansion

The graph equation and the translation of the functional constraints produce a system with one common translation set. Proposition 6.3(i) gives the finite-time reduction to one tiling equation on a product region $G\times E'$ in $G\times H'$, with $H'$ finite abelian and $E'\subseteq H'$. Its proof cites Greenfeld and Tao's earlier Theorem 1.15 for the merging step. To apply that layer construction directly, the tile $F_j^{(m)}$ must be nonempty for every tile index $j$ and every equation $m$. For a weakly expressible property, the system is that of its expressible extension: satisfiability asks for the auxiliary functions as well.

## Sources

- Rachel Greenfeld and Terence Tao, [*Undecidability of translational monotilings*](https://doi.org/10.4171/JEMS/1673), *Journal of the European Mathematical Society*, published online 2025. [arXiv:2309.09504v2](https://arxiv.org/abs/2309.09504v2), Definition 6.1 and the proof of Proposition 6.3(i)–(iii), including the graph and the two displayed tiling equations.
