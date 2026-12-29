# RFIM contours, enclosed sites and dyadic boxes

Work in $\mathbb Z^3$ with the maximum norm for distances and diameters. Fix a large finite rectangle
$\Lambda$ and spins equal to $+1$ outside $U\cap\Lambda$ for a region $U$. Across each
nearest-neighbor bond with opposite spins put the dual plaquette (the unit square perpendicular
to the bond at its midpoint). The connected components of the resulting surface are the contours.

For a union $\Gamma$ of disjoint contours, start with sign $+$ at infinity and reverse sign
across each component of $\Gamma$. Write $V(\Gamma)$ for the sites assigned sign $-$ and
$\widetilde V(\Gamma)$ for the sites of $V(\Gamma)$ all of whose nearest neighbors also lie in
$V(\Gamma)$. The area $|\Gamma|$ counts plaquettes; $|V(\Gamma)|$ counts sites. A contour
is outer in the region if no other contour there encloses its volume.

For a nonempty union $\gamma$ of contours the scale $k=k(\gamma)\in\mathbb Z$ satisfies

$$
2^k\leq\operatorname{diam}(\gamma)<2^{k+1}.
$$

For a contour $\gamma$, choose a cube $B(\gamma)=B_{k,x}$ of diameter $2^{k+3}$ containing
$\gamma$, centered at $x\in 2^k\mathbb Z^3$. Maximize the distance of the contour from the
cube boundary among these choices, taking the lexicographically first center in a tie.

## Depends on

- [Random-field Ising model Hamiltonian and Gibbs specification](random-field-ising-hamiltonian-and-gibbs-measure.md)
- [Set of minus sites](../../gibbs-states-and-phase-transitions/peierls-argument-for-the-ising-model/contours-of-minus-clusters/minus-set.md)

## Proof depends on

None.

## Sources

- J. Z. Imbrie, [The Ground State of the Three-Dimensional Random-Field Ising Model](https://uva.theopenscholar.com/files/john-imbrie/files/groundstate.pdf), *Communications in Mathematical Physics* **98** (1985), 145–176, published version, §2, pp. 149–151, (2.1)–(2.2), Figures 1–2 and the definitions preceding (2.3).
