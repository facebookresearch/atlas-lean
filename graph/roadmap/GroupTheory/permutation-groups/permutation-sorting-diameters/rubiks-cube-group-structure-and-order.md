# Structure and exact order of the $3 \times 3 \times 3$ Rubik's cube group

The $3 \times 3 \times 3$ Rubik's cube group $G_{\mathrm{Rubik}}$ is isomorphic to the index-$12$ invariant subgroup of $((\mathbb{Z}/3\mathbb{Z})^8 \rtimes S_8) \times ((\mathbb{Z}/2\mathbb{Z})^{12} \rtimes S_{12})$ and has exact order $43{,}252{,}003{,}274{,}489{,}856{,}000$.

Let $G_{\mathrm{Rubik}} \le S_{48}$ be the $3 \times 3 \times 3$ Rubik's cube group. By the fundamental theorem of cube theory, $G_{\mathrm{Rubik}}$ is isomorphic to the subgroup of elements $(x, \sigma; y, \tau) \in ((\mathbb{Z}/3\mathbb{Z})^8 \rtimes S_8) \times ((\mathbb{Z}/2\mathbb{Z})^{12} \rtimes S_{12})$ (recording corner twists $x$, corner permutation $\sigma$, edge flips $y$, and edge permutation $\tau$) satisfying the three conservation laws:

$$\operatorname{sgn}(\sigma) = \operatorname{sgn}(\tau), \qquad \sum_{i=1}^8 x_i \equiv 0 \pmod 3, \qquad \sum_{j=1}^{12} y_j \equiv 0 \pmod 2.$$

Accordingly, $G_{\mathrm{Rubik}}$ has exact order

$$|G_{\mathrm{Rubik}}| = \frac{8! \cdot 3^8 \cdot 12! \cdot 2^{12}}{2 \cdot 3 \cdot 2} = 8! \cdot 3^7 \cdot 12! \cdot 2^{10} = 43{,}252{,}003{,}274{,}489{,}856{,}000.$$

## Depends on

- [Rubik's cube group](rubiks-cube-group.md)

## Proof depends on

- [Rubik's cube group](rubiks-cube-group.md)
- [Alternating group on a finite set](../symmetric-groups/alternating-group.md)

## Sources

- D. Joyner, *Adventures in Group Theory: Rubik's Cube, Merlin's Machine, and Other Mathematical Toys*, 2nd ed., Johns Hopkins University Press (2008), Chapter 11, Theorem 11.2.1, [DOI: 10.56021/9780801890123](https://doi.org/10.56021/9780801890123).
