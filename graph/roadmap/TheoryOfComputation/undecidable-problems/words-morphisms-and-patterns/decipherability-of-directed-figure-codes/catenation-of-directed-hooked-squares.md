# Catenation of directed hooked squares

Two directed hooked squares of the same size can be catenated exactly when the first ends on the side that faces the side where the second starts, and the hooks of the two squares on these sides have equal heights.

**Lemma.** Let $h$ be a positive integer and let $x = \mathrm{DHS}_h(h_N, h_E, h_S, h_W)^b_e$ and $x' = \mathrm{DHS}_h(h'_N, h'_E, h'_S, h'_W)^{b'}_{e'}$ be [directed hooked squares](directed-hooked-squares.md), with the same $h$. The catenation $x \circ x'$ of [directed figures](directed-figures-and-decipherable-directed-figur.md), without merging, is defined exactly when

- $(e, b')$ is one of the pairs $(N, S)$, $(E, W)$, $(S, N)$ and $(W, E)$, and
- $h_e = h'_{b'}$,

where $h_e$ is the height of the hook of $x$ on the side $e$ (that is, $h_N$, $h_E$, $h_S$ or $h_W$ when $e$ is $N$, $E$, $S$ or $W$), and $h'_{b'}$ is the height of the hook of $x'$ on the side $b'$.

## Depends on

- [Directed hooked squares](directed-hooked-squares.md)
- [Directed figures and decipherable directed figure codes](directed-figures-and-decipherable-directed-figur.md)

## Proof depends on

None.

## Sources

- W. Moczurad, "Decidability of multiset, set and numerically decipherable directed figure codes", *Discrete Mathematics and Theoretical Computer Science* 19(1), paper 11, 2017, doi:10.23638/DMTCS-19-1-11; read in arXiv:1604.02167v3: the observation after Fig. 7 in the proof of Theorem 4 (Section 4.2, pp. 18–19).
