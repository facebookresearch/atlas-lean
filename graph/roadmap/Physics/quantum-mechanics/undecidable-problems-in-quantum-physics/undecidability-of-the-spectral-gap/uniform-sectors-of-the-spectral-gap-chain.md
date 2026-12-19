# Spectra on the two uniform sectors

Use the guarded sum with the following two branches. The first combines the shifted computing chain $R_N$ and dense auxiliary chain $D_N$ on separate tensor factors. The second is the diagonal qubit chain $T_N$ with ground energy zero and gap one. Write $K_N$ for the resulting chain and $A,B$ for the two local summands, respectively.

For every integer $N\ge1$, the spectra of the two uniform restrictions, as sets, are

$$
\operatorname{spec}(K_N|_{A^{\otimes N}})=\{r+d:r\in\operatorname{spec}(R_N),\ d\in\operatorname{spec}(D_N)\},
$$

$$
\operatorname{spec}(K_N|_{B^{\otimes N}})=\operatorname{spec}(T_N).
$$

On the first sector the operator is $R_N\otimes I+I\otimes D_N$, with the identities on the complementary factors.

## Depends on

- [Separating the nonhalting spectrum from zero](shifted-computation-energies.md)
- [Dense auxiliary spectrum above zero](asymptotically-dense-auxiliary-chain.md)
- [A diagonal reference chain with unit gap](trivial-gapped-qubit-chain.md)
- [Guarded direct sum at each site of a chain](guarded-sum-of-two-chains.md)
- [Energy Levels](energy-levels.md)
- [Kronecker product of matrices](../../../../LinearAlgebra/matrix-algebra/kronecker-products-and-vectorization/kronecker.md)

## Proof depends on

None.

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §III.B, p. 4, and the two branch terms in §VII, Theorem 25 and its proof, p. 19.
