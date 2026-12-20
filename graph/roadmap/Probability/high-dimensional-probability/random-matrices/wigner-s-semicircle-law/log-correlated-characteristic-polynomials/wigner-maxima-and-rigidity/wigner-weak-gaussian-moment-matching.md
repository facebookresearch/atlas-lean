# A weakly Gaussian-divisible Wigner family matching entry moments

Let $H_N$ be a [real symmetric Wigner family](subexponential-wigner-matrix-family.md). There are constants $C,c>0$ such that for $0<t<c$ (with $t<1$), there is a real symmetric Wigner matrix $\widetilde H_N$ and an independent real symmetric Wigner matrix $W_N$ with centered Gaussian entries such that

$$
M_N(t)=\sqrt{1-t}\,\widetilde H_N+\sqrt t\, W_N
$$

is a Wigner matrix and, for each upper-triangular entry,

$$
\mathbb E[M_{ij}(t)^k]=\mathbb E[H_{ij}^k]\quad (1\le k\le 3),\qquad
\bigl|\mathbb E[M_{ij}(t)^4]-\mathbb E[H_{ij}^4]\bigr|\le Ct N^{-2}.
$$

The small parameter $t$ may depend on $N$. This is a construction of a moment-matched comparison family, not the assertion that the original $H_N$ itself is Gaussian-divisible.

## Depends on

- [Wigner matrices with subexponential entry tails](subexponential-wigner-matrix-family.md)

## Proof depends on

None.

## Expansion

Link or separate out the scalar moment-matching construction of Erdős and Yau, *A Dynamical Approach to Random Matrix Theory*, Lemma 16.2, with the uniform tail condition needed to apply it entrywise.

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), §6, Lemma 6.1 and (6.1)–(6.2), p. 211. The lemma explicitly uses a Gaussian Wigner matrix independent of $\widetilde H_N$.
