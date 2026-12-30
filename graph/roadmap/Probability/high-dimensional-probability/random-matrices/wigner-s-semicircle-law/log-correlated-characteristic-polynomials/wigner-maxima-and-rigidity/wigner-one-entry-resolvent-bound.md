# Diagonal resolvent bounds under one-entry scaling

For an integer $N\ge2$ and $1\le a\le b\le N$, let $V_{ab}$ be the real symmetric matrix with ones at $(a,b)$ and $(b,a)$ and zeros elsewhere, with just one unit entry when $a=b$. Given a real symmetric $N\times N$ matrix $X$ and $w\in[0,1]$, put $\Theta^{(a,b)}_wX=X+(w-1)X_{ab}V_{ab}$. For $z$ in the upper half-plane write $G_X(z)=(X-zI_N)^{-1}$, where $I_N$ is the identity matrix.

Let $H_N$ be a real symmetric Wigner matrix family with uniform subexponential entry tails. Put $\varphi_N=\exp(C_0(\log\log N)^2)$ with $C_0>0$ as in (2.6). For every $D>0$ and $0<r<2$, there is $C>0$ depending only on $D,r$ and the fixed Wigner class constants such that, for every $N\ge2$ and every deterministic $z=E+i\eta$ with $|E|<2-r$ and $N^{-1}\le\eta\le1$,

$$
\mathbb P\left(\sup_{0\le w\le1}\max_{1\le a\le b\le N}\max_{1\le j\le N}|(G_{\Theta^{(a,b)}_wH_N}(z))_{jj}|>C\varphi_N^{10}\right)\le C N^{-D}.
$$

The probability bound is uniform in $E,\eta$; the supremum over the entry-scaling parameter $w$ is inside the event. At heights $\eta\ge1$, the deterministic operator-norm bound $\|G_X(E+i\eta)\|\le\eta^{-1}$ suffices instead.

## Depends on

- [Wigner matrices with subexponential entry tails](subexponential-wigner-matrix-family.md)

## Proof depends on

- [Resolvent, Schur complement and Ward identity](../../local-laws-and-rigidity/resolvent-schur-complement-and-ward-identity.md)

## Proof sketch

Use the entrywise local law (2.8) on the unperturbed matrix and the subexponential tail bound on its entries. The perturbation is supported on the coordinate subspace spanned by the two changed indices (one for a diagonal entry). On this subspace the resolvent expansion involves the product of an entry of size $N^{-1/2}$ up to powers of $\varphi_N$ and a resolvent block of size bounded by a power of $\varphi_N$. This product tends to zero uniformly in $w$, so the resolvent expansion controls the diagonal entries of the scaled matrix as in (5.10).

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal Rigidity and Maximum of the Characteristic Polynomial of Wigner Matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), §2, (2.6) and Theorem 2.2, (2.8); §5.1, Definition 5.3 and Lemma 5.4, (5.10).
