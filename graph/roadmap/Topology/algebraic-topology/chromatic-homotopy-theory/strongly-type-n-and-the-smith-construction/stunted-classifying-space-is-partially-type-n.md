# The stunted classifying space $B_2^{2p^n}$ is partially type $n$

Let $p$ be a prime and $n$ a positive integer. Take $B$ and its skeleta as in [Stunted classifying space of the cyclic group of prime order](stunted-classifying-space.md). The finite $p$-local spectrum represented by the based suspension spectrum of $X=B_2^{2p^n}=B^{2p^n}/B^1$ is partially type $n$.

## Depends on

- [Stunted classifying space of the cyclic group of prime order](stunted-classifying-space.md)
- [Partially type n](partially-type-n.md)
- [Finite spectra](../../stable-homotopy-theory/finite-spectra.md)
- [Suspension spectra](../../stable-homotopy-theory/suspension-spectra.md)

## Proof depends on

- [Mod p cohomology and Morava K-theory of the stunted classifying space have equal rank](stunted-classifying-space-morava-k-rank.md)
- [Singular cohomology with coefficients in an abelian group](../../homology-cohomology/singular-cohomology-coefficients.md)
- [The cup product in singular cohomology](../../homology-cohomology/cup-product.md)
- [The reduced cohomology theory of a spectrum](../../stable-homotopy-theory/spectrum-cohomology.md)
- [The cohomology long exact sequence of a pair](../../homology-cohomology/cohomology-long-exact-sequence-pair.md)
- [Strongly type n](strongly-type-n.md), for the notation $Q_i$ and $P_t^0$.
- [The mod-p Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/steenrod-algebra.md)
- [Milnor dual Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/milnor-dual-steenrod-algebra.md)
- [Morava K-theory](../morava-k-theory.md)

## Expansion

- Construct the CW structure on $B$ with a single cell in each positive dimension (Ravenel, Lemma 6.2.6, p. 63).
- For odd $p$, establish the mod $p$ cohomology ring of $B$ (Ravenel, proof of Lemma 6.2.6, p. 64).
- For odd $p$, identify a basis of $\widetilde H^*(X;\mathbb F_p)$ by comparing the restrictions from $B$ and the pullbacks from $X$ to $B^{2p^n}$, and compute the action of $Q_i$ for $0\le i<n$ and of $P_t^0$ for $1\le t\le n$ on it (Ravenel, proof of Lemma 6.2.6, p. 64).
- Show that every operation in these ranges acts nontrivially. Combine this with the two conditions on the rank page for odd $p$ (Ravenel, Definition 6.2.5 and proof of Lemma 6.2.6, pp. 63–64).
- Treat $p=2$ separately, including the required nonzero actions on $\widetilde H^*(B_2^{2^{n+1}};\mathbb F_2)$. Ravenel leaves this prime as an exercise (proof of Lemma 6.2.6, p. 63).

## Remarks

The source's claims beyond the statement above.

- For odd $p$, $H^*(B;\mathbb F_p)\cong\mathbb F_p[x]\otimes\Lambda(y)$, where $\Lambda(y)$ is the exterior algebra on $y$, $|y|=1$ and $|x|=2$. The source fixes only these degrees. This page normalises the generators so that $y$ is a generator of $H^1(B;\mathbb F_p)$ and $x=Q_0(y)=\beta y$, its Bockstein, as for the classes $u$ and $v=\beta u$ in [Milnor dual Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/milnor-dual-steenrod-algebra.md); $Q_0$ is the Bockstein, the generator dual to $\tau_0$ (Ravenel, §6.2, p. 61). Degrees alone do not fix the coefficient in $Q_i(yx^k)$. A basis of $\widetilde H^*(X;\mathbb F_p)$ maps injectively to the set of classes $x^k$ for $1\le k\le p^n$ and $yx^k$ for $1\le k\le p^n-1$, and the operations act by the following formulas (Ravenel, proof of Lemma 6.2.6, p. 64). The formulas are computed in $H^*(B;\mathbb F_p)$; on $\widetilde H^*(X;\mathbb F_p)$ a label outside these ranges stands for zero, and coefficients are read modulo $p$:

    $$
    \begin{aligned}
    Q_i(x^k)&=0, & Q_i(yx^k)&=x^{k+p^i},\\
    P_t^0(x^k)&=k x^{k+p^t-1}, & P_t^0(yx^k)&=k yx^{k+p^t-1}.
    \end{aligned}
    $$

- For a finite $p$-local complex $Y$, the Atiyah–Hirzebruch spectral sequence computes $K(n)^*(Y)$ from the mod $p$ cohomology of $Y$. The earliest differential in it that can be nonzero comes from $Q_n$, and the rank equality amounts to the collapse of this spectral sequence (Ravenel, paragraph after Definition 6.2.3, p. 62, and Theorem A.3.7, p. 136).
- The triviality of $Q_n$ and the rank equality hold for every finite spectrum whose top and bottom cells differ in dimension by at most $2p^n-2$ (Ravenel, paragraph after Theorem 6.2.4, p. 63).

## Sources

- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Annals of Mathematics Studies 128, Princeton University Press, 1992, opening of Chapter 6 for $n>0$, Definitions 6.2.3 and 6.2.5 for the conditions, Lemma 6.2.6 and its proof for the example and the odd-prime calculations, and the paragraphs after Definition 6.2.3 and Theorem 6.2.4 for the remarks on the spectral sequence and on small cell spans, pp. 62–64; Theorem A.3.7, p. 136, for the spectral sequence. Page numbers refer to the author's posted PDF dated 17 November 2026.
