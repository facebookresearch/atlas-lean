# Mod p cohomology and Morava K-theory of the stunted classifying space have equal rank

Fix an odd prime $p$ and an integer $n>0$. For the CW structure in [Stunted classifying space of the cyclic group of prime order](stunted-classifying-space.md), put $X=B_2^{2p^n}=B^{2p^n}/B^1$. Work with its based suspension spectrum in the $p$-local stable category. Thus cohomology of $X$ means reduced cohomology of the quotient, not cohomology with a disjoint base point added.

Write $H^*(X)=\widetilde H^*(X;\mathbb F_p)$ and let $Q_n$ be the mod-$p$ Steenrod operation dual to $\tau_n$ in the monomial basis of the dual Steenrod algebra. Let $K(n)$ denote Morava $K$-theory at $p$ and $K(n)^*$ its graded coefficient field. Then:

1. $Q_n$ is zero on $H^*(X)$.
2. The total dimension of $H^*(X)$ over $\mathbb F_p$ equals the graded rank of $\widetilde K(n)^*(X)$ over $K(n)^*$, counting one for each homogeneous basis element regardless of degree.

For comparison, these are the second and third conditions in [Strongly type n](strongly-type-n.md); the statement above does not use that definition.

## Depends on

- [Stunted classifying space of the cyclic group of prime order](stunted-classifying-space.md)
- [Finite spectra](../../stable-homotopy-theory/finite-spectra.md)
- [Suspension spectra](../../stable-homotopy-theory/suspension-spectra.md)
- [The reduced cohomology theory of a spectrum](../../stable-homotopy-theory/spectrum-cohomology.md)
- [Eilenberg–MacLane spectra](../../stable-homotopy-theory/spectra-and-framed-bordism/eilenberg-maclane-spectrum.md)
- [The mod-p Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/steenrod-algebra.md)
- [Milnor dual Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/milnor-dual-steenrod-algebra.md)
- [Morava K-theory](../morava-k-theory.md)

## Proof depends on

- [Atiyah–Hirzebruch spectral sequence](../../spectral-sequences/atiyah-hirzebruch-spectral-sequence.md), for the construction; that page computes unreduced cohomology through $X_+$.
- [Convergence and extensions](../../../../CategoryTheory/homological-algebra/spectral-sequences/convergence-and-extensions.md)
- [The cellular chain complex of a CW complex](../../homology-cohomology/cellular-chain-complex.md)
- [Morava K-theory](../morava-k-theory.md), for the coefficient grading and graded-field property.
- [Milnor dual Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/milnor-dual-steenrod-algebra.md), for the degree of $\tau_n$.

## Expansion

- Establish the reduced form of the Atiyah–Hirzebruch spectral sequence for ordinary cohomology and for $K(n)$ alike, or the splitting of the spectral sequence for $X_+$ into that of the base point and a complementary summand: for the suspension spectrum of the based finite CW complex $X$, a spectral sequence with $E_2^{s,t}=\widetilde H^s(X;K(n)^t(\mathrm{pt}))$, differentials $d_r$ of bidegree $(r,1-r)$ and abutment $\widetilde K(n)^{s+t}(X)$. Ravenel states the spectral sequence for a space or a connective spectrum (Theorem A.3.7(b), p. 136) and builds the homology and cohomology of a spectrum from the reduced groups of its spaces (§5.1, p. 48).

## Sources

- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Annals of Mathematics Studies 128, Princeton University Press, 1992, proof of Lemma 6.2.6, pp. 63–64, for both assertions at odd primes; Definition 6.2.3(b,c) and the paragraph following it, p. 62, for the conditions and the interpretation of the rank equality. See also the opening of Chapter 6 for $n>0$, §5.1, pp. 47–48, for suspension spectra and the reduced groups of a spectrum, §6.2, pp. 60–61, for $Q_n$ and its degree, Proposition 1.5.2(iii), p. 8, for the coefficients, and Theorem A.3.7(b), p. 136, for the spectral sequence of a space or connective spectrum. Page numbers refer to the author's posted PDF dated 17 November 2026.
