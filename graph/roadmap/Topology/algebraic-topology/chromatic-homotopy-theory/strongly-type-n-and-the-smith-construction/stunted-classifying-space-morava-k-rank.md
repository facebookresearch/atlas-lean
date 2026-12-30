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

- [Counting the rank of Morava cohomology over one period](morava-cohomology-rank-in-one-period.md)
- [The cellular chain complex of a CW complex](../../homology-cohomology/cellular-chain-complex.md)
- [Morava K-theory](../morava-k-theory.md), for the coefficient grading and graded-field property.
- [Milnor dual Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/milnor-dual-steenrod-algebra.md), for the degree of $\tau_n$.

## Expansion

Check the source for the stunting indices and the use of reduced cohomology. Apply the one-period count to the interval from $2$ to $2p^n$. Its width is $2(p^n-1)$, one less than the degree of $Q_n$.

## Sources

- D. C. Ravenel, *Nilpotence and Periodicity in Stable Homotopy Theory*, Annals of Mathematics Studies 128, Princeton University Press, 1992.
