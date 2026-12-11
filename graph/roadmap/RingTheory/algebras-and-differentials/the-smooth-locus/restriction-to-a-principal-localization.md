# Restricting the smooth locus to a principal localization

Let $R\to A\to B$ be maps of commutative rings with identity, where the given map $R\to B$ is the composite. Fix $f\in A$ and suppose $A\to B$ realizes the localization at the powers of $f$. Write $j:\operatorname{Spec}B\to\operatorname{Spec}A$ for contraction of prime ideals. For either algebra $E=A,B$, let $U_{E/R}$ consist of the primes where $E$ localized at that prime is formally smooth over $R$. Then

$$j^{-1}(U_{A/R})=U_{B/R}.$$

There is no finite-presentation hypothesis here. The inverse image is taken under contraction to $A$; both smooth loci are relative to the same ring $R$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.smoothLocus_comap_of_isLocalization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Locus.lean#L110 "Algebra.smoothLocus_comap_of_isLocalization").
