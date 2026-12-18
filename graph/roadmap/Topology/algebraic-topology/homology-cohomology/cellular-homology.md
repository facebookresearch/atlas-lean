# Cellular chains compute singular homology

For a CW complex $X$ and an abelian group $G$, the homology of the
cellular chain complex $C_*^{\mathrm{cell}}(X;\mathbb Z)\otimes G$ is
$H_*(X;G)$. In degree zero both sides are unreduced. The isomorphisms
are natural for cellular maps.

## Depends on

- [The cellular chain complex](cellular-chain-complex.md): its differential is the composite of connecting and relative inclusion maps for successive skeleta.
- [Singular homology with coefficients](singular-homology-functor.md): the comparison is natural in the space.

## Proof depends on

- [The long exact sequence of a pair](singular-homology/homology-long-exact-sequence-pair.md): it identifies the kernels and images of the cellular differentials in the integral argument.
- [Integral homology of CW skeleta: vanishing ranges and the comparison with the whole complex](part-01/integral-homology-of-cw-skeleta.md), for the vanishing of $H_k(X^n,X^{n-1})$ off degree $n$ and of $H_k(X^n)$ above degree $n$, and the comparison of $H_k(X^n)$ with $H_k(X)$, in the integral argument.

## Expansion

Construct the same lift-and-boundary maps with coefficients in $G$:
the singular chain sequences of the skeletal pairs are split in each
degree before tensoring. Isolate the computation of $H_k(X^n,X^{n-1};G)$ (zero for $k\ne n$, one
copy of $G$ per cell for $k=n$), and prove that the same cellular boundary
matrix acts with coefficients in $G$. Show that singular homology in degree
$n$ is determined by the $(n+1)$-skeleton, using the exact sequences and,
for an infinite CW complex, the fact that a compact subset lies in a
finite subcomplex. The skeletal comparison maps give naturality.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §2.2, “Cellular Homology,” Theorem 2.35, and “Homology with Coefficients”.
- Allen Hatcher, *Algebraic Topology*, author's online edition <https://pi.math.cornell.edu/~hatcher/AT/AT.pdf> (PDF of 26 October 2022, which carries the note on the 2015 reprinting, SHA-256 bebb3032bf9021b956da3bd070eb6c67dc662cf849be9cdf6679f677560e5618), read: §2.2, Lemma 2.34 and its proof, pp. 137–139.
