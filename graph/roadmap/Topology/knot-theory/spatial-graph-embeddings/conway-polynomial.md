# Conway polynomial of an oriented link

The Conway polynomial is the unique invariant of nonempty oriented links in $3$-space with values in $\mathbb Z[z]$ that is $1$ on the unknot and satisfies the skein relation $\nabla_{L_+}-\nabla_{L_-}=z\,\nabla_{L_0}$; for a knot it has the form $1+a_2z^2+a_4z^4+\cdots$.

An *oriented link* is a nonempty finite disjoint union of oriented tame closed curves in $S^3$, considered up to orientation-preserving ambient isotopy. Three oriented links $L_+$, $L_-$ and $L_0$ form a *skein triple* if they coincide outside a ball, in which $L_+$ has a positive crossing, $L_-$ the negative crossing, and $L_0$ the oriented smoothing with no crossing, in some regular projection. The *Conway polynomial* $\nabla_L(z)\in\mathbb Z[z]$ is the function of oriented links, invariant under ambient isotopy, determined by

1. $\nabla_U(z)=1$ for the unknot $U$;
2. $\nabla_{L_+}(z)-\nabla_{L_-}(z)=z\,\nabla_{L_0}(z)$ for every skein triple.

Such an invariant exists and is unique; it can be computed as $\nabla_L(t^{1/2}-t^{-1/2})=\det\big(t^{1/2}V-t^{-1/2}V^{\mathsf T}\big)$ from a Seifert matrix with $V_{ij}=-\mathrm{lk}(x_i^+,x_j)$, where the $x_i$ form a basis of the first homology of a connected Seifert surface of $L$ and $x_i^+$ is $x_i$ pushed off the surface in the positive normal direction. For a knot $K$, $\nabla_K(z)=1+a_2(K)z^2+a_4(K)z^4+\cdots$ has only even powers, and $a_2(K)\bmod2$ is the Arf invariant of $K$; for a two-component link $L=\gamma\cup\delta$ the coefficient of $z$ is $\mathrm{lk}(\gamma,\delta)$, the [linking number](linking-number.md). The split link of two components has $\nabla=0$.

For the trefoil, $\nabla(z)=1+z^2$, so $a_2=1$; for the Hopf link, $\nabla(z)=\pm z$.

## Depends on

- [Linking number of two disjoint oriented closed curves](linking-number.md)

## Proof depends on

None.

## Sources

- J. H. Conway, *An enumeration of knots and links, and some of their algebraic properties*, in *Computational Problems in Abstract Algebra*, Pergamon Press, 1970, pp. 329–358. <https://doi.org/10.1016/b978-0-08-012975-4.50034-5>
- Louis H. Kauffman, *The Conway polynomial*, Topology 20 (1981), no. 1, 101–108. <https://doi.org/10.1016/0040-9383(81)90017-3>
- W. B. Raymond Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics, vol. 175, Springer, 1997, Ch. 8 (*The Conway Polynomial, Signatures and Slice Knots*, pp. 79–92) and Ch. 10 (*The Arf Invariant and the Jones Polynomial*, pp. 103–109). <https://doi.org/10.1007/978-1-4612-0691-0>
