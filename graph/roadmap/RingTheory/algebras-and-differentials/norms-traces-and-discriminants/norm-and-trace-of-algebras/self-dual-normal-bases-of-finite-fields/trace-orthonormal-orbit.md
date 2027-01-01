# Self-duality of a Frobenius normal basis

Put $k=\mathbb F_q$ and $L=\mathbb F_{q^n}$, where $q$ is a prime power and $n\ge1$. Write $\phi(x)=x^q$ and $T=\operatorname{Tr}_{L/k}$. Let $\alpha$ generate a normal basis: the conjugates $b_i=\phi^i(\alpha)$ for $0\le i<n$ form a $k$-basis. It is **self-dual** if its trace pairings satisfy

$$T(b_i b_j)=\begin{cases}1 & i=j,\\0 & i\ne j.\end{cases}$$

Thus the dual vector to each $b_i$ is that same $b_i$, not merely another element of the Frobenius orbit.

## Depends on

- [The Galois field with pⁿ elements](../../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Normal basis theorem for finite fields](../../../../../Combinatorics/elementary-enumeration/necklaces-over-a-group-with-identity-product/exists-normal-basis-finite-field.md)
- [Normal basis coordinates turn Frobenius into rotation](../../../../../Combinatorics/elementary-enumeration/necklaces-over-a-group-with-identity-product/normal-basis-map-bijective-frobenius.md)
- [The trace form is invariant under algebra isomorphisms](../../tale-algebras-and-the-trace-form/trace-form-apply-of-alg-equiv.md)
- [Dual basis with respect to a perfect pairing](../../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/dual-bases-of-perfect-pairings/dual-basis.md)

## Proof depends on

None; this is a definition.

## Expansion

Check the ordered trace-duality convention against the source. Distinguish
the definition for a given basis from the test for an arbitrary element
whose conjugates are not yet known to form a basis.

## Related results

- [A trace test for self-dual normal generators using cyclic offsets](trace-test-for-a-normal-generator.md)
- [Recognizing the trace-dual family by its pairings](../trace-dual-bases-in-separable-extensions/recognizing-a-dual-family.md), for the criterion in any finite separable extension.

## Sources

- F. Arnault, E. J. Pickett and S. Vinatier, [*Construction of self-dual normal bases and their complexity*](https://arxiv.org/pdf/1007.4899v2), arXiv:1007.4899v2 (6 May 2011), introduction, p. 2, definition of a self-dual normal basis. Published in *Finite Fields and Their Applications* 18 (2012), 458–472.
