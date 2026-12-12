# Residue fields and fibers of polynomial quotients

Fix a prime $\mathfrak p$ of the coefficient ring $R$. Forming the fiber of $R[X]$ replaces its coefficients by the residue field $k=\kappa(\mathfrak p)$ and leaves a polynomial variable. Taking the residue field at the extended prime $\mathfrak pR[X]$ goes further: the result is the rational function field $k(T)$. A different prime above $\mathfrak p$ need not give that field. For a quotient of $R[X]$, the fiber keeps the specialized relations as an ideal and need not itself be a field.

## Passing to the residue field of the extended prime

- [The residue field at an extended polynomial prime](residue-field-of-the-extended-prime.md)
- [The residue-field isomorphism on an arbitrary polynomial](image-of-a-polynomial.md)
- [Constants under the inverse residue-field isomorphism](inverse-on-constants.md)
- [The rational function variable under the inverse isomorphism](inverse-on-the-indeterminate.md)

## Passing to the fiber of a presented algebra

- [The fiber of a one-generator algebra from its defining relations](presentation-of-the-fiber.md)
- [A pure tensor in the polynomial presentation of the fiber](image-of-a-pure-tensor.md)
- [A fiber ideal has a generator coming from the original ideal](a-generator-from-the-original-ideal.md)

## Related results

- [The residue field at a prime ideal](https://github.com/facebookresearch/atlas-lean/blob/dfaeeed1dc1484f3c1d4fb87cbfca9529af46d7a/graph/roadmap/RingTheory/local-rings/local-rings-and-residue-fields/residue-field-at-a-prime-ideal/README.md)
- [Factoring a ring map through the residue field at a prime](https://github.com/facebookresearch/atlas-lean/blob/dfaeeed1dc1484f3c1d4fb87cbfca9529af46d7a/graph/roadmap/RingTheory/local-rings/local-rings-and-residue-fields/residue-field-at-a-prime-ideal/factor-through-the-residue-field.md)
- [Residue field of a local ring](../residue-field-local-ring.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Corollary (12.23), p. 75, for the residue field at a prime.
- A. Gathmann, [*Algebraic Geometry*](https://agag-gathmann.math.rptu.de/class/alggeom-2002/alggeom-2002.pdf), Kaiserslautern course notes, 2002/2003, Definition 5.1.1 and Remark 5.1.3, p. 75; Lemma 5.4.7, p. 85, and Example 5.4.10, p. 86, for affine fibers via a tensor product.
