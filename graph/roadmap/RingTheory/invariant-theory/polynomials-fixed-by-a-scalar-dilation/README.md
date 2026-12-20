# Polynomials fixed by a scalar dilation over a finite field

Let $a\ne 1$ be a nonzero element of the finite field $\mathbb F_q$, and write $k$ for its multiplicative order. The substitution $X\mapsto aX$ fixes exactly the polynomials in $X^k-1$. Here $f(aX)=f(X)$ means equality of polynomials, not just agreement on the elements of $\mathbb F_q$. The order $k$ also enters the count of fixed monic irreducibles in each positive degree.

- [The orbit polynomial of a scalar dilation](orbit-polynomial.md)
- [The orbit product equals $X^k-1$](orbit-product.md)
- [A fixed polynomial is constant on the orbit of one](orbit-values.md)
- [Induction on polynomial degree](degree-induction.md)
- [Division by a nonconstant polynomial lowers degree](degree-of-quotient.md)
- [The fixed polynomials of a scalar dilation](composition-with-the-orbit-polynomial.md)
- [Degrees of polynomials fixed by a scalar dilation](fixed-degrees.md)
- [Counting irreducible polynomials fixed by a scalar dilation](fixed-irreducibles.md)
- [Power compositions and dilation-fixed irreducibles](power-composition-correspondence.md) — the change of variable that reduces the fixed-polynomial count to power compositions.
- [A root test for irreducible power compositions](power-composition-root-test.md) — tests irreducibility by the order of a power of a root.
- [Counting full-degree elements with a primitive power](full-degree-primitive-power-count.md) — uses subfields and Möbius inversion to count the roots that pass the order test.
- [Counting irreducible power compositions](power-composition-enumeration.md) — obtains the polynomial count from the order test and the full-degree root count.

## Related results

- [The polynomial ring fixed by a translation subspace](../translation-invariant-polynomials-over-finite-fi/the-fixed-polynomial-ring.md)
- [Translation-invariant polynomials over finite fields](https://github.com/facebookresearch/atlas-lean/blob/90be4b5d88069436b2571ab802230baa101a7816/graph/roadmap/RingTheory/invariant-theory/translation-invariant-polynomials-over-finite-fi/README.md), for the different substitutions $X\mapsto X+s$.

## Sources

- Lucas Reis, [*The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q, revisited*](https://doi.org/10.1016/j.jpaa.2017.06.008), *Journal of Pure and Applied Algebra* 222 (2018), 1087–1094, §3.1, Theorems 3.1–3.2, p. 1092; read as [arXiv:1608.03915v2](https://arxiv.org/abs/1608.03915v2), §3.1 (beginning on p. 5), Theorems 3–4, p. 6. Theorem 3.2 presents the enumeration of T. Garefalakis.
