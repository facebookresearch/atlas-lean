# Order of vanishing from the length of a principal quotient

The order of a ring element measures what remains after quotienting by its principal ideal. For $a$ in a commutative ring $R$, this is the length of $R/(a)$ as an $R$-module. The product formula comes from multiplication on quotients. Exactness at the middle and surjectivity on the right hold for every multiplier; the nonzerodivisor condition ensures injectivity on the left.

## The order and its value at zero

- [Order of a ring element from its principal left ideal](order-of-a-ring-element.md)
- [The order at zero is the length of the regular module](order-at-zero.md)

## The three terms of the multiplication sequence

- [Multiplication by a nonzerodivisor embeds one quotient module into another](multiplication-on-quotients.md)
- [Multiplication and reduction are exact at the middle quotient](exactness-at-the-middle-quotient.md)
- [Reduction from the product ideal onto the principal quotient](reduction-from-a-product-ideal.md)

## Products, powers and divisibility

- [Multiplication by a nonzerodivisor adds orders](order-of-a-product.md)
- [The order of a power of a nonzerodivisor](order-of-a-power.md)
- [Associated ring elements have the same order](order-of-associated-elements.md)
- [Divisibility gives an inequality of principal-quotient lengths](divisibility-and-order.md)

## When is the length finite?

For a nonzerodivisor $a$ in a Noetherian commutative ring of dimension at most one, $R/(a)$ has finite length: apply [Principal Annihilator](../length-ne-top-of-is-torsion-by-non-zero.md) to the cyclic module $R/(a)$, which is annihilated by $a$. This uses finite generation and the dimension bound for finiteness, not for the product identity above.

## Related results

- [Length of a module](../../graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md)
- [Counting the steps of a composition series](https://github.com/facebookresearch/atlas-lean/blob/d9ac0d677fa8b48788be8319be3c55e8e615225c/graph/roadmap/RingTheory/local-rings/length-of-modules/length-from-a-composition-series.md)
- [A module has finite length iff it is both Artinian and Noetherian](https://github.com/facebookresearch/atlas-lean/blob/648727f115a1785b59ca4540bdd553715ee4815c/graph/roadmap/RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules/finite-length-iff-artinian-noetherian.md)
- [Every element of a minimal prime ideal is a zero divisor](https://github.com/facebookresearch/atlas-lean/blob/415b754f18d1a234de24e3db8162981c54ad6163/graph/roadmap/RingTheory/local-rings/krull-dimension/minimal-prime-consists-of-zero-divisors.md)

## Sources

- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.121.1, Tag 02MC](https://stacks.math.columbia.edu/tag/02MC), including the proof by multiplication on principal quotients.
- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.119.11, Tag 00PF](https://stacks.math.columbia.edu/tag/00PF), for finite lengths of quotients by nonzero elements in the one-dimensional Noetherian domain case.
