# Forest languages recognized by iterated wreath products of $U_1$

One two-element algebra generates the logic EF: closing $U_1$ under the wreath product gives exactly the EF-definable forest languages.

**Theorem.** A forest language is [definable in EF](temporal-logic-ef.md) if and only if it is [recognized](syntactic-forest-algebra.md) by an [iterated wreath product](wreath-product-of-forest-algebras.md) of copies of [$U_1$](u1-forest-algebra.md).

The EF row lists the singleton [algebraic base](temporal-logics-and-iterated-wreath-products.md) $\{U_1\}$. The [language base of EF](language-base-of-ef.md) gives the description: $U_1$ is the syntactic forest algebra for occurrence of $a$ over an alphabet containing $a$ and at least one other letter. For any assignment of labels to the vertical monoid, collect the labels sent to the absorbing map. The resulting forest value is $\infty$ exactly when some collected label occurs. Testing the accepting subset therefore needs only a Boolean combination of occurrence tests; assigning just $a$ to the absorbing map recovers the individual test for $a$.

## Depends on

- [The temporal logic EF over forests](temporal-logic-ef.md)
- [The forest algebra $U_1$](u1-forest-algebra.md)
- [Wreath product of forest algebras](wreath-product-of-forest-algebras.md)
- [Syntactic forest algebra of a forest language](syntactic-forest-algebra.md)

## Proof depends on

- [The language base of EF](language-base-of-ef.md)
- [Temporal logics and iterated wreath products](temporal-logics-and-iterated-wreath-products.md)
- [The forest algebra $U_1$](u1-forest-algebra.md)
- [Syntactic forest algebra of a forest language](syntactic-forest-algebra.md)

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 5, Theorem 5.2 with the EF row of Figure 2 (the algebraic base of EF is $U_1$) and the paragraph after it ($U_1$ is the syntactic forest algebra of occurrence of $a$ over an alphabet with at least two letters; every language of the language base of EF is recognized by $U_1$, and every language recognized by $U_1$ is a Boolean combination of members of that base).
