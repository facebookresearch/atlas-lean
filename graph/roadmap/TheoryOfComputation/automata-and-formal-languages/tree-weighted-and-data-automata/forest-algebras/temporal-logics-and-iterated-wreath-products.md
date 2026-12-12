# Temporal logics and iterated wreath products

Closing the class of all languages recognized by a given family of finite forest algebras under Boolean combinations and language composition gives exactly the languages recognized by iterated wreath products of algebras from that family.

For a class $\mathcal{A}$ of finite forest algebras, write $\mathrm{TL}[\mathcal{A}]$ for the class of forest languages [recognized](syntactic-forest-algebra.md) by [iterated wreath products](wreath-product-of-forest-algebras.md) of forest algebras from $\mathcal{A}$.

**Corollary.** Let $\mathcal{A}$ be a class of finite forest algebras and let $\mathcal{L}$ be the class of forest languages recognized by the algebras of $\mathcal{A}$. Then $\mathrm{TL}[\mathcal{L}] = \mathrm{TL}[\mathcal{A}]$, where $\mathrm{TL}[\mathcal{L}]$ is the [temporal logic with language base](language-composition-and-language-bases.md) $\mathcal{L}$.

Such a class $\mathcal{A}$ is called an *algebraic base* of the language class $\mathrm{TL}[\mathcal{A}]$, which may have several.

## Depends on

- [Language composition and the temporal logic with a language base](language-composition-and-language-bases.md)
- [Wreath product of forest algebras](wreath-product-of-forest-algebras.md)
- [Syntactic forest algebra of a forest language](syntactic-forest-algebra.md)

## Proof depends on

- [Wreath products realize sequential composition](wreath-products-realize-sequential-composition.md)
- [The direct product of forest algebras embeds in their wreath product](direct-product-of-forest-algebras.md)
- [Language composition and the temporal logic with a language base](language-composition-and-language-bases.md)
- [Syntactic forest algebra of a forest language](syntactic-forest-algebra.md)

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 5, the opening paragraph (the notation $\mathrm{TL}[\mathcal{A}]$), Corollary 5.1, stated there as a corollary of Theorem 4.2, and the paragraph after it (the term algebraic base, and that a class may have several). The source puts no finiteness hypothesis on the class of algebras; the page takes finite ones, the case Theorem 4.2 covers.
