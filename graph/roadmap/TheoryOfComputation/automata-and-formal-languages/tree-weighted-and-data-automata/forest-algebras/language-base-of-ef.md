# The language base of EF

The forest languages definable in EF are exactly those obtained from the languages "some node carries the letter $a$" by Boolean combinations and language composition.

For a finite alphabet $A$ and a letter $a \in A$, let $E_a \subseteq H_A$ be the language of the forests over $A$ having at least one node labelled $a$, and let $\mathcal{L}_{\mathsf{EF}}$ be the language class that assigns to each finite alphabet $A$ the languages $E_a$ for $a \in A$.

**Theorem.** A forest language is [definable in EF](temporal-logic-ef.md) if and only if it belongs to $\mathrm{TL}[\mathcal{L}_{\mathsf{EF}}]$; that is, $\mathcal{L}_{\mathsf{EF}}$ is a [language base](language-composition-and-language-bases.md) of EF.

## Depends on

- [The temporal logic EF over forests](temporal-logic-ef.md)
- [Language composition and the temporal logic with a language base](language-composition-and-language-bases.md)

## Proof depends on

- [The temporal logic EF over forests](temporal-logic-ef.md)
- [Language composition and the temporal logic with a language base](language-composition-and-language-bases.md)

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 3.3, Theorem 3.2 with the EF row of Figure 1, which gives the languages defined by occurrence of $a$, for $a \in A$, as the language base of EF.
