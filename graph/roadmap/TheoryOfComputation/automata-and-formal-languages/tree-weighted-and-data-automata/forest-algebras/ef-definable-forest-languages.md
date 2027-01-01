# Forest languages definable in the temporal logic EF

A regular forest language is definable in the temporal logic EF exactly when its syntactic forest algebra satisfies two identities.

**Theorem.** A [regular](regularity-is-recognition-by-a-finite-forest-algebra.md) forest language $L \subseteq H_A$ is [definable in EF](temporal-logic-ef.md) if and only if its [syntactic forest algebra](syntactic-forest-algebra.md) $(H_L, V_L)$ satisfies

1. $H_L$ is idempotent and commutative: $h + h = h$ and $g + h = h + g$ for all $g, h \in H_L$; and
2. $vh + h = vh$ for all $v \in V_L$ and $h \in H_L$.

A regular forest language is one definable in monadic second-order logic over forests, equivalently one whose syntactic forest algebra is finite; the languages definable in EF are regular, since the logic is a fragment of monadic second-order logic.

The source credits the theorem to Bojańczyk and Walukiewicz's chapter "Forest algebras", cited below, and gives a new, purely algebraic proof of the reformulation that it becomes in light of [the algebraic base of EF](ef-definable-languages-and-iterated-wreath-products-of-u1.md): [a finite forest algebra satisfies the two identities exactly when it divides an iterated wreath product of copies of $U_1$](forest-algebras-dividing-iterated-wreath-products-of-u1.md).

## Depends on

- [Regular forest languages](regular-forest-languages.md)
- [The temporal logic EF over forests](temporal-logic-ef.md)
- [Syntactic forest algebra of a forest language](syntactic-forest-algebra.md)
- [Regular forest languages are those recognized by finite forest algebras](regularity-is-recognition-by-a-finite-forest-algebra.md)

## Proof depends on

- [A forest language is regular if and only if its syntactic forest algebra is finite](regular-forest-languages-have-finite-syntactic-forest-algebras.md)
- [Forest languages recognized by iterated wreath products of $U_1$](ef-definable-languages-and-iterated-wreath-products-of-u1.md)
- [Finite forest algebras dividing an iterated wreath product of copies of $U_1$](forest-algebras-dividing-iterated-wreath-products-of-u1.md)
- [Syntactic forest algebra of a forest language](syntactic-forest-algebra.md)
- [Regular forest languages are those recognized by finite forest algebras](regularity-is-recognition-by-a-finite-forest-algebra.md)

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 6, Theorem 6.1, credited there to the chapter cited below, and the paragraph before Theorem 6.2 reformulating it in light of Theorem 5.2; Section 3, opening paragraphs (the logics described there are fragments of monadic second-order logic, so the languages they define are regular). Theorem 6.1 is stated there for every forest language $L \subseteq H_A$; the page states it for regular $L$, the case its route through Theorem 6.2 covers, that proof being by induction on the size of the horizontal monoid.
- M. Bojańczyk and I. Walukiewicz, "Forest algebras", in J. Flum, E. Grädel and T. Wilke (editors), *Logic and Automata: History and Perspectives*, Amsterdam University Press, 2008: the source of Theorem 6.1, as credited above; not read here.
