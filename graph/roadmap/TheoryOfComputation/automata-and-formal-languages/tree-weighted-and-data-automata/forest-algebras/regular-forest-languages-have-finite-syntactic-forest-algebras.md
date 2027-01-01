# A forest language is regular if and only if its syntactic forest algebra is finite

A forest language is regular exactly when its syntactic forest algebra is finite.

Let $A$ be a finite alphabet and $L \subseteq H_A$ a forest language. Then $L$ is [regular](regular-forest-languages.md) if and only if its [syntactic forest algebra](syntactic-forest-algebra.md) $(H_L, V_L)$ is finite.

## Remarks

The source's claims beyond the statement above. They concern computing the syntactic forest algebra:

The syntactic algebra and morphism are computable from automata; an exponential translation to a recognizing algebra is known, and passing from it to the syntactic algebra takes polynomial time. See Bojańczyk, Straubing and Walukiewicz, §4.2, first paragraph, citing Bojańczyk and Walukiewicz, *Forest algebras*; and Bojańczyk, Segoufin and Straubing, §4, proof of Corollary 4.2 and the following paragraph.

## Depends on

- [Regular forest languages](regular-forest-languages.md)
- [Syntactic forest algebra of a forest language](syntactic-forest-algebra.md)

## Proof depends on

- [A forest language is regular if and only if a finite forest algebra recognizes it](regularity-is-recognition-by-a-finite-forest-algebra.md)
- [Syntactic forest algebra of a forest language](syntactic-forest-algebra.md)

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 4.2 (the syntactic morphism recognizes $L$ and $(H_L, V_L)$ divides every forest algebra that recognizes $L$; computability from an automaton).
- M. Bojańczyk, L. Segoufin and H. Straubing, "Piecewise testable tree languages", *Logical Methods in Computer Science* 8(3:26), 2012, [doi:10.2168/LMCS-8(3:26)2012](https://doi.org/10.2168/LMCS-8%283%3A26%292012), published journal edition: Section 3, paragraph "Forest algebras" (finite syntactic algebra criterion); Section 4, proof of Corollary 4.2 and the paragraph after it (the computation of the syntactic algebra and the exponential translation from automata).
