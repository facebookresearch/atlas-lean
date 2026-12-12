# A forest language is regular if and only if its syntactic forest algebra is finite

The syntactic forest algebra is the smallest recognizing algebra, so a forest language is regular exactly when this smallest algebra is finite.

Let $A$ be a finite alphabet and $L \subseteq H_A$ a forest language. Then $L$ is [regular](regular-forest-languages.md) if and only if its [syntactic forest algebra](syntactic-forest-algebra.md) $(H_L, V_L)$ is finite.

The syntactic morphism recognizes $L$ and $(H_L, V_L)$ divides every forest algebra that recognizes $L$, so the equivalence follows from the [characterization of regularity by finite recognizing algebras](regularity-is-recognition-by-a-finite-forest-algebra.md): if $(H_L, V_L)$ is finite, the syntactic morphism shows that $L$ is regular; if $L$ is regular, some finite forest algebra recognizes it, and $(H_L, V_L)$, a quotient of a subalgebra of it, is finite.

**Remarks.** The source's claims beyond the statement above, on computing the syntactic forest algebra:

- "An important fact in applications of this theory is that one can effectively compute the syntactic morphism and algebra of a regular forest language $L$ from any automaton that recognizes $L$. (See [3].)" (Bojańczyk, Straubing and Walukiewicz, Section 4.2, last sentences of the first paragraph; the reference [3] there is Bojańczyk and Walukiewicz, "Forest algebras".)
- "We assume the language is given by its syntactic forest algebra, which can be computed in polynomial time from any recognizing forest algebra." (Bojańczyk, Segoufin and Straubing, Section 4, proof of Corollary 4.2.)
- "... there is an exponential translation from automata into forest algebras." (the same paper, Section 4, the paragraph after the proof of Corollary 4.2, which draws from it an exponential upper bound when the language is given by a deterministic or nondeterministic automaton.)

## Depends on

- [Regular forest languages](regular-forest-languages.md)
- [Syntactic forest algebra of a forest language](syntactic-forest-algebra.md)

## Proof depends on

- [A forest language is regular if and only if a finite forest algebra recognizes it](regularity-is-recognition-by-a-finite-forest-algebra.md)
- [Syntactic forest algebra of a forest language](syntactic-forest-algebra.md)

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 4.2 (the syntactic morphism recognizes $L$ and $(H_L, V_L)$ divides every forest algebra that recognizes $L$; computability from an automaton).
- M. Bojańczyk, L. Segoufin and H. Straubing, "Piecewise testable tree languages", *Logical Methods in Computer Science* 8(3:26), 2012, [doi:10.2168/LMCS-8(3:26)2012](https://doi.org/10.2168/LMCS-8%283%3A26%292012), published journal edition: Section 3, paragraph "Forest algebras" ("$\alpha_L$ always recognizes $L$ and it is easy to show that $L$ is regular iff $(H_L, V_L)$ is finite"); Section 4, proof of Corollary 4.2 and the paragraph after it (the computation of the syntactic algebra and the exponential translation from automata).
