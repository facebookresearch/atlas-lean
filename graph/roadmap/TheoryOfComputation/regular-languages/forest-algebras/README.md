# Forest algebras

A [forest algebra](forest-algebra.md) separates the operations on forests from the operations on contexts. The syntactic construction compares forests by what every context can observe about membership in a language. In particular, contexts with a hole at the outer forest level can add siblings without placing a forest below a new node.

For example, fix a letter $a$ in a finite alphabet with at least two letters. For the language of forests containing a node labelled $a$, the two forest classes distinguish whether $a$ occurs. Its syntactic algebra is $\mathcal U_1$: the horizontal monoid can be written as $\{0,1\}$ under maximum, and the vertical monoid consists of the identity and the constant map with value $1$. See Bojańczyk, Straubing and Walukiewicz, [*Wreath products of forest algebras, with applications to tree logics*](https://arxiv.org/pdf/1208.6172v2), §5, p. 15, which writes $\infty$ for this horizontal $1$.

- [Forest algebra](forest-algebra.md)
- [Recognition of a forest language by a morphism](recognition-by-a-forest-algebra.md)
- [Syntactic equivalence of forests](syntactic-equivalence-of-forests.md)
- [Syntactic equivalence of forest contexts](syntactic-equivalence-of-contexts.md)
- [The syntactic equivalences form a forest algebra congruence](syntactic-forest-congruence.md)
- [The syntactic quotient and its projection](syntactic-forest-quotient.md)
- [The syntactic forest morphism recognizes its language](syntactic-morphism-recognizes.md)
- [Factorization through a surjective recognizing morphism](syntactic-morphism-factorization.md)
- [Division of forest algebras](forest-algebra-division.md)
- [The syntactic algebra divides every recognizing algebra](syntactic-algebra-divides-recognizer.md)
- [Division agrees with transformation-monoid division](forest-algebra-division-iff-tm-division.md)
- [Regular forest languages are those recognized by finite forest algebras](regular-forest-languages-are-recognized-by-finite-forest-algebras.md)
- [Forest languages definable in the temporal logic EF](ef-definable-forest-languages.md)
- [Piecewise testable forest languages](piecewise-testable-forest-languages.md)
