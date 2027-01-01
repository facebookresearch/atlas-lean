# Nonperiodic morphisms preserve primitivity of binary words

A nonperiodic morphism maps every primitive word over two letters, in which both letters occur at least twice, to a primitive word.

Let $W \in \{y, z\}^*$ be a [primitive word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md) in which each of the letters $y$ and $z$ occurs at least twice, and let $\alpha : \{y, z\}^* \to \Sigma^*$, for an alphabet $\Sigma$, be a morphism with $\alpha(yz) \neq \alpha(zy)$. Then $\alpha(W)$ is primitive.

## Remarks

The source's claims beyond the statement above. Saarela (Fundamenta Informaticae 2018, Section 1) states a stronger result, Theorem 1.3: if $x$ and $y$ do not commute and $h(X)=x$, $h(Y)=y$, then the primitive words $W\in\{X,Y\}^+\setminus\{X,Y\}$ whose image $h(W)$ is not primitive lie in a single conjugacy class, if there are any, and that class meets $XY^+\cup YX^+$. He attributes it to Spehner and also to Barbin-Le Rest and Le Rest, and presents it as extending Lyndon and Schützenberger's theorem that $x^ky^l=z^m$ with $k,l,m\ge2$ forces $x$, $y$ and $z$ to commute (Theorem 1.1) and the theorem of Shyr and Yu on the nonprimitive words of $x^+y^+$ (Theorem 1.2).

## Depends on

- [Primitive word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)

## Proof depends on

- [Sums and prefix sum words of words over a numeric alphabet](sums-and-prefix-sum-words.md)
- [Renaming letters to make a chosen word zero-sum](normalizing-an-alphabet-to-make-a-word-zero-sum.md)
- [A length-minimal nonperiodic solution maps some variable to a word of nonzero sum](length-minimal-nonperiodic-solutions-are-not-all-zero-sum.md)
- [Periodicity for two unknowns](../is-periodic-substitution-of-satisfied-by.md)

## Sources

- Aleksi Saarela, "Hardness Results for Constant-Free Pattern Languages and Word Equations", ICALP 2020, LIPIcs 168, Article 140 (2020), https://doi.org/10.4230/LIPIcs.ICALP.2020.140, Theorem 7 (Section 2), with the attribution to Spehner, Barbin-Le Rest and Le Rest, and Saarela
- Aleksi Saarela, *Studying word equations by a method of weighted frequencies*, Fundamenta Informaticae 162(2–3) (2018), 223–235, https://doi.org/10.3233/FI-2018-1722; read in the author's copy, https://amsaar.gitlab.io/articles/sa18fi.pdf (Section 1, Theorems 1.1 to 1.3 with the attributions; Section 5, Theorem 5.3, stated there as the absence of nonperiodic solutions of the equation $(W,Z^m)$ with $m\ge2$, and its proof).
