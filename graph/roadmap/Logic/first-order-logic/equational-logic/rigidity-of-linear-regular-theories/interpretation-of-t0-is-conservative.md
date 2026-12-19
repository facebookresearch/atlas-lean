# The interpretation of T₀ in the theory of a failing instance is conservative

Let $T$ be the [theory of an instance](theory-of-a-word-problem-instance.md) of the word problem for monoids, and $I$ the assignment of terms of $T$ to the symbols of [$T_0$](the-theory-t0.md) [given by](interpretation-of-t0-and-special-terms.md) $I(l) = m(u(\alpha(x_1)), x_2)$, $I(r) = m(v(\alpha(x_1)), x_2)$ and $I(m) = m(x_1, x_2)$. Then $I : T_0 \to T$ is a [linear-regular](linear-regular-interpretations.md) [interpretation](interpretations-of-equational-theories.md). If the instance does not hold, that is, $u$ and $v$ are not equivalent under the Thue system of its pairs, then $I$ is [conservative](conservative-interpretations.md): for all terms $s$ and $s'$ of $T_0$, $T \vdash \bar I(s) = \bar I(s')$ implies $T_0 \vdash s = s'$.

## Remarks

The source's claims beyond the statement above. Lemma 3.5 of the source also states the converse: if $I$ is conservative, then (2) fails (p. 5); the printed computation behind this converse leaves its last equality unjustified (issue #51935). The page states only the direction that the proof of Theorem 3.1 uses.

## Depends on

- [The equational theory of an instance of the word problem for monoids](theory-of-a-word-problem-instance.md)
- [The theory T₀ with the axiom l(x₁, x₂) = r(x₂, x₁)](the-theory-t0.md)
- [The interpretation of T₀ in the theory of an instance, and special terms](interpretation-of-t0-and-special-terms.md)
- [Interpretations of equational theories](interpretations-of-equational-theories.md)
- [Linear-regular interpretations](linear-regular-interpretations.md)
- [Conservative interpretations](conservative-interpretations.md)

## Proof depends on

- [Unary terms are provably equal in the theory of an instance exactly when their words are Thue equivalent](unary-terms-and-thue-equivalence.md)
- [The symbol α takes no part in a rewrite step by a word equation of the theory of an instance](alpha-takes-no-part-in-word-rewrite-steps.md)
- [Derivations in the theory of an instance keep the number of occurrences of m](derivations-keep-the-number-of-m.md)
- [Equational derivability is replacement of equals](../equational-derivability-is-replacement-of-equals.md)

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 3, Lemma 3.5 with its proof, p. 5.
