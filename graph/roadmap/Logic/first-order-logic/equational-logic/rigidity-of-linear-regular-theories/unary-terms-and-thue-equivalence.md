# Unary terms are provably equal in the theory of an instance exactly when their words are Thue equivalent

Let $T$ be the [theory of an instance](theory-of-a-word-problem-instance.md) of the word problem for monoids, with alphabet $G$ and pairs $(u_1, v_1), \dots, (u_k, v_k)$, and let $R$ be the list of [rewriting rules](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/rule.md) $(u_1, v_1), \dots, (u_k, v_k)$. For any two words $w_1$ and $w_2$ over $G$, the triple $(R, w_1, w_2)$ is a yes-instance of the [word problem of a Thue system](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/thue-wp.md) if and only if

$$
T \vdash w_1(x_1) = w_2(x_1).
$$

## Remarks

The source's claims beyond the statement above. The source states this as item 1 of Lemma 3.3, one of several easy observations on derivations in $T$ that it records without proof, with consequence in the theory of monoids on the left of (7) (p. 4); the page writes that consequence relation as equivalence under the Thue system of the pairs $(u_i, v_i)$, as on the page on the theory of an instance.

## Depends on

- [The equational theory of an instance of the word problem for monoids](theory-of-a-word-problem-instance.md)
- [Rewriting rules](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/rule.md)
- [The word problem of a Thue system](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/thue-wp.md)

## Proof depends on

- [Equational derivability is replacement of equals](../equational-derivability-is-replacement-of-equals.md)
- [Derivations in the theory of an instance keep the number of occurrences of m](derivations-keep-the-number-of-m.md)
- [One-step rewriting](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/step.md)

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 3, Lemma 3.3, item 1, equation (7), p. 4.
