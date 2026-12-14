# The theory of an instance of the word problem is rigid exactly when the instance fails

Let $T$ be the [theory of an instance](theory-of-a-word-problem-instance.md) of the word problem for monoids, with words $u$ and $v$. Then $T$ is [rigid](rigid-equational-theories.md) if and only if the instance does not hold, that is, if and only if $u$ and $v$ are not equivalent under the Thue system of its pairs.

## Remarks

The source states, in its proof of Theorem 3.1: "For an arbitrary instance of the word problem for monoids, $\bigwedge_{i \in n} u_i = v_i \vdash u = v$ (2) where $u_i, v_i, u, v$ are words over a finite alphabet, we will define a theory $T$ such that $T$ is rigid iff (2) does not hold." and "An easy argument shows that if (2) holds then there is an obvious flabby term in $T$ and hence $T$ is not rigid, (cf. Lemma 3.4)." (p. 3), and, for the converse: "Having established the above, to get a contradiction, we shall assume that (2) does not hold but $T$ is still not rigid. Let $t(x_1, \dots, x_n)$ be a flabby term in $T$ and $\sigma \in S_n$ such that (1) holds. Then, by Lemma 3.6, $T \vdash \hat t(x_1, \dots, x_n) = \hat t(x_{\sigma(1)}, \dots, x_{\sigma(n)})$ (3) holds." (p. 3), ending "and since $I$ is conservative $T_0 \vdash s(x_1, \dots, x_n) = s(x_{\sigma(1)}, \dots, x_{\sigma(n)})$. But this mean that $s$ is a flabby term in $T_0$, contradicting rigidity of $T_0$." (p. 4).

## Depends on

- [The equational theory of an instance of the word problem for monoids](theory-of-a-word-problem-instance.md)
- [Rigid equational theories](rigid-equational-theories.md)

## Proof depends on

- [If an instance of the word problem holds, its theory is not rigid](instance-that-holds-gives-a-flabby-term.md)
- [An equational theory with linear-regular axioms is linear-regular](linear-regular-axioms-give-a-linear-regular-theory.md)
- [A linear-regular theory is rigid if and only if it has no flabby term](rigid-iff-no-flabby-term.md)
- [Flabby terms](flabby-terms.md)
- [The theory T₀ with the axiom l(x₁, x₂) = r(x₂, x₁)](the-theory-t0.md)
- [T₀ is rigid](t0-is-rigid.md)
- [The interpretation of T₀ in the theory of an instance, and special terms](interpretation-of-t0-and-special-terms.md)
- [The interpretation of T₀ in the theory of a failing instance is conservative](interpretation-of-t0-is-conservative.md)
- [The map sending each term of the theory of an instance to a special term](map-to-special-terms.md)
- [The map to special terms keeps the variables of a term and their order](map-to-special-terms-keeps-variables.md)
- [The map to special terms preserves provable equality](map-to-special-terms-preserves-provable-equality.md)

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 3, the proof of Theorem 3.1, pp. 3–4.
