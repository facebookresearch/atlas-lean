# The theory of an instance of the word problem is rigid exactly when the instance fails

Let $T$ be the [theory of an instance](theory-of-a-word-problem-instance.md) of the word problem for monoids, with words $u$ and $v$. Then $T$ is [rigid](rigid-equational-theories.md) if and only if the instance does not hold, that is, if and only if $u$ and $v$ are not equivalent under the Thue system of its pairs.

## Remarks

The source's claims beyond the statement above. In the proof of Theorem 3.1 the source obtains the direction from a holding instance to non-rigidity from the flabby term of Lemma 3.4 (p. 3). For the converse it supposes that (2) fails while $T$ has a flabby term $t(x_1, \dots, x_n)$, with a permutation $\sigma \in S_n$ satisfying (1), derives (3), $T \vdash \hat t(x_1, \dots, x_n) = \hat t(x_{\sigma(1)}, \dots, x_{\sigma(n)})$, from Lemma 3.6 (p. 3), and ends by using the conservativity of $I$ to get $T_0 \vdash s(x_1, \dots, x_n) = s(x_{\sigma(1)}, \dots, x_{\sigma(n)})$, so that $s$ would be a flabby term of $T_0$, against the rigidity of $T_0$ (p. 4).

## Depends on

- [The equational theory of an instance of the word problem for monoids](theory-of-a-word-problem-instance.md)
- [Rigid equational theories](rigid-equational-theories.md)

## Proof depends on

- [If an instance of the word problem holds, its theory is not rigid](instance-that-holds-gives-a-flabby-term.md)
- [An equational theory with linear-regular axioms is linear-regular](linear-regular-axioms-give-a-linear-regular-theory.md)
- [A linear-regular theory is rigid exactly when it has no flabby term](rigid-iff-no-flabby-term.md)
- [Flabby terms](flabby-terms.md)
- [The theory T₀ with the axiom l(x₁, x₂) = r(x₂, x₁)](the-theory-t0.md)
- [T₀ is rigid](rigidity-of-t0/t0-is-rigid.md)
- [The interpretation of T₀ in the theory of an instance, and special terms](interpretation-of-t0-and-special-terms.md)
- [The interpretation of T₀ in the theory of a failing instance is conservative](interpretation-of-t0-is-conservative.md)
- [The map sending each term of the theory of an instance to a special term](map-to-special-terms.md)
- [The map to special terms keeps the variables of a term and their order](map-to-special-terms-keeps-variables.md)
- [The map to special terms preserves provable equality](map-to-special-terms-preserves-provable-equality.md)

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 3, the proof of Theorem 3.1, pp. 3–4.
