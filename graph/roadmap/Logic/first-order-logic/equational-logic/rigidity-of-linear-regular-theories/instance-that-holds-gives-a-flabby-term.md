# If an instance of the word problem holds, its theory is not rigid

Let $T$ be the [theory of an instance](theory-of-a-word-problem-instance.md) of the word problem for monoids, with words $u$ and $v$. If the instance holds, that is, $u$ and $v$ are equivalent under the Thue system of its pairs, then the term $m(u(\alpha(x_1)), x_2)$ is [flabby](flabby-terms.md) in $T$:

$$
T \vdash m(u(\alpha(x_1)), x_2) = m(u(\alpha(x_2)), x_1),
$$

and $T$ is not [rigid](rigid-equational-theories.md).

## Remarks

The source states: "Lemma 3.4. If (2) holds then $T$ is not rigid." (p. 4), with the proof "Let $t(x_1, x_2) = m(u\alpha(x_1), x_2)$. Then, using (6), (2), and 7, we have in $T$ $t(x_1, x_2) = m(u\alpha(x_1), x_2) = m(v\alpha(x_2), x_1) = m(u\alpha(x_2), x_1) = t(x_2, x_1)$ i.e. $t$ is flabby in $T$, and $T$ is not rigid." (p. 5).

## Depends on

- [The equational theory of an instance of the word problem for monoids](theory-of-a-word-problem-instance.md)
- [Flabby terms](flabby-terms.md)
- [Rigid equational theories](rigid-equational-theories.md)

## Proof depends on

- [Unary terms are provably equal in the theory of an instance exactly when their words are Thue equivalent](unary-terms-and-thue-equivalence.md)

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 3, Lemma 3.4, p. 4, with its proof, p. 5.
