# Flabby terms

Let $T = (L, A)$ be an [equational theory](linear-regular-equational-theories.md). A term $t(x_1, \dots, x_n)$ of $L$ is *flabby* in $T$ if it is [linear-regular](linear-regular-terms-and-equations.md) in the context $x_1, \dots, x_n$ and

$$
T \vdash t(x_1, \dots, x_n) = t(x_{\sigma(1)}, \dots, x_{\sigma(n)})
$$

for some permutation $\sigma$ in the [symmetric group](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md) $S_n$ other than the identity, where $t(x_{\sigma(1)}, \dots, x_{\sigma(n)})$ is the term obtained from $t$ by replacing every occurrence of each variable $x_i$ by $x_{\sigma(i)}$. A flabby term therefore has at least two variables.

## Remarks

The source defines: "A term $t(x_1, \dots, x_n)$ is flabby in $T$ if it is linear-regular in variables $x_1, \dots, x_n$ such that $T \vdash t(x_1, \dots, x_n) = t(x_{\sigma(1)}, \dots, x_{\sigma(n)})$ (1) for a non-identity permutation $\sigma \in S_n$." (p. 3).

## Depends on

- [Linear-regular equational theories](linear-regular-equational-theories.md)
- [Linear-regular terms and equations](linear-regular-terms-and-equations.md)
- [Symmetric group: the group of permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 3, p. 3 (flabby terms, equation (1)).
