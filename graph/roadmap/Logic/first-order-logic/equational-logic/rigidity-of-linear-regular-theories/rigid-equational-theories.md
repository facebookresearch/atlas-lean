# Rigid equational theories

Let $T = (L, A)$ be an [equational theory](linear-regular-equational-theories.md). For a term in context $t : \vec x_n$ and a permutation $\sigma$ in the [symmetric group](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md) $S_n$ of $\{1, \dots, n\}$, let $\sigma \cdot t : \vec x_n$ be the term obtained from $t$ by replacing every occurrence of each variable $x_i$ by $x_{\sigma(i)}$. The theory $T$ is *rigid* if it is a [linear-regular theory](linear-regular-equational-theories.md) and, for every $n \in \omega$, every [linear-regular](linear-regular-terms-and-equations.md) term in context $t : \vec x_n$ and every $\sigma \in S_n$,

$$
A \vdash t = \sigma \cdot t : \vec x_n
$$

implies that $\sigma$ is the identity permutation. For $n \le 1$ the group $S_n$ has only the identity, so the condition concerns only terms in contexts of at least two variables.

## Remarks

The source's claims beyond the statement above. The source's definition writes $\tau \cdot t$ where it means the simple substitution $\sigma \cdot t$ of $t$ along $\sigma$ (p. 2); the page writes $\sigma \cdot t$. The introduction of the source states the rigidity condition for all terms (p. 1); the page follows the definition of Section 2, which quantifies over linear-regular terms. The source recalls that [SZ] shows that polynomial monads and rigid equational theories form equivalent categories, which answers a question raised in [CJ2] (p. 1). It gives the theories of monoids and of monoids with an anti-involution as rigid, and the theory of commutative monoids as not rigid because of its axiom $m(x_1, x_2) = m(x_2, x_1)$ (p. 1). It also asserts that both definitions are chosen so that a theory isomorphic to a linear-regular theory, or to a rigid one, is itself linear-regular, or rigid (p. 2). The first claim is the result of the source's reference [SZ]; the source proves none of the others beyond naming the axiom of commutative monoids.

## Depends on

- [Linear-regular equational theories](linear-regular-equational-theories.md)
- [Linear-regular terms and equations](linear-regular-terms-and-equations.md)
- [Symmetric group: the group of permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 1, p. 1 (polynomial monads and examples), and Section 2, p. 2 (simple substitutions and rigid theories).
