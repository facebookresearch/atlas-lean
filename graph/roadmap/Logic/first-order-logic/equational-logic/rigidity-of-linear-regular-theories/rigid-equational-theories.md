# Rigid equational theories

Let $T = (L, A)$ be an [equational theory](linear-regular-equational-theories.md). For a term in context $t : \vec x_n$ and a permutation $\sigma$ in the [symmetric group](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md) $S_n$ of $\{1, \dots, n\}$, let $\sigma \cdot t : \vec x_n$ be the term obtained from $t$ by replacing every occurrence of each variable $x_i$ by $x_{\sigma(i)}$. The theory $T$ is *rigid* if it is a [linear-regular theory](linear-regular-equational-theories.md) and, for every $n \in \omega$, every [linear-regular](linear-regular-terms-and-equations.md) term in context $t : \vec x_n$ and every $\sigma \in S_n$,

$$
A \vdash t = \sigma \cdot t : \vec x_n
$$

implies that $\sigma$ is the identity permutation. For $n \le 1$ the group $S_n$ has only the identity, so the condition concerns only terms in contexts of at least two variables.

## Remarks

The source defines: "A simple $\phi$-substitution of a term in context $t : \vec x_n$ along a function $\phi : (n] \to (k]$ is a term in context denoted $\phi \cdot t : \vec x_k$ such that every occurrence of the variable $x_i$ is replaced by the occurrence of $x_{\phi(i)}$." and "A theory $T = (L, A)$ is a rigid theory iff it is linear-regular and for any linear-regular term in context $t : \vec x_n$ whenever $A \vdash t = \sigma \cdot t : \vec x_n$ then $\sigma$ is the identity permutation. $\tau \cdot t$ is the simple $\sigma$-substitution of a term in context $t : \vec x_n$ along a permutation $\sigma \in S_n$." (p. 2). The page reads the source's "$\tau \cdot t$" as $\sigma \cdot t$. The source's introduction states the condition for "any term $t(x_1, \dots, x_n)$ and permutation $\sigma \in S_n$" (p. 1); the page follows the definition of Section 2, which quantifies over linear-regular terms.

The source's claims beyond the statement above. "In [SZ] it was shown that the category of polynomial monads is equivalent to the category of rigid equational theories, solving a problem stated in [CJ2]." and "For example, the theories of monoids and monoids with anti-involution are rigid but the theory of commutative monoids is not as it contains the axiom $m(x_1, x_2) = m(x_2, x_1)$." (p. 1), and "The definitions of both linear-regular and rigid theories are such to make sure that if a theory is isomorphic to a linear-regular (rigid) theory then it is also linear-regular (rigid)." (p. 2). The first claim is the result of the source's reference [SZ]; the source proves none of the others beyond naming the axiom of commutative monoids.

## Depends on

- [Linear-regular equational theories](linear-regular-equational-theories.md)
- [Linear-regular terms and equations](linear-regular-terms-and-equations.md)
- [Symmetric group: the group of permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 1, p. 1 (polynomial monads and examples), and Section 2, p. 2 (simple substitutions and rigid theories).
