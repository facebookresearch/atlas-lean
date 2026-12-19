# Semidirect products of finite-rank free abelian groups by finite-rank free groups are Cayley automatic

**Theorem (Miasnikov and Šunić, Theorem 6, derived from Kharlampovich–Khoussainov–Miasnikov).** Let $\mathbb{Z}^d$ be free abelian of finite rank $d$, let $F_n$ be free of finite rank $n$, and let $\tau:F_n\to\mathrm{GL}_d(\mathbb{Z})$ describe any action of $F_n$ by automorphisms of $\mathbb{Z}^d$. Then $\mathbb{Z}^d\rtimes_\tau F_n$ is Cayley automatic: its elements admit unique names in a regular language, and right multiplication by each generator of a finite generating set is recognized by a synchronous finite automaton on pairs of names.

## Depends on

- [Group](../../../group-basics/group.md)

## Proof depends on

- [Semidirect products with automatic generator actions are Cayley automatic](automatic-semidir-product-closure.md)

## Expansion

Both factors are automatic and hence Cayley automatic. In §2, the authors explain that the argument for automaticity of an automorphism of $\mathbb{Z}^2$ extends to multiplication by a fixed matrix in $\mathrm{GL}_d(\mathbb{Z})$. Thus the matrices assigned to the free generators meet the automatic-action hypothesis of the semidirect-product theorem.

## Sources

- A. Miasnikov and Z. Šunić, “Cayley graph automatic groups are not necessarily Cayley graph biautomatic”, LATA 2012, Lecture Notes in Computer Science 7183 (2012), 401–407, https://doi.org/10.1007/978-3-642-28332-1_34. Read in [arXiv:1108.2759v1](https://arxiv.org/pdf/1108.2759v1), §1, p. 2 (Theorem 6), and §2, p. 4 (derivation following Theorem 10, citing the argument of Proposition 10.5 of Kharlampovich–Khoussainov–Miasnikov).
