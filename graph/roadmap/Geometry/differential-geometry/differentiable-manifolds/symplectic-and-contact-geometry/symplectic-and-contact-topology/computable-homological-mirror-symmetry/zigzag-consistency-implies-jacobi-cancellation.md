# Zigzag consistency implies Jacobi cancellation

**Lemma (reported in Bocklandt, Remark 4.5).** For a zigzag-consistent dimer model $Q$, the natural map from its Jacobi algebra to its weak Jacobi algebra is injective. This injectivity is the cancellation property.

To specify the map, write paths from right to left. For each arrow $a$, write the incident positive and negative face cycles as $r_a^+a$ and $r_a^-a$, starting their traversal at $a$. The Jacobi algebra is the complex path algebra modulo the relations $r_a^+=r_a^-$. For an arrow $a$, let $t(a)$ be its tail and $h(a)$ its head, and let $1_v$ denote the trivial path at vertex $v$. The weak Jacobi algebra is the complex path algebra of the doubled quiver modulo the same face relations and the inverse relations below. The doubled quiver adds a formal arrow $a^{-1}$ for each $a$, with $t(a^{-1})=h(a)$ and $h(a^{-1})=t(a)$.

$$
aa^{-1}=1_{h(a)},\qquad a^{-1}a=1_{t(a)}.
$$

The natural map sends each original path to the same path in the weak quotient.

## Depends on

- [Zigzag consistency of a dimer model](zigzag-consistency-of-a-dimer-model.md)

## Sources

- R. Bocklandt, *Noncommutative mirror symmetry for punctured surfaces*, Trans. Amer. Math. Soc. 368 (2016), 429–469, [doi:10.1090/tran/6375](https://doi.org/10.1090/tran/6375). [arXiv:1111.3392v2](https://arxiv.org/pdf/1111.3392), §§4.1 and 4.3 for the path algebras and relations, and Remark 4.5 for cancellation.
