# Computation and rewriting in the homogeneous monoid construction

Use the configurations modulo trailing blanks, primed-word notation, blank-trimmed words $\widehat v_i$, and rewriting notation of [one-step computation and rewriting](homogeneous-monoid-one-step-computation-and-rewriting.md). Write $\Longrightarrow_{\mathcal M}^{*}$ for the [reflexive transitive closure](../../../Logic/first-order-logic/term-rewriting/abstract-reduction-system.md) of one-step computation in $\mathcal M$ with this convention. Let $u_1q_1v_1$ and $u_2q_2v_2$ be configurations with $q_1\ne q_a$. Then $u_1q_1v_1\Longrightarrow_{\mathcal M}^{*}u_2q_2v_2$ if and only if there is a natural number $\gamma$ with $\gamma+|u_1|-|u_2|+|\widehat v_1|-|\widehat v_2|\geq0$ such that

$$
h'u_1'q_1\widehat v_1hd^\gamma
\to_{\mathcal R}^{*}
d^{\gamma+|u_1|-|u_2|+|\widehat v_1|-|\widehat v_2|}
h'u_2'q_2\widehat v_2h,
$$

with the reduction using rules from Groups I and III.

In particular, with $q_0$ and $q_a$ the initial and halting states of the construction and $\alpha,\beta\in\mathbb N$, $q_0w\Longrightarrow_{\mathcal M}^{*}b^\alpha q_awb^\beta$ if and only if there is a natural number $\gamma\geq\alpha$ such that

$$
h'q_0whd^\gamma
\to_{\mathcal R}^{*}
d^{\gamma-\alpha}h'(b')^\alpha q_awh
\to_{\mathcal R}^{*}
d^\gamma h'q_awh,
$$

with the first reduction using rules from Groups I and III and the second using rules from Groups II and III. Here $b'$ is the primed blank symbol of the [construction](cain-malheiro-rewriting-system.md), and $w$ is a word over $\Sigma$, the alphabet of nonblank tape symbols.

## Depends on

- [One-step computation and rewriting in the homogeneous monoid construction](homogeneous-monoid-one-step-computation-and-rewriting.md)
- [The Cain–Malheiro rewriting system](cain-malheiro-rewriting-system.md)
- [Abstract reduction system](../../../Logic/first-order-logic/term-rewriting/abstract-reduction-system.md)

## Proof depends on

- [One-step computation and rewriting in the homogeneous monoid construction](homogeneous-monoid-one-step-computation-and-rewriting.md)

## Sources

A. J. Cain and A. Malheiro, *Deciding conjugacy in sylvester monoids and other homogeneous monoids*, International Journal of Algebra and Computation 25, 899–915, 2015, [doi:10.1142/S0218196715500241](https://doi.org/10.1142/S0218196715500241): Section 4.2, Lemma 4.5 and equation (4.22), in [arXiv:1404.2618v2](https://arxiv.org/abs/1404.2618v2).
