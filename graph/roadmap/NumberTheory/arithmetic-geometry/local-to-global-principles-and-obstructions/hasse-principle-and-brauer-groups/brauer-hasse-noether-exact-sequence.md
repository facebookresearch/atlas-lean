# Brauer–Hasse–Noether exact sequence

For every number field $K$, the local Hasse invariant maps fit into a canonical short exact sequence $0 \to \operatorname{Br}(K) \to \bigoplus_v \operatorname{Br}(K_v) \xrightarrow{\sum \operatorname{inv}_v} \mathbb{Q}/\mathbb{Z} \to 0$, encapsulating global reciprocity for central simple algebras.

**Theorem (Albert–Brauer–Hasse–Noether exact sequence).** Let $K$ be a number field and let $\Omega_K$ be the set of all places of $K$. For each place $v \in \Omega_K$, local class field theory provides a canonical injective **Hasse invariant homomorphism** $\operatorname{inv}_v \colon \operatorname{Br}(K_v) \hookrightarrow \mathbb{Q}/\mathbb{Z}$ that is:

- an isomorphism $\operatorname{Br}(K_v) \xrightarrow{\sim} \mathbb{Q}/\mathbb{Z}$ when $v$ is non-archimedean;
- an isomorphism $\operatorname{Br}(\mathbb{R}) \xrightarrow{\sim} \tfrac{1}{2}\mathbb{Z}/\mathbb{Z} \subset \mathbb{Q}/\mathbb{Z}$ when $v$ is real (sending the Hamilton quaternions to $1/2$);
- the zero map $\operatorname{Br}(\mathbb{C}) = 0 \to \mathbb{Q}/\mathbb{Z}$ when $v$ is complex.

Then restriction to completions maps $\operatorname{Br}(K)$ into the direct sum $\bigoplus_{v \in \Omega_K} \operatorname{Br}(K_v)$, and the sequence

$$
0 \longrightarrow \operatorname{Br}(K) \longrightarrow \bigoplus_{v \in \Omega_K} \operatorname{Br}(K_v) \xrightarrow{\;\sum_v \operatorname{inv}_v\;} \mathbb{Q}/\mathbb{Z} \longrightarrow 0
$$

is exact. In particular, every $\alpha \in \operatorname{Br}(K)$ satisfies the global reciprocity law $\sum_{v \in \Omega_K} \operatorname{inv}_v(\alpha_v) = 0$ in $\mathbb{Q}/\mathbb{Z}$, and $\alpha = 0$ if and only if $\alpha_v = 0$ for every $v \in \Omega_K$.

## Depends on

- [Hasse principle for H² of the multiplicative group of a number field](../../../algebraic-number-theory/adeles-class-field-theory/reciprocity-law/hasse-principle-for-h2.md)
- [Cohomological and Azumaya Brauer groups of a scheme](cohomological-brauer-group-of-a-scheme.md)

## Proof depends on

- [Hasse principle for H² of the multiplicative group of a number field](../../../algebraic-number-theory/adeles-class-field-theory/reciprocity-law/hasse-principle-for-h2.md)
- [Cohomological and Azumaya Brauer groups of a scheme](cohomological-brauer-group-of-a-scheme.md)

## Sources

- Jürgen Neukirch, Alexander Schmidt, and Kay Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren der mathematischen Wissenschaften 323, Springer, 2008, Chapter VIII, §1, Theorem 8.1.17, <https://doi.org/10.1007/978-3-540-37889-1>.
- Bjorn Poonen, *Rational Points on Varieties*, Graduate Studies in Mathematics 186, American Mathematical Society, 2017, Theorem 1.5.36(i), <https://doi.org/10.1090/gsm/186>.
