# Maskin's theorem on utilitarianism

With at least three individuals and cardinal fully comparable utilities, a continuous, anonymous, strongly Paretian and separable social welfare ordering must rank utility vectors by their sums.

**Setting.** Let $n\ge 3$ and let $R$ be a complete preorder on $\mathbb{R}^n$ (a welfarist social welfare ordering) satisfying:

- Strong Pareto and anonymity.
- Continuity: for every $u$, the sets $\{v: v\,R\,u\}$ and $\{v: u\,R\,v\}$ are closed.
- Separability: the ranking of two vectors that agree on a set $S$ of individuals does not depend on the common values on $S$.
- Cardinal full comparability: $u\,R\,v\iff (a+bu)\,R\,(a+bv)$ for all $a\in\mathbb{R}$, $b>0$.

**Theorem (Maskin 1978).** Under these axioms,

$$
u\,R\,v\iff \sum_{i=1}^n u_i\ \ge\ \sum_{i=1}^n v_i .
$$

**Conventions.** The bound $n\ge 3$ is needed: for $n=2$, the ordering represented by $W(u)=\tfrac{u_1+u_2}{2}-c\,|u_1-u_2|$ with $0<c<\tfrac12$ satisfies all axioms but is not utilitarian. Dropping continuity allows leximin and leximax.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Use full comparability and continuity to represent $R$ by $W(u)=\bar u+g(u-\bar u\mathbf{1})$ with $g$ homogeneous of degree one.
- Use separability with $n\ge 3$ to show that $R$ admits an additively separable representation $\sum_i h(u_i)$.
- Combine both forms: additivity plus invariance under common affine maps forces $h$ affine, so $R$ is utilitarian.

## Sources

- Maskin, E. (1978). [A Theorem on Utilitarianism](https://doi.org/10.2307/2297086). The Review of Economic Studies 45, 93-96.
