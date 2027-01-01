# Invariance of the Bochner integral under left translation

Let $G$ be a group with a σ-algebra for which the maps $x \mapsto gx$ and $x \mapsto xg$
are measurable for each $g \in G$. Let $\mu$ be a measure on $G$ whose pushforward by
each left translation $x \mapsto gx$ is $\mu$ itself.

For any real normed vector space $E$, any function $f \colon G \to E$ and any $g \in G$,

$$
\int_G f(gx)\,d\mu(x) = \int_G f(x)\,d\mu(x).
$$

The Bochner integral here is defined to be zero if $E$ is incomplete or the integrand
is not integrable.

## Sources

- Mathlib, [`MeasureTheory.integral_mul_left_eq_self`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/Integral.lean#L92-L95).
