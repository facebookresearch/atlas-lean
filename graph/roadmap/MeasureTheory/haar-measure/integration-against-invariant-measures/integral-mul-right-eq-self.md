# Invariance of the Bochner integral under right multiplication

Let $G$ be a group with a σ-algebra for which every left multiplication $x \mapsto cx$ and every right multiplication $x \mapsto xc$ is measurable. Let $\mu$ be a measure on $G$ whose image under every right multiplication $x \mapsto xc$ is $\mu$, and let $E$ be a real normed vector space. Then for every function $f \colon G \to E$ and every $g \in G$,

$$\int f(xg) \, d\mu(x) = \int f(x) \, d\mu(x),$$

where both sides are Bochner integrals, which are $0$ unless $E$ is complete and the function integrated is integrable.

## Sources

- Mathlib, [`MeasureTheory.integral_mul_right_eq_self`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/Integral.lean#L102 "MeasureTheory.integral_mul_right_eq_self").
