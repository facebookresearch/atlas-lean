# Mass and concentration of dilated integrable kernels

Let $K\in L^1(\mathbb R^n)$ be real-valued. For $t>0$ set $K_t(y)=t^{-n}K(y/t)$. Every scale has the same signed integral:

$$
\int_{\mathbb R^n}K_t(y)\,dy=\int_{\mathbb R^n}K(y)\,dy.
$$

For each fixed $r>0$, the absolute mass outside the open ball $B(0,r)$ satisfies

$$
\lim_{t\downarrow0}\int_{\mathbb R^n\setminus B(0,r)}|K_t(y)|\,dy=0.
$$

## Depends on

- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Mollifier Rescaled](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/mollifier-rescaled.md)
- [Bochner integral](../../nonnegative-lebesgue-integral/lebesgue-integral/integral.md): for real-valued integrable functions this is the signed Lebesgue integral.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): use the dilation $y=tz$ on the whole space and on the complement of a ball.
- [Dominated convergence theorem along a countably generated filter](../../convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the tail after substitution is dominated by $|K|$ and tends pointwise to zero.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§3.2, Definition 3.8, p. 63](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=66), and [Lemma 3.11(1)–(2), p. 65](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=68).
