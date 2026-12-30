# Integrability of a bilinear convolution

Let $G$ be an additive group with a measurable structure for which addition on $G\times G$ and negation on $G$ are measurable. Let $\mu$ be an s-finite measure on $G$ (a countable sum of finite measures), invariant under each right translation $x\mapsto x+a$.

Let $E$, $E'$ and $F$ be normed spaces over a nontrivially normed field $\mathbb K$, with $F$ also a real normed space for the same norm. Fix a continuous $\mathbb K$-bilinear map $L:E\times E'\to F$. For $\mu$-integrable functions $f:G\to E$ and $g:G\to E'$, the function

$$
x\longmapsto \int_G L\bigl(f(t),g(x-t)\bigr)\,d\mu(t)
$$

is $\mu$-integrable. The integral is the Bochner integral, taken to be zero if $F$ is not complete or if the integrand at that $x$ is not integrable.

## Sources

- Mathlib, [`MeasureTheory.Integrable.integrable_convolution`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convolution.lean#L526-L528), with the convolution defined at [lines 401–403](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convolution.lean#L401-L403).
