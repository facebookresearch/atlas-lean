# Abel summation with a differentiable weight

Let $(c_k)_{k\in\mathbb N}$ be a sequence in a scalar field isomorphic as a normed real algebra to the reals or complexes ($\mathbb R$ or $\mathbb C$), $b\ge0$, and $f$ a function from the reals into that field, differentiable at every point of $[0,b]$, whose derivative is Lebesgue integrable there. Put $S(t)=\sum_{0\le k\le\lfloor t\rfloor}c_k$ for $t\ge0$. Then

$$\sum_{0\le k\le\lfloor b\rfloor}f(k)c_k=f(b)S(b)-\int_{(0,b]}f^{\prime}(t)S(t)\,dt.$$

## Idea

The cumulative sum is a step function. Its jump at each integer is just the coefficient one wants to weight, so integration by parts exchanges jumps of one factor for a derivative of the other.

## Statements

- [Converting a weighted sum to an integral of partial sums](converting-a-weighted-sum-to-an-integral-of-part.md) — `sum_mul_eq_sub_integral_mul`.
