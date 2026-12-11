# Uniform convergence off a single null set from essential-supremum convergence

Let $A\subseteq\mathbb R^n$ be measurable for an outer measure $\mu$. Take measurable representatives $f_1,f_2,\ldots,f$ of elements of $L^\infty(A,\mu)$. If $\|f_k-f\|_{L^\infty(A,\mu)}\to0$, there exists **one** $\mu$-null set $N\subseteq A$ such that $f_k\to f$ uniformly on $A\setminus N$: for every $\varepsilon>0$ there is $k_0$ such that

$$
|f_k(x)-f(x)|<\varepsilon\quad\text{for all }k\ge k_0\text{ and all }x\in A\setminus N.
$$

In particular the full sequence converges pointwise almost everywhere on $A$.

## Depends on

- [Essential supremum of a function](../ess-sup.md)
- [The space $L^p$ of a measure](../../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Measurable function](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Countable subadditivity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Expansion

Attach the almost-everywhere bound by the essential norm of each difference, as used in Kinnunen, Lemma 1.44 and Remark 1.52, pp. 22–23 and 26.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§1.5, Remark 1.52, p. 26](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=29); [proof of Theorem 1.51, pp. 25–26](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=28) (common exceptional set) and [Lemma 1.44, pp. 22–23](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=25) (almost-everywhere bound).
