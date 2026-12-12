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
- [Carathéodory measurable set](../../../measures/carath-odory-measurability-for-outer-measures/carath-odory-measurable-sets/is-caratheodory.md): integrate on the measurable sets for the given outer measure, restricted to $A$.

## Proof depends on

- [Countable subadditivity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md): for each $k,m\ge1$, remove the null set where $|f_k-f|>\|f_k-f\|_\infty+1/m$. Their countable union is null. Off it every difference is bounded by its essential norm, simultaneously for all $k$, so norm convergence gives uniform convergence there.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§1.5, Remark 1.52, p. 26](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=29); [proof of Theorem 1.51, pp. 25–26](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=28) (common exceptional set) and [Lemma 1.44, pp. 22–23](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=25) (almost-everywhere bound).
