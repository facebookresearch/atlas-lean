# Tangent disks and length measure on a line

Let $H=\mathbb R\times\{0\}$, and let $m$ be ordinary Lebesgue length on $\mathbb R$. On Borel subsets of the plane take the measure $\mu$ given by

$$
\mu(S)=m\bigl(\{a\in\mathbb R:(a,0)\in S\}\bigr).
$$

For every $a\in\mathbb R$ and $b>0$, take the **closed** disk with center $(a,b)$ and radius $b$. This family covers $H$, although each disk meets $H$ only at $(a,0)$. For every countable subfamily $\mathcal G$,

$$
\mu\!\left(H\cap\bigcup_{D\in\mathcal G}D\right)=0.
$$

## Depends on

- [Lebesgue measure on the real line](../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Euclidean space $\mathbb{R}^n$](../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Euclidean distance between two points of the plane](../../../Dynamics/smooth-dynamics/elliptic-billiards-and-poncelet-orbits/euclid-dist.md): a point $(t,0)$ lies in the closed disk precisely when $(t-a)^2+b^2\le b^2$, so the intersection is the single point $(a,0)$.
- [Lebesgue measure of a half-open interval](../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md): for every $\varepsilon>0$ the singleton $\{a\}$ is contained in $(a-\varepsilon,a]$, of length $\varepsilon$, so its length is zero.
- [Countable subadditivity of a measure](../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md): the union of countably many such intersections is still null.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§4.1, Example 4.3, p. 88](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=91). Definition 4.1, p. 86, specifies the book’s Radon outer measure convention; the sets used in the countable-cover calculation are Borel. Pinned Mathlib also proves [nullity of a real Lebesgue singleton](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean#L124).
