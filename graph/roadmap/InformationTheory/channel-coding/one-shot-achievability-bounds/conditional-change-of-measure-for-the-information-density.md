# Conditional change of measure for the information density

For almost every input $x$, an integral over the output law $P_Y$, restricted to where $i(x; \cdot)$ exceeds $-\infty$, equals the integral over the channel's output law $P_{Y \mid X = x}$ weighted by $\exp(-i(x; \cdot))$.

Let $\mathcal X$ and $\mathcal Y$ be measurable spaces, let $P_{Y \mid X}$ be a Markov kernel from $\mathcal X$ to $\mathcal Y$ and let $P_X$ be a probability measure on $\mathcal X$. Let $P_{X,Y}$ be the joint law on $\mathcal X \times \mathcal Y$, with $P_{X,Y}(A \times B) = \int_A P_{Y \mid X}(B \mid x) \, P_X(dx)$ for measurable $A \subseteq \mathcal X$ and $B \subseteq \mathcal Y$, let $P_Y$ be its marginal on $\mathcal Y$, and let $i$ be an [information density](information-density.md) of $P_{X,Y}$, with $\exp$ to its base $b > 1$. Let $(X, Y)$ be a random pair with law $P_{X,Y}$ and let $\bar X$ be a random element of $\mathcal X$ with law $P_X$, independent of $(X, Y)$. For a measurable function $h : \mathcal X \times \mathcal Y \to [0, +\infty]$ and $x \in \mathcal X$, write

$$\mathbb E[h(\bar X, Y) \mid \bar X = x] = \int h(x, y) \, P_Y(dy), \qquad \mathbb E[h(X, Y) \mid X = x] = \int h(x, y) \, P_{Y \mid X}(dy \mid x).$$

Then for every measurable function $g : \mathcal X \times \mathcal Y \to [0, +\infty]$ and for $P_X$-almost every $x \in \mathcal X$,

$$\mathbb E\big[g(\bar X, Y) \, 1\{i(\bar X; Y) > -\infty\} \mid \bar X = x\big] = \mathbb E\big[g(X, Y) \exp(-i(X; Y)) \mid X = x\big],$$

with $\exp(-(+\infty)) = 0$, $\exp(-(-\infty)) = +\infty$ and $0 \cdot (+\infty) = 0$.

The page assumes that $g$ is measurable.

## Remarks

The source, paraphrased: for $\bar X$ a copy of $X$ independent of $(X, Y)$ and a nonnegative function $f_+$, the identity holds for $P_X$-almost every $x$; this is part 2 of the conditioning-unconditioning trick, proved first for bounded $f_+$ by applying part 1 to $f_+(x, y) 1\{x \in S_\epsilon\}$ for the sets $S_\epsilon$ where the two sides differ by at least $\epsilon$, and then for unbounded $f_+$ by the monotone convergence theorem for conditional expectations (Proposition 18.3, (18.4), and its proof, pp. 352–353 of the copy read). The source writes both sides as conditional expectations given $\bar X = x$ and given $X = x$; the page writes them as the integrals above, and adds that $g$ is measurable.

## Depends on

- [Information density](information-density.md)

## Proof depends on

- [Change of measure for the information density](change-of-measure-for-the-information-density.md)
- [Monotone convergence theorem with suprema](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 18.1, Proposition 18.3, part 2, (18.4), and its proof, pp. 352–353.
