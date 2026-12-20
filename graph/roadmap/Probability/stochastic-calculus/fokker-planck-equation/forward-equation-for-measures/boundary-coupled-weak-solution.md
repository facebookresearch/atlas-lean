# Boundary-coupled weak solution of a degenerate forward equation on the unit interval

Let $F, G \colon [0, 1] \to \mathbb{R}$ be infinitely differentiable functions such that $F$ has simple zeros at $0$ and at $1$, $F(x) > 0$ for $0 < x < 1$, and $G(0) = G(1) = 0$. By Hadamard's lemma, $F(x) = x(1 - x)\Psi(x)$ and $G(x) = x(1 - x)\Pi(x)$ with $\Psi$ and $\Pi$ infinitely differentiable on $[0, 1]$ and $\Psi(x) > 0$ for $x \in [0, 1]$; write $\Xi = \Pi / \Psi$. Let $BM([0, 1])$ be the space of [real Radon measures](../../../../MeasureTheory/signed-vector-measures/regular-signed-measure-subspace-and-continuous-i/regular-signed-measure.md) on $[0, 1]$, the real-valued signed Borel measures with regular total variation, and $BM_+([0, 1])$ the set of [positive Radon measures](../../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md) on the interval $[0, 1]$, the finite regular Borel measures. Let $p^0 \in BM([0, 1])$; the page assumes that $p^0 \in BM_+([0, 1])$, as the source's Theorems 1.2 and 4.3 do. The test functions are the space $\mathcal T = C_c^\infty([0, \infty) \times [0, 1])$ of infinitely differentiable functions on $[0, \infty) \times [0, 1]$ with compact support; they need not vanish at $t = 0$, at $x = 0$ or at $x = 1$.

A *boundary-coupled weak solution* of the forward equation

$$\partial_t p(t, x) = \partial_x^2\bigl(F(x)\, p(t, x)\bigr) - \partial_x\bigl(G(x)\, p(t, x)\bigr), \quad 0 < x < 1,\ t > 0, \qquad p(0, \cdot) = p^0,$$

is an element $p$ of $L^\infty([0, \infty); BM([0, 1]))$ such that for every $\varphi \in \mathcal T$

$$-\int_0^\infty \int_{[0, 1]} \partial_t \varphi(t, x) \, p(t)(dx) \, dt = \int_0^\infty \int_{[0, 1]} x(1 - x)\Psi(x) \bigl[\partial_x^2 \varphi(t, x) + \Xi(x)\, \partial_x \varphi(t, x)\bigr] \, p(t)(dx) \, dt + \int_{[0, 1]} \varphi(0, x) \, p^0(dx),$$

where $dt$ is [Lebesgue measure](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md) on $[0, \infty)$. Here an element of $L^\infty([0, \infty); BM([0, 1]))$ is a family $(p(t))_{t \ge 0}$ of real Radon measures on $[0, 1]$ for which $t \mapsto \int_{[0, 1]} \psi \, dp(t)$ is Lebesgue measurable for every continuous $\psi \colon [0, 1] \to \mathbb{R}$ and the total variations $|p(t)|([0, 1])$ are essentially bounded in $t$, two families that agree for almost every $t$ being the same element.

## Depends on

- [Real-valued signed measure with regular total variation](../../../../MeasureTheory/signed-vector-measures/regular-signed-measure-subspace-and-continuous-i/regular-signed-measure.md)
- [Regular measure](../../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None.

## Sources

- F. A. C. C. Chalub and M. O. Souza, "A non-standard evolution problem arising in population genetics", *Communications in Mathematical Sciences* 7 (2009), no. 2, 489–502, <https://doi.org/10.4310/CMS.2009.v7.n2.a11>, read in the publisher's copy: Section 1, (1.1), p. 490, and Theorem 1.2 and the text before it, p. 491; Section 2, p. 492; Section 3, Definition 3.1 and Remark 3.2, p. 494; Section 4, Theorem 4.3, p. 496.
