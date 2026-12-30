# Lower semianalyticity of the integral functional of a sign-definite lower semianalytic function

Let $Z$ be a Polish space with its [Polish space](../../measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md) $\mathcal P(Z)$ of Borel [probability measures](../../../Probability/foundations/probability-measures/is-probability-measure.md), and let $f : Z \to [-\infty, \infty]$ be [lower semianalytic](../semianalytic-functions/lower-semianalytic-functions.md) with either $f \ge 0$ everywhere or $f \le 0$ everywhere. Then the functional $\theta_f : \mathcal P(Z) \to [-\infty, \infty]$ defined by

$$\theta_f(p) = \int_Z f(z)\, dp(z)$$

through the [completion](universal-sigma-algebra.md) of $p$ is lower semianalytic.

## Depends on

- [Lower semianalytic functions](../semianalytic-functions/lower-semianalytic-functions.md)
- [Universal σ-algebra and universally measurable maps](universal-sigma-algebra.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Probability measures on a Polish space form a Polish space](../../measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)
- [Analytic sets are universally measurable](analytic-sets-are-universally-measurable.md)

## Proof depends on

- [Analytic sets](analytic-set.md)
- [Analyticity of measure superlevel sets of analytic sets](analyticity-of-measure-superlevel-sets.md)
- [Closure properties of lower semianalytic functions](closure-properties-of-lower-semianalytic-functions.md)
- [Borel images and preimages of analytic sets](borel-images-and-preimages-of-analytic-sets.md)
- [Monotone convergence theorem](../../integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Product measure by horizontal sections](../../integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-horizontal.md)
- [Lebesgue measure on the real line](../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Expansion

- Prove that for $f \ge 0$ and $f_n = \min\{n, f\}$, each $f_n$ is lower semianalytic (stated without proof in Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, p. 180).
- Prove that for $f \ge 0$, the set $E_n = \{(z, b) \in Z \times \mathbb R : f_n(z) \le b \le n\} = \bigcap_{k=1}^{\infty} \bigcup_{r \in \mathbb Q} \{(z, b) \in Z \times \mathbb R : f_n(z) < r,\ r \le b + 1/k \le n + 1/k\}$ is [analytic](analytic-set.md) in $Z \times \mathbb R$ (Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, pp. 180–181, using Corollary 7.35.2 and Proposition 7.38, pp. 160–161 and 165).
- Prove that for $f \ge 0$ and [Lebesgue measure](../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md) $\mu$ on $\mathbb R$, by Fubini's theorem for the completed product measure (the set version is [Product measure by horizontal sections](../../integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-horizontal.md)), $(p \otimes \mu)(E_n) = n - \int_Z f_n\, dp$ for every $p \in \mathcal P(Z)$ (Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, p. 181).
- Prove that for $f \ge 0$ and every $c \in \mathbb R$, $\{p \in \mathcal P(Z) : \int_Z f\, dp \le c\} = \bigcap_{n=1}^{\infty} \{p \in \mathcal P(Z) : (p \otimes \mu)(E_n) \ge n - c\}$, by the [monotone convergence theorem](../../integration/monotone-convergence-theorem/monotone-convergence-integrals.md) (Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, p. 181).
- Prove that for normalized Lebesgue measure $\mu_n$ on $[0, n]$, or on $[-n, 0]$, the map $p \mapsto p \otimes \mu_n$ from $\mathcal P(Z)$ to $\mathcal P(Z \times [0, n])$, respectively $\mathcal P(Z \times [-n, 0])$, is continuous (Bertsekas and Shreve, 1978, Section 7.4, Lemma 7.12, p. 144).
- Find a source for the rescaling $(p \otimes \mu_n)(E_n) = (p \otimes \mu)(E_n)/n$ for every $p \in \mathcal P(Z)$, where $\mu_n$ is Lebesgue measure on $[0, n]$ (for $f \ge 0$), respectively on $[-n, 0]$ (for $f \le 0$), normalized to total mass $1$.
- Prove that for $f \le 0$ and $f_n = \max\{-n, f\}$, the set $E_n = \{(z, b) \in Z \times \mathbb R : f_n(z) \le b \le 0\}$ is [analytic](analytic-set.md) in $Z \times \mathbb R$ (stated without proof in Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, p. 181).
- Prove that for $f \le 0$, $(p \otimes \mu)(E_n) = -\int_Z f_n\, dp$ for every $p \in \mathcal P(Z)$ (Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, p. 181).
- Prove that for $f \le 0$ and every $c \in \mathbb R$, $\{p \in \mathcal P(Z) : \int_Z f\, dp < c\} = \bigcup_{n=1}^{\infty} \{p \in \mathcal P(Z) : (p \otimes \mu)(E_n) > -c\}$ (Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, p. 181).
- Prove that countable unions and countable intersections of analytic subsets of $\mathcal P(Z)$ are analytic (Bertsekas and Shreve, 1978, Section 7.6.1, Corollary 7.35.2, pp. 160–161).

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/SOC_1978.pdf> (PDF SHA-256 `e9b792a9e70d769073cb7ae9be5867df1ae0562c9c4fbde218e15e11977d202c`): Section 7.7, proof of Proposition 7.48 and Corollary 7.48.1, pp. 180–182. (Bertsekas and Shreve define analytic sets by Suslin schemes of closed sets, Definition 7.16, p. 160; by Proposition 7.37, p. 164, and Proposition 7.35(d), p. 160, this agrees with the linked definition.)
