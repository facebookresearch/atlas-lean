# Lower semianalyticity of the integral functional on probability measures

Let $Z$ be a Polish space with its [Polish space](../../measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md) $\mathcal P(Z)$ of Borel [probability measures](../../../Probability/foundations/probability-measures/is-probability-measure.md), and let $f : Z \to [-\infty, \infty]$ be [lower semianalytic](semianalytic-functions.md) with either $f \ge 0$ everywhere or $f \le 0$ everywhere. Then the functional $\theta_f : \mathcal P(Z) \to [-\infty, \infty]$ defined by

$$\theta_f(p) = \int_Z f(z)\, dp(z)$$

through the [completion](universal-sigma-algebra.md) of $p$ is lower semianalytic.

## Depends on

- [Lower and upper semianalytic functions](semianalytic-functions.md)
- [Universal σ-algebra and universally measurable maps](universal-sigma-algebra.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Probability measures on a Polish space form a Polish space](../../measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)

## Proof depends on

- [Analytic sets](analytic-set.md)
- [Analytic sets are universally measurable](analytic-sets-are-universally-measurable.md)
- [Analyticity of measure superlevel sets of analytic sets](analyticity-of-measure-superlevel-sets.md)
- [Closure properties of lower semianalytic functions](closure-properties-of-lower-semianalytic-functions.md)
- [Borel images and preimages of analytic sets](borel-images-and-preimages-of-analytic-sets.md)
- [Monotone convergence theorem](../../integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Product measure by horizontal sections](../../integration/iterated-integrals/product-measure-horizontal.md)
- [Lebesgue measure on the real line](../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Expansion

- Prove that for $f \ge 0$ and $f_n = \min\{n, f\}$, each $f_n$ is lower semianalytic (Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, p. 180).
- Prove that for $f \ge 0$, the set $E_n = \{(z, b) \in Z \times \mathbb R : f_n(z) \le b \le n\} = \bigcap_{k=1}^{\infty} \bigcup_{r \in \mathbb Q} \{(z, b) \in Z \times \mathbb R : f_n(z) < r,\ r \le b + 1/k \le n + 1/k\}$ is analytic in $Z \times \mathbb R$ (Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, pp. 180–181).
- Prove that for $f \ge 0$ and Lebesgue measure $\mu$ on $\mathbb R$, $(p \otimes \mu)(E_n) = n - \int_Z f_n\, dp$ for every $p \in \mathcal P(Z)$ (Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, p. 181).
- Prove that for $f \ge 0$ and every $c \in \mathbb R$, $\{p \in \mathcal P(Z) : \int_Z f\, dp \le c\} = \bigcap_{n=1}^{\infty} \{p \in \mathcal P(Z) : (p \otimes \mu)(E_n) \ge n - c\}$ (Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, p. 181).
- Prove that for each $n$, $\{p : (p \otimes \mu)(E_n) \ge n - c\} = \{p : (p \otimes \mu_n)(E_n) \ge 1 - c/n\}$, where $\mu_n$ is Lebesgue measure on $[0, n]$ normalized to total mass $1$ (not covered in Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, p. 181).
- Prove that for normalized Lebesgue measure $\mu_n$ on $[0, n]$, the map $p \mapsto p \otimes \mu_n$ from $\mathcal P(Z)$ to $\mathcal P(Z \times [0, n])$ is continuous (Bertsekas and Shreve, 1978, Section 7.4, Lemma 7.12, p. 144).
- Prove that for $f \le 0$ and $f_n = \max\{-n, f\}$, the set $E_n = \{(z, b) \in Z \times \mathbb R : f_n(z) \le b \le 0\}$ is analytic in $Z \times \mathbb R$ (Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, p. 181).
- Prove that for $f \le 0$, $(p \otimes \mu)(E_n) = -\int_Z f_n\, dp$ for every $p \in \mathcal P(Z)$ (Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, p. 181).
- Prove that for $f \le 0$ and every $c \in \mathbb R$, $\{p \in \mathcal P(Z) : \int_Z f\, dp < c\} = \bigcup_{n=1}^{\infty} \{p \in \mathcal P(Z) : (p \otimes \mu)(E_n) > -c\}$ (Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, p. 181).
- Prove that for $f \le 0$ and each $n$, $\{p : (p \otimes \mu)(E_n) > -c\} = \{p : (p \otimes \mu_n)(E_n) > -c/n\}$, where $\mu_n$ is Lebesgue measure on $[-n, 0]$ normalized to total mass $1$ (not covered in Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, p. 181).

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.7, proof of Proposition 7.48 and Corollary 7.48.1, pp. 180–182.
