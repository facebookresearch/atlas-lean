# Composite log-likelihood

Let $\Theta \subseteq \mathbb{R}^p$ be a set of parameters and $\mu$ a [measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md) on $\mathbb{R}^m$, and for $\theta \in \Theta$ let $f(\cdot; \theta)$ be the [probability density function](../../distributions/distribution-functions/probability-density-functions/pdf.md), with respect to $\mu$, of a random vector $Y$ in $\mathbb{R}^m$ when the parameter is $\theta$. For $k = 1, \dots, K$ let $t_k : \mathbb{R}^m \to \mathbb{R}^{a_k}$ be a [measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) map and $\nu_k$ a measure on $\mathbb{R}^{a_k}$; each component $k$ is either marginal or conditional. The *component likelihood* $L_k(\theta; y)$ at $y \in \mathbb{R}^m$ is:

- for a marginal component, the density of $t_k(Y)$ with respect to $\nu_k$ at the point $t_k(y)$, when $Y$ has density $f(\cdot; \theta)$;
- for a conditional component, given also a measurable map $s_k : \mathbb{R}^m \to \mathbb{R}^{b_k}$ and measures $\rho_k$ on $\mathbb{R}^{b_k}$ and $\lambda_k$ on $\mathbb{R}^{a_k} \times \mathbb{R}^{b_k}$ with $\lambda_k(A \times B) = \nu_k(A)\, \rho_k(B)$ for all measurable $A \subseteq \mathbb{R}^{a_k}$ and $B \subseteq \mathbb{R}^{b_k}$, the conditional density of $t_k(Y)$ given $s_k(Y) = s_k(y)$ at the point $t_k(y)$,

    $$L_k(\theta; y) = \frac{g_k\bigl(t_k(y), s_k(y); \theta\bigr)}{h_k\bigl(s_k(y); \theta\bigr)},$$

    where $g_k(\cdot\,; \theta)$ is the density of the pair $\bigl(t_k(Y), s_k(Y)\bigr)$ with respect to $\lambda_k$ and $h_k(\cdot\,; \theta)$ the density of $s_k(Y)$ with respect to $\rho_k$, when $Y$ has density $f(\cdot; \theta)$.

The page assumes that each of these densities is positive and finite at the points above, for every $\theta$ and $y$, so that every $L_k(\theta; y)$ is a positive real number, and that $L_k(\theta; y)$ is this density itself, not its product with a positive factor that depends on $y$ alone. For weights $w_1, \dots, w_K \ge 0$, the *composite likelihood* multiplies the component likelihoods raised to these powers,

$$L_C(\theta; y) = \prod_{k=1}^{K} L_k(\theta; y)^{w_k},$$

and the *composite log-likelihood* is its logarithm

$$c\ell(\theta; y) = \sum_{k=1}^{K} w_k\, \ell_k(\theta; y), \qquad \ell_k(\theta; y) = \log L_k(\theta; y).$$

For $n$ independent observations $y_1, \dots, y_n$, each with density $f(\cdot; \theta)$, and $y = (y_1, \dots, y_n)$, the composite likelihood and the composite log-likelihood of the sample are

$$L_C(\theta; y) = \prod_{i=1}^{n} L_C(\theta; y_i), \qquad c\ell(\theta; y) = \sum_{i=1}^{n} c\ell(\theta; y_i).$$

## Depends on

- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Probability density function of a random variable](../../distributions/distribution-functions/probability-density-functions/pdf.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Sources

- C. Varin, N. Reid and D. Firth, *An overview of composite likelihood methods*, Statistica Sinica 21 (2011), 5–42, <https://www3.stat.sinica.edu.tw/sstest/oldpdf/A21n11.pdf>: Section 2.1, pp. 6–7, the composite likelihood as a product, with nonnegative weights, of the likelihoods of marginal or conditional components, and its examples, which are conditional densities of a component given its neighbours, given its sum with another component (2.1), given another component or given all the other components, and marginal densities of a component, of a pair of components (2.2) and of the difference of two components (2.3); Section 2.2, p. 8, the composite log-likelihood; Section 2.3, p. 9, the composite likelihood of an i.i.d. sample of size $n$; Section 4.1, p. 21, and Section 6.2, p. 34, pairwise likelihoods of binary data, built from the joint probabilities of pairs.
