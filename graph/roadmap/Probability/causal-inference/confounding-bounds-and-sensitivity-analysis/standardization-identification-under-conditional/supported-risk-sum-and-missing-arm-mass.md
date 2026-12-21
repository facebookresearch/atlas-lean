# Supported risk sum and missing arm mass

A finite observed table gives two numbers for each assignment: the contribution to its standardized risk from strata where it occurs, and the population mass of the strata where it never occurs. The second number is not a risk estimate.

Let $S$ be a finite set of pre-treatment strata. The input is a joint probability mass table $p_{xty}$ for $x\in S$ and $t,y\in\{0,1\}$: its entries are nonnegative reals summing to one. Put $a_{xt}=p_{xt0}+p_{xt1}$ and $w_x=a_{x0}+a_{x1}$. For each arm $t$, define the **supported risk sum** $K_t$ and **missing arm mass** $M_t$ by

$$
K_t=\sum_{x:\,a_{xt}>0}w_x\frac{p_{xt1}}{a_{xt}},\qquad M_t=\sum_{x:\,a_{xt}=0}w_x.
$$

These are functions of the observed law alone. In particular $K_t$ is *not* divided by $1-M_t$: the target population has not been restricted to the supported strata.

## Expansion

Statement prerequisites:

- [Marginal of the first coordinate of a finite joint law](../../../distributions/discrete/marginals-of-a-finite-joint-probability-mass-fun/to-real-map-fst-apply.md)

## Sources

- S. Khan, M. Saveski and J. Ugander, [*Off-policy Evaluation Beyond Overlap*](https://proceedings.mlr.press/v235/khan24b.html), ICML 2024, §§3–4, equation (1) and the “Boundedness assumptions” paragraph containing equation (2). Specialize their action-specific overlap split to an intervention assigning a fixed arm to everyone, binary response, and finitely many covariate values. The weight of the unsupported part is then $M_t$.
- P. Ding, *A First Course in Causal Inference*, Chapman & Hall/CRC Texts in Statistical Science, CRC Press, 2024, <https://doi.org/10.1201/9781003484080>; [public lecture notes, arXiv:2305.18793v1](https://arxiv.org/pdf/2305.18793v1), Chapter 10, Theorem 10.1 and the discrete-covariate formulas immediately following it, for the common population weights under overlap.
