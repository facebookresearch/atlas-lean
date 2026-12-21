# Log-gamma directed polymer with stationary boundary weights

A $1+1$-dimensional directed polymer on up-right lattice paths in $\mathbb{Z}_{\ge 0}^2$ whose weights are reciprocals of gamma variables, with separate gamma parameters on the two boundary axes and in the bulk.

Write $\mathbb{N} = \{1, 2, \dots\}$ and $\mathbb{Z}_+ = \{0, 1, 2, \dots\}$. For $\theta, r > 0$, the distribution $\operatorname{Gamma}(\theta, r)$ has density $\Gamma(\theta)^{-1} r^\theta x^{\theta - 1} e^{-r x}$ on $(0, \infty)$.

**Weights.** Fix parameters $0 < \theta < \mu$. The weights $\{U_{i,0}, V_{0,j}, Y_{i,j} : i, j \in \mathbb{N}\}$ are independent positive random variables with

$$
U_{i,0}^{-1} \sim \operatorname{Gamma}(\theta, 1), \qquad V_{0,j}^{-1} \sim \operatorname{Gamma}(\mu - \theta, 1), \qquad Y_{i,j}^{-1} \sim \operatorname{Gamma}(\mu, 1),
$$

and on the axes one also writes $Y_{i,0} = U_{i,0}$ and $Y_{0,j} = V_{0,j}$; the weight at the origin, where a value is needed, is $Y_{0,0} = 1$. The random environment is $\omega = (Y_{i,j} : (i, j) \in \mathbb{Z}_+^2)$.

**Partition function and polymer measure.** For $(k, \ell), (m, n) \in \mathbb{Z}_+^2$ with $k \le m$ and $\ell \le n$, let $\Pi_{(k,\ell),(m,n)}$ be the set of up-right paths $x = (x_i)_{0 \le i \le m - k + n - \ell}$ with $x_0 = (k, \ell)$, $x_{m-k+n-\ell} = (m, n)$ and each step $x_{i} - x_{i-1}$ equal to $(1, 0)$ or $(0, 1)$. The partition function of the rectangle $\{k, \dots, m\} \times \{\ell, \dots, n\}$ is

$$
Z_{(k,\ell),(m,n)} = \sum_{x \in \Pi_{(k,\ell),(m,n)}} \prod_{i=1}^{m - k + n - \ell} Y_{x_i},
$$

which leaves out the weight of the starting corner $(k, \ell)$, with $Z_{(k,\ell),(k,\ell)} = 1$. Write $Z_{m,n} = Z_{(0,0),(m,n)}$ and $\Pi_{m,n} = \Pi_{(0,0),(m,n)}$. The quenched polymer measure on $\Pi_{(k,\ell),(m,n)}$ is

$$
Q^{\omega}_{(k,\ell),(m,n)}(x) = \frac{1}{Z_{(k,\ell),(m,n)}} \prod_{i=1}^{m - k + n - \ell} Y_{x_i},
$$

with $Q^\omega_{m,n} = Q^\omega_{(0,0),(m,n)}$, and the annealed measure is its average over the environment, $P_{(k,\ell),(m,n)}(\cdot) = \mathbb{E}\, Q^{\omega}_{(k,\ell),(m,n)}(\cdot)$.

**The model with boundary** is $Z_{m,n}$ with all the weights above. **The model without boundary** uses only the bulk weights, through $Z_{(1,1),(m,n)}$; for it the assumption is only that $\{Y_{i,j} : i, j \in \mathbb{N}\}$ are i.i.d. with $Y_{i,j}^{-1} \sim \operatorname{Gamma}(\mu, 1)$ for a fixed $\mu > 0$.

The source writes the weights as $Y_{i,j} = e^{\omega(i,j)}$ in terms of the usual exponentiated site potential. It notes that its results do not change if the three gamma distributions share any other common scale parameter in place of $1$.

## Depends on

- [Inverse-gamma law](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/inv-gamma-measure.md): the weights are reciprocals of gamma variables

## Proof depends on

None.

## Background

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): the general lattice directed polymer, with exponentiated site potentials along random-walk paths

## Sources

- T. Seppäläinen, "Scaling for a one-dimensional directed polymer with boundary conditions", *The Annals of Probability* 40 (2012), 19–73, §2, (2.1), (2.2), (2.4), (2.8), (2.13), (2.14) and (2.20), with $Y_{0,0} = 1$ from p. 5 of arXiv:0911.2446v4; equation numbers as in the author's corrected version [arXiv:0911.2446v4](https://arxiv.org/abs/0911.2446v4), [doi:10.1214/10-AOP617](https://doi.org/10.1214/10-AOP617).
