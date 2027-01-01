# Functional ANOVA decomposition

Let $d \ge 1$, let $x = (x_1, \dots, x_d)$ be uniformly distributed on $[0,1]^d$, and let $f : [0,1]^d \to \mathbb{R}$ be square integrable, with mean $\mu = \int f(x)\,dx$ and variance $\sigma^2 = \int (f(x) - \mu)^2\,dx$. For $u \subseteq \{1, \dots, d\}$ write $x_u = (x_j)_{j \in u}$, $-u$ for the complement of $u$, and $dx_{-u}$ for integration over the coordinates outside $u$. Define functions $f_u$ recursively over the subsets $u$, ordered by inclusion:

$$f_\emptyset(x) = \mu, \qquad f_u(x) = \int_{[0,1]^{d - |u|}} \Bigl( f(x) - \sum_{v \subsetneq u} f_v(x) \Bigr)\, dx_{-u}.$$

When the residual on a fixed slice is not integrable, its integral in this definition is taken to be zero.

So $f_{\{j\}}(x) = \int (f(x) - \mu)\,dx_{-j}$ are the main effects, and each $f_u$ depends on $x$ only through $x_u$.

**Theorem.**

1. $f = \sum_{u \subseteq \{1, \dots, d\}} f_u$ almost everywhere.
2. For $u \ne \emptyset$ and $j \in u$, $\int_0^1 f_u(x)\,dx_j = 0$ for almost every value of the other coordinates.
3. Each $f_u$ is square integrable, and $\int f_u(x) f_v(x)\,dx = 0$ for $u \ne v$.
4. With $\sigma_u^2 = \int f_u(x)^2\,dx$ for $u \ne \emptyset$,

    $$\sigma^2 = \sum_{\emptyset \ne u \subseteq \{1, \dots, d\}} \sigma_u^2.$$

5. The *additive part* $f_{\mathrm{add}} = \mu + \sum_{j=1}^d f_{\{j\}}$ is the best additive approximation of $f$ in $L^2$: for every square-integrable $g(x) = g_0 + \sum_{j=1}^d g_j(x_j)$, $\int (g - f)^2 \ge \int (f_{\mathrm{add}} - f)^2$.

The decomposition apportions the variance of $f(x)$ among the $2^d - 1$ nonempty sets of input variables, $\sigma_u^2$ being the part due to the interaction of exactly the variables in $u$. Independence of the coordinates is essential. It underlies variance-based global sensitivity analysis ([Sobol' indices](pick-freeze-identity-for-sobol-indices.md)), the analysis of [Latin hypercube sampling](../../ComputerScience/randomized-algorithms/monte-carlo-estimation/asymptotic-variance-of-latin-hypercube-sampling.md), and the notion of effective dimension in quasi-Monte Carlo integration. The same decomposition holds for independent inputs with any distributions in place of the uniform ones.

**Proof.** Item 1 is the definition of $f_{\{1, \dots, d\}}$, which integrates over no coordinates. Item 2 follows by induction on $|u|$, integrating the defining formula in $x_j$ and using it for the subsets of $u$. For item 3, if $u \ne v$ pick $j$ in one set and not the other, say $j \in u \setminus v$; then $f_v$ does not depend on $x_j$, and integrating $f_u f_v$ first in $x_j$ gives $0$ by item 2 and Fubini's theorem, which applies because $f_u f_v$ is integrable by the Cauchy–Schwarz inequality. Item 4 expands $\int (f - \mu)^2 = \int (\sum_{u \ne \emptyset} f_u)^2$ and uses item 3. Item 5 follows because $g - f_{\mathrm{add}}$ is additive and so orthogonal to $f - f_{\mathrm{add}} = \sum_{|u| \ge 2} f_u$.

## Expansion

Statement prerequisites:

Its statement uses only the notions recalled above.

Proof prerequisites:

- [Iterated integrals](../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for integrating out one coordinate first.
- [Cauchy–Schwarz inequality](../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), applied in $L^2([0,1]^d)$.

## Related topics

- [Efron–Stein inequality](../concentration-inequalities/efron-stein-inequality/README.md), whose proof uses the same orthogonal decomposition of a function of independent variables.

## Sources

- A. B. Owen, Variance components and generalized Sobol' indices, *SIAM/ASA Journal on Uncertainty Quantification* 1 (2013), 19–41, author version <https://arxiv.org/abs/1205.1774v1>: §2 (Background and notation), the recursive definition of the effects $f_u$, their zero integrals in each participating coordinate, orthogonality and variance decomposition, including the extension to tensor-product domains.
- M. Stein, Large sample properties of simulations using Latin hypercube sampling, *Technometrics* 29 (1987), 143–151, <https://www.stat.cmu.edu/technometrics/80-89/VOL-29-02/v2902143.pdf>: the additive part $h_a = \sum_k g_k - (K - 1) Eh$, equation (5), and its best-additive-fit property for independent inputs (p. 145), proved in Appendix B (p. 151).
