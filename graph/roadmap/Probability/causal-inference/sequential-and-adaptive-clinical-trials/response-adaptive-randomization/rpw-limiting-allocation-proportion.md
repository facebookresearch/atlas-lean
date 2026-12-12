# Limiting allocation proportion of randomized play-the-winner

Whenever both treatments have strictly positive failure probabilities, the fraction of patients assigned to arm $A$ under the randomized play-the-winner urn converges almost surely to $q_B / (q_A + q_B)$, strictly favoring the more effective treatment.

**Theorem (Wei–Durham limiting allocation).** Consider the [randomized play-the-winner urn model](randomized-play-the-winner-urn-model.md) with $u_A, u_B, \beta > 0$ and failure probabilities $q_A = 1 - p_A > 0$, $q_B = 1 - p_B > 0$. Let $N_A(n) = \sum_{i=1}^n \mathbf{1}_{\{T_i = A\}}$ be the number of allocations to arm $A$ among the first $n$ subjects. Then as $n \to \infty$,

$$\frac{N_A(n)}{n} \xrightarrow{\text{a.s.}} \rho_{\mathrm{RPW}} := \frac{q_B}{q_A + q_B}, \qquad \frac{U_A(n)}{U_A(n) + U_B(n)} \xrightarrow{\text{a.s.}} \frac{q_B}{q_A + q_B}.$$

In particular, $\rho_{\mathrm{RPW}} > 1/2$ if and only if $p_A > p_B$.

## Expansion

This strong law for the generalized Friedman's urn requires breaking down into three probabilistic prerequisites: (1) construction of the $2 \times 2$ mean replacement matrix $H = \beta \begin{pmatrix} p_A & q_A \\ q_B & p_B \end{pmatrix}$ and verification that $q_A, q_B > 0$ makes $H$ irreducible with simple dominant Perron–Frobenius eigenvalue $\beta$ and normalized left eigenvector $(q_B / (q_A + q_B),\, q_A / (q_A + q_B))$; (2) Athreya–Karlin / stochastic-approximation almost-sure convergence of the urn composition $U_A(n) / (U_A(n) + U_B(n))$ to the dominant left eigenvector; and (3) martingale strong law of large numbers for $N_A(n) - \sum_{i=0}^{n-1} U_A(i) / (U_A(i) + U_B(i))$ proving $N_A(n)/n$ shares the exact same almost-sure limit.

## Depends on

- [Randomized play-the-winner urn model](randomized-play-the-winner-urn-model.md)

## Proof depends on

- [Randomized play-the-winner urn model](randomized-play-the-winner-urn-model.md)

## Sources

- L. J. Wei and S. Durham, "The randomized play-the-winner rule in medical trials", *Journal of the American Statistical Association* 73(364) (1978), 840–843 (limiting allocation proportion $q_B / (q_A + q_B)$), <https://doi.org/10.1080/01621459.1978.10480109>.
- F. Hu and W. F. Rosenberger, *The Theory of Response-Adaptive Randomization in Clinical Trials*, Wiley (2006), Chapter 4 (Athreya–Karlin urn limit theorem), <https://doi.org/10.1002/047005588X>.
