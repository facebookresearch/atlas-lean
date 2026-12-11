# Almost-sure composition limit of the two-colour urn

For the [randomized play-the-winner urn](randomized-play-the-winner-urn-model.md), let the initial masses $u_A,u_B$ and reinforcement $\beta$ be positive, and let both failure probabilities $q_A=1-p_A$ and $q_B=1-p_B$ be strictly positive. Write $S_n=U_A(n)+U_B(n)$ for total mass and $Z_n=U_A(n)/S_n$ for the colour-A proportion. Then almost surely,

$$
\lim_{n\to\infty}Z_n=\frac{q_B}{q_A+q_B}.
$$

No strict spectral gap in modulus is assumed. The case $p_A=p_B=0$ is included.

## Depends on

- [Randomized play-the-winner urn model](randomized-play-the-winner-urn-model.md)

## Proof depends on

- [Mean replacement and Perron vector of the two-colour urn](rpw-mean-replacement-and-perron-vector.md)
- [Supermartingale almost-sure convergence theorem](../../../martingales/martingale-convergence-theorems/exists-ae-tendsto-of-neg-part-bdd.md), applied to a nonnegative compensated squared error.

## Sources

- Z. D. Bai and F. Hu, [*Asymptotics in randomized urn models*](https://arxiv.org/abs/math/0503521v1), *Annals of Applied Probability* 15 (2005), 914–940, §1, equation (1.1), for the homogeneous urn limit, and §5.1 for the two-colour limit vector. The equal row sums in this model give a deterministic total mass.
- F. Hu and W. F. Rosenberger, *The Theory of Response-Adaptive Randomization in Clinical Trials*, Wiley (2006), Chapter 4 (Athreya–Karlin urn limit theorem), <https://doi.org/10.1002/047005588X>.
- H. Robbins and D. Siegmund, *A convergence theorem for non negative almost supermartingales and some applications*, in *Optimizing Methods in Statistics*, Academic Press (1971), pp. 233–257, Theorem 1 ([1985 reprint](https://www.math.uwaterloo.ca/~j49liu/papers/classic/robbins1985convergence.pdf)). The scalar squared-error argument uses its convergence and summability implication with a summable squared step size and does not assume a nondegenerate covariance.
