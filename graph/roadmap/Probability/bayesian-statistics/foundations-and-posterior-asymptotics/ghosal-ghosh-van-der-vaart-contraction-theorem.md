# Ghosal-Ghosh-van der Vaart posterior contraction theorem

Prior mass on Kullback-Leibler balls of radius eps_n and controlled entropy of a sieve carrying almost all prior mass imply that the posterior contracts around the truth at rate eps_n.

**Theorem (Ghosal–Ghosh–van der Vaart).** Let $X_1,\dots,X_n$ be i.i.d. with density $p_0$ with respect to $\mu$, let $\Pi_n$ be priors on a set $\mathcal{P}$ of densities, and let $d$ be the Hellinger or the total variation distance. Let $\varepsilon_n\to0$ with $n\varepsilon_n^2\to\infty$, and write

$$
B_n=\Bigl\{p:\ \int p_0\log\frac{p_0}{p}\,d\mu\le\varepsilon_n^2,\ \int p_0\Bigl(\log\frac{p_0}{p}\Bigr)^2d\mu\le\varepsilon_n^2\Bigr\}.
$$

Suppose there are $C>0$ and sets $\mathcal{P}_n\subseteq\mathcal{P}$ with

$$
\log N(\varepsilon_n,\mathcal{P}_n,d)\le n\varepsilon_n^2,\qquad \Pi_n(\mathcal{P}\setminus\mathcal{P}_n)\le e^{-(C+4)n\varepsilon_n^2},\qquad \Pi_n(B_n)\ge e^{-Cn\varepsilon_n^2}.
$$

Then for every sufficiently large $M$,

$$
\Pi_n\bigl(p:d(p,p_0)\ge M\varepsilon_n\ \big|\ X_1,\dots,X_n\bigr)\to0\quad\text{in }P_0^n\text{-probability}.
$$

Here $N(\varepsilon,\mathcal{P}_n,d)$ is the minimal number of $d$-balls of radius $\varepsilon$ covering $\mathcal{P}_n$. The entropy bound supplies tests with exponentially small errors, and the prior-mass bound controls the denominator of the posterior.

## Expansion

Define covering numbers, the Kullback–Leibler neighbourhoods $B_n$ and the posterior as a ratio of integrated likelihoods. Prove the evidence lower bound: with probability tending to one, $\int_{B_n}\prod_i p/p_0(X_i)\,d\Pi_n\ge\Pi_n(B_n)e^{-2n\varepsilon_n^2}$, by Chebyshev's inequality on the second moment of the log-likelihood ratio. Construct tests of $p_0$ against Hellinger shells from the entropy bound, using Le Cam–Birgé tests for convex balls. Combine the tests, the sieve remainder and the evidence bound to bound the expected posterior mass outside $M\varepsilon_n$-balls.

## Depends on

- [Schwartz's posterior consistency theorem](schwartz-posterior-consistency-theorem.md)

## Proof depends on

- [Schwartz's posterior consistency theorem](schwartz-posterior-consistency-theorem.md)

## Sources

- S. Ghosal, J. K. Ghosh and A. W. van der Vaart, *Convergence rates of posterior distributions*, Annals of Statistics 28(2) (2000), 500–531, Theorem 2.1, <https://doi.org/10.1214/aos/1016218228>.
