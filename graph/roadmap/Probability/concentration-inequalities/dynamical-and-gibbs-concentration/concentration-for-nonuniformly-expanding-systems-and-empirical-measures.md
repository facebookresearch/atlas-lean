# Empirical-measure and Young-tower concentration for nonuniformly expanding maps

Nonuniformly expanding dynamical systems modeled by Young towers satisfy exponential Gaussian concentration when base return times have exponential tails and sharp polynomial moment concentration when base return times have polynomial tails, yielding Kantorovich–Wasserstein concentration for empirical measures.

Let $(X, T, \mu)$ be a discrete-time dynamical system modeled by a Young tower with base $\Delta_0$, base reference measure $m_0$, return time $R : \Delta_0 \to \mathbb{N}_{\ge 1}$, and invariant SRB probability measure $\mu$.

**Exponential base return-time tails.** If there exists $c > 0$ such that $m_0(R > n) = O(e^{-c n})$, then $(X, T, \mu)$ satisfies an exponential Gaussian concentration inequality: there exists $C > 0$ such that for every $n \ge 1$, every separately Lipschitz function $K : X^n \to \mathbb{R}$ with Lipschitz constants $(L_1, \dots, L_n)$, and every $t > 0$,

$$
\mu\!\left(K(x, T x, \dots, T^{n-1} x) - \mathbb{E}_\mu[K] \ge t\right) \le \exp\!\left(-\frac{t^2}{C \sum_{i=1}^n L_i^2}\right),
$$

implying exponential concentration of the empirical measure $\mathcal{E}_n = \frac{1}{n}\sum_{k=0}^{n-1} \delta_{T^k x}$ around $\mu$ in Kantorovich–Wasserstein distance.

**Polynomial base return-time tails.** If $m_0(R > n) = O(n^{-\beta})$ with $\beta > 2$, then Gaussian concentration fails in general, and instead every separately Lipschitz observable obeys the polynomial moment bound

$$
\mathbb{E}_\mu\!\left[\bigl|K(x, T x, \dots, T^{n-1} x) - \mathbb{E}_\mu[K]\bigr|^{2p}\right] \le C_p \left(\sum_{i=1}^n L_i^2\right)^p
$$

for every $1 \le p < \beta - 1$.

## Depends on

- [Gaussian concentration for Gibbs–equilibrium states on mixing subshifts](gaussian-concentration-for-subshift-gibbs-states.md)
- [Transportation-cost inequality from a coupling matrix](marton-conditional-transportation-inequality.md)
- [What a return time measures](../../../Dynamics/ergodic-theory/return-maps-and-excursions/return-clock-and-section-law.md)

## Proof depends on

- [Gaussian concentration for Gibbs–equilibrium states on mixing subshifts](gaussian-concentration-for-subshift-gibbs-states.md)
- [Transportation-cost inequality from a coupling matrix](marton-conditional-transportation-inequality.md)

## Expansion

Decompose into separate steps following Chazottes–Gouëzel (2012) and Chazottes–Collet–Redig (2007):

1. Definition of a Young tower $(\Delta, F)$ with base reference measure $m_0$, return time $R$, and the quotient Markov map on $\Delta_0$ with bounded distortion.
2. Martingale-coboundary decomposition via the induced transfer operator on the tower, reducing $K(x, \dots, T^{n-1} x) - \mathbb{E}_\mu[K]$ to a reverse martingale difference array.
3. Exponential moment estimates for the induced martingale increments under $m_0(R > n) = O(e^{-c n})$ (yielding Gaussian concentration) and Burkholder–Marcinkiewicz–Zygmund $L^{2p}$ moment bounds under $m_0(R > n) = O(n^{-\beta})$ ($1 \le p < \beta - 1$).
4. Application via Kantorovich duality to $W_1(\mathcal{E}_n, \mu)$ for empirical measures of expanding and intermittent maps.

## Sources

- J.-R. Chazottes and S. Gouëzel, *Optimal concentration inequalities for dynamical systems*, Comm. Math. Phys. 316(3) (2012), 843–889, Theorems 1.1 and 1.2, [Springer](https://doi.org/10.1007/s00220-012-1596-7).
- J.-R. Chazottes, P. Collet, and F. Redig, *Concentration inequalities for Gibbs measures of expanding maps*, Ergodic Theory Dynam. Systems 27(3) (2007), 735–753, [Cambridge Core](https://doi.org/10.1017/S0143385706000836).
