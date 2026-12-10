# Doubly adaptive biased coin design

The Hu–Zhang doubly adaptive biased coin design allocates each incoming trial participant using a function of both the current empirical allocation proportion and the current estimated target allocation proportion.

**Definition.** Fix a tuning parameter $\gamma \ge 0$ and a target allocation function $\rho : \Theta \to (0, 1)$ (such as [Rosenberger's allocation](neyman-and-rosenberger-optimal-allocation.md)). Define the **Hu–Zhang allocation function** $g_\gamma : [0, 1] \times (0, 1) \to [0, 1]$ by $g_\gamma(0, y) = 1$, $g_\gamma(1, y) = 0$, and for $x \in (0, 1)$,

$$g_\gamma(x, y) = \frac{y\,(y / x)^\gamma}{y\,(y / x)^\gamma + (1 - y)\,\bigl((1 - y) / (1 - x)\bigr)^\gamma}.$$

After an initial burn-in assigning $m_0 \ge 1$ patients to each arm, for each subsequent subject $n + 1$, let $X_n = N_A(n) / n \in (0, 1)$ be the observed proportion allocated to arm $A$, let $\hat{\theta}_n \in \Theta$ be an interior parameter estimate from accrued outcomes (for instance, in a binary trial, the regularized proportion $(S_k + 1/2)/(N_k + 1) \in (0, 1)$ for each arm $k \in \{A, B\}$), and put $\hat{\rho}_n = \rho(\hat{\theta}_n) \in (0, 1)$. The **doubly adaptive biased coin design (DBCD)** assigns subject $n + 1$ to arm $A$ with conditional probability $g_\gamma(X_n, \hat{\rho}_n)$ given the history $\mathcal{F}_n$.

## Remarks

At $\gamma = 0$, $g_0(x, y) = y$ reduces to pure sequential estimation allocation; Hu and Zhang (2004) prove that larger $\gamma > 0$ tightens the asymptotic variance of $X_n$ around $\rho(\theta)$ under smoothness and strong consistency of $\hat{\theta}_n$.

## Depends on

- [Neyman and Rosenberger optimal binary-trial allocations](neyman-and-rosenberger-optimal-allocation.md)

## Proof depends on

None.

## Sources

- F. Hu and L.-X. Zhang, "Asymptotic properties of doubly adaptive biased coin designs for multitreatment clinical trials", *The Annals of Statistics* 32(1) (2004), 268–301, Section 2 (allocation function $g_\gamma(x, y)$), <https://doi.org/10.1214/aos/1079120137>.
- F. Hu and W. F. Rosenberger, *The Theory of Response-Adaptive Randomization in Clinical Trials*, Wiley (2006), Chapter 5, <https://doi.org/10.1002/047005588X>.
