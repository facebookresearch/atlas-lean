# Doubly adaptive biased coin design

The Hu–Zhang doubly adaptive biased coin design allocates each incoming trial participant using a function of both the current empirical allocation proportion and the current estimated target allocation proportion.

**Definition.** Fix a parameter space $\Theta$, an outcome space $\mathcal{Y}$, a real tuning parameter $\gamma \ge 0$, a target allocation function $\rho : \Theta \to (0, 1)$, and an estimator $\hat\theta$ that maps each finite history of (arm, outcome) pairs to $\Theta$. Define the **Hu–Zhang allocation function** $g_\gamma : [0, 1] \times (0, 1) \to [0, 1]$ by $g_\gamma(0, y) = 1$, $g_\gamma(1, y) = 0$, and for $x \in (0, 1)$,

$$g_\gamma(x, y) = \frac{y\,(y / x)^\gamma}{y\,(y / x)^\gamma + (1 - y)\,\bigl((1 - y) / (1 - x)\bigr)^\gamma}.$$

Fix a burn-in history of $2m_0$ (arm, outcome) pairs, with $m_0 \ge 1$ assignments to each arm in any order. For each history $h$ extending it, with $n$ the length of $h$, let $X_n = N_A(n) / n \in (0, 1)$ be the proportion of assignments to arm $A$ in $h$, let $\hat{\theta}_n = \hat\theta(h)$, and put $\hat{\rho}_n = \rho(\hat{\theta}_n) \in (0, 1)$. The **doubly adaptive biased coin design (DBCD)** assigns subject $n + 1$ to arm $A$ with probability $g_\gamma(X_n, \hat{\rho}_n)$, given the history $h$.

## Expansion

Statement prerequisites:

- [Neyman and Rosenberger optimal binary-trial allocations](neyman-and-rosenberger-optimal-allocation.md)

## Sources

- F. Hu and L.-X. Zhang, "Asymptotic properties of doubly adaptive biased coin designs for multitreatment clinical trials", *The Annals of Statistics* 32(1) (2004), 268–301, Section 2 (allocation function $g_\gamma(x, y)$), <https://doi.org/10.1214/aos/1079120137>.
- F. Hu and W. F. Rosenberger, *The Theory of Response-Adaptive Randomization in Clinical Trials*, Wiley (2006), Chapter 5, <https://doi.org/10.1002/047005588X>.
