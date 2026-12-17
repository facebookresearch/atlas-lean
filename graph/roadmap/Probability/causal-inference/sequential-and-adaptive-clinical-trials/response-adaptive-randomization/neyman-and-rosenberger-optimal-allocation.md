# Neyman and Rosenberger optimal binary-trial allocations

For comparing two binary arms via the Wald difference-in-proportions variance, Neyman allocation minimizes test variance for fixed total sample size, whereas Rosenberger's allocation minimizes expected total treatment failures at fixed statistical power, interpreted through the fixed positive Wald variance bound below, and always assigns more patients to the superior arm.

**Theorem (Neyman and Rosenberger optimal allocations).** Fix two binary treatment arms with success probabilities $p_A, p_B \in (0, 1)$ and failure probabilities $q_A = 1 - p_A$, $q_B = 1 - p_B$. For an allocation proportion $\rho \in (0, 1)$ assigned to arm $A$ out of a real-valued asymptotic sample size $n$, let

$$V(\rho) = \frac{p_A q_A}{\rho} + \frac{p_B q_B}{1 - \rho}$$

be the scaled asymptotic variance of $\hat{p}_A - \hat{p}_B$, and let $F(\rho) = (\rho q_A + (1 - \rho) q_B)\,V(\rho)$ be the scaled expected number of treatment failures required to achieve a fixed variance bound $V(\rho) / n = v_0 > 0$ (since $n = V(\rho)/v_0$). For every $v_0>0$ and $\rho\in(0,1)$, this $n$ is positive, satisfies $V(\rho)/n=v_0$, and the expected number of failures is $n(\rho q_A+(1-\rho)q_B)=F(\rho)/v_0$.

**1. (Neyman allocation.)** On $(0, 1)$, $V(\rho)$ is strictly convex and uniquely minimized at

$$\rho_N = \frac{\sqrt{p_A q_A}}{\sqrt{p_A q_A} + \sqrt{p_B q_B}}.$$

**2. (Rosenberger optimal allocation.)** On $(0, 1)$, $F(\rho)$ attains a unique global minimum at

$$\rho_R = \frac{\sqrt{p_A}}{\sqrt{p_A} + \sqrt{p_B}},$$

which satisfies $\rho_R > 1/2$ if and only if $p_A > p_B$.

For either optimization, the key identity, for positive $u,v$ and $0<\rho<1$, is

$$
\frac{u^2}{\rho}+\frac{v^2}{1-\rho}-(u+v)^2
=\frac{((u+v)\rho-u)^2}{\rho(1-\rho)}.
$$

The right side vanishes only at $\rho=u/(u+v)$. For the failure objective, expansion gives
$F(\rho)=q_Aq_B(p_A/\rho+p_B/(1-\rho))+(q_A-q_B)(p_Aq_A-p_Bq_B)$.
Thus its minimizing weights are the square roots of the success probabilities, not the
square roots of the arm variances.

## Sources

- W. F. Rosenberger, N. Stallard, A. Ivanova, C. N. Harper, and M. L. Ricks, "Optimal adaptive designs for binary response trials", *Biometrics* 57(3) (2001), 909–913, Section 2 (derivation of $\rho_R = \sqrt{p_A}/(\sqrt{p_A} + \sqrt{p_B})$ and contrast with Neyman allocation), <https://doi.org/10.1111/j.0006-341X.2001.00909.x>.
- F. Hu and W. F. Rosenberger, *The Theory of Response-Adaptive Randomization in Clinical Trials*, Wiley (2006), Chapter 2, <https://doi.org/10.1002/047005588X>.
