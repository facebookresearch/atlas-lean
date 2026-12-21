# Drift and diffusion coefficients of the forward stencil

For the homogeneous walk on $h\mathbb Z$ with spacing $h>0$ and time step $\tau>0$, let $q_L,q_R\ge0$, $q_L+q_R\le1$ be the left and right step probabilities. Write $p_n^m$ for the mass of site $nh$ after $m$ steps. Write $K=(q_L+q_R)/2$ and $L=(q_R-q_L)/2$. The spatially centered forward equation has diffusion coefficient $\lambda=Kh^2/\tau$ and drift coefficient $\mu=2Lh/\tau$:

$$\frac{p_n^{m+1}-p_n^m}{\tau}=\lambda\frac{p_{n+1}^m-2p_n^m+p_{n-1}^m}{h^2}-\mu\frac{p_{n+1}^m-p_{n-1}^m}{2h}.$$

For the formal continuum scaling, hold $\lambda,\mu$ fixed and allow the transition probabilities to depend on $h,\tau$ while remaining admissible. The mass per unit cell length is $p_n^m/h$; it satisfies the same linear stencil. For a smooth test profile the stencil residual converges at each point to $p_t-\lambda p_{xx}+\mu p_x$ as $h,\tau\to0$ with these coefficients fixed. This consistency calculation does not prove convergence of the walk laws or of the rescaled site masses.

## Depends on

- [Probability mass function on $\mathbb{Z}^d$](../../../distributions/discrete/convolution-of-discrete-log-concave-distribution/is-probability-mass-function.md): use $d=1$ and label site $nh$ by the integer $n$.
- [Is Probability Density](../../../high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/dimension-independent-klsbound/is-probability-density.md): at each time the continuum profile is a density with respect to Lebesgue measure on the line.
- [Partial derivative on Euclidean coordinate space](../../../stochastic-calculus/fokker-planck-equation/pderiv.md)

## Proof depends on

- [Forward site probability of a lattice walk with possible holding](forward-site-probability-of-a-lazy-lattice-walk.md): subtract the old site mass, then collect the symmetric second difference and the antisymmetric first difference. This gives the coefficient identities directly from the arrival probabilities.
- [Taylor's theorem with the Lagrange remainder](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md): for a smooth test profile, expand the time increment at the old time and each neighboring spatial value at the center. The three quotients tend to the indicated derivatives; the displayed PDE records the leading terms. This verifies consistency without proving convergence of a sequence of densities.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=124), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 3.A, exact balance (3.A.1), definitions of K and L, the scaling following (3.A.6), and Remark 3.A.1, p. 114; density interpretation in Remark 3.A.2, p. 115. The Taylor estimates (3.A.3)–(3.A.5) are posed as an exercise in Task 3.A.1; the subsequent text states the formal equation (3.A.6) and its coefficient scaling.
