# Moving coordinates for the lattice drift equation

Suppose the density $p(x,t)$ on the line is twice continuously differentiable in space and once continuously differentiable in time, and satisfies $p_t=\lambda p_{xx}-\mu p_x$ for constants $\lambda>0$ and $\mu\in\mathbb R$. In coordinates $y=x-\mu t$, define $v(y,t)=p(y+\mu t,t)$. Then $v_t=\lambda v_{yy}$. For the symmetric walk $q_L=q_R$ there is no drift and no change of coordinates is needed.

## Depends on

- [Is Probability Density](../../../high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/dimension-independent-klsbound/is-probability-density.md): at each time the continuum profile is a density with respect to Lebesgue measure on the line.
- [Partial derivative on Euclidean coordinate space](../../../stochastic-calculus/fokker-planck-equation/pderiv.md)

## Proof depends on

- [Drift and diffusion coefficients of the forward stencil](drift-and-diffusion-coefficients-of-the-forward-stencil.md): the drift is proportional to the right-minus-left imbalance and vanishes for equal probabilities.
- [Chain rule for Jacobian matrices](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): at fixed $y$, $v_t=p_t+\mu p_x$; at fixed $t$, $v_{yy}=p_{xx}$. Both derivatives of $p$ are evaluated at $(y+\mu t,t)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=125), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 3.A, Remark 3.A.3 and (3.A.8), p. 115, following the formal continuum equation (3.A.6), p. 114.
