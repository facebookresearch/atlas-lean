# Damped Brownian expectation

For any measure $P$ on the sample space, real-valued process $B$, functions
$V,f:\mathbb R\to\mathbb R$ and shift $x\in\mathbb R$, let $A_t=\int_0^t V(x+B_s)\,ds$.
At time $t\ge0$, the damped payoff has integral
$u(x,t)=\int f(x+B_t(\omega))e^{-A_t(\omega)}\,dP(\omega)$.
Each integral is taken to be zero if its integrand is not integrable. When $P$ is a probability
measure, $u(x,t)$ is the expectation of the damped payoff whenever that payoff is integrable.

## Sources

- Lawler, *Stochastic Calculus: An Introduction with Applications*, [§4.3, (4.5), p. 134](https://www.math.uchicago.edu/~lawler/finbook.pdf#page=140), with standard Brownian increments and a time-independent potential.
