# Exponential resolvent of a Brownian additive functional

For any measure $P$ on the sample space, real-valued process $B$, functions
$V,f:\mathbb R\to\mathbb R$ and $x,\alpha\in\mathbb R$, put $A_t=\int_0^t V(x+B_s)\,ds$ and
$u(x,t)=\int f(x+B_t(\omega))e^{-A_t(\omega)}\,dP(\omega)$.
The resolvent is $w_\alpha(x)=\int_0^\infty e^{-\alpha t}u(x,t)\,dt$.
Each integral is taken to be zero if its integrand is not integrable.

## Sources

- Fitzsimmons and Pitman, *Kac’s moment formula and the Feynman–Kac formula for additive functionals of a Markov process*, [§4, (33)–(34), p. 127](https://www.stat.berkeley.edu/~pitman/kac.pdf#page=11), for the time-Laplace representation.
