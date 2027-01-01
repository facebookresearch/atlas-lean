# The backward exponential martingale for finite-type branching

Let $A$ be a rate matrix on a nonempty finite set $E$, let $c=\gamma/2$ with $\gamma>0$, and write $F_h(x)=e^{-\langle h,x\rangle}$, where $\langle h,x\rangle=\sum_i h_i x_i$. Suppose $X$ is a continuous adapted $[0,\infty)^E$-valued process started at a deterministic $\mu$. Assume that for each $h\in(0,\infty)^E$ the process

$$
F_h(X_s)-F_h(X_0)-\int_0^s F_h(X_r)\langle c h^2-Ah,X_r\rangle\,dr
$$

is a martingale. Fix $T>0$ and $f\in[0,\infty)^E$. Let $u$ solve $\dot u=Au-cu^2$ with $u_0=f$, using coordinatewise squares. Then $M_s=F_{u_{T-s}}(X_s)$, $0\le s\le T$, is a bounded martingale. In particular,

$$
\mathbb E_\mu[e^{-\langle f,X_T\rangle}]=e^{-\langle u_T,\mu\rangle} .
$$

## Depends on

- [The exponential Laplace test](laplace-test.md)
- [The martingale problem](../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Global solution of the finite-type branching Riccati equation](finite-type-riccati-global-solution.md)

## Proof depends on

- [Time-dependent exponential test for finite-type branching](time-dependent-exponential-test.md)
- [Comparison for the finite-type branching Riccati equation](finite-type-riccati-comparison.md)
- [Continuous dependence for the finite-type branching Riccati equation](finite-type-riccati-continuous-dependence.md)

## Expansion

The pages above supply the steps, and a full proof combines them as follows.

- For $f\in(0,\infty)^E$ with $m=\min_i f_i$, comparison with the solution $m/(1+cmt)$, the same in every coordinate, gives $u_t\ge m/(1+cmt)>0$. So $h_s=u_{T-s}$ is an admissible test, and the drift in the time-dependent test vanishes because $\dot h_s=ch_s^2-Ah_s$.
- For $f\in[0,\infty)^E$, apply this to $f+1/n$. The solutions converge at each time by continuous dependence, and $0\le F_h\le1$ for $h\in[0,\infty)^E$, so the martingale property passes to the limit.
- The final formula is $\mathbb E_\mu[M_T]=M_0$.

## Sources

- The statement is derived here, for a martingale problem posed on exponentials. E. Perkins, [*Dawson–Watanabe Superprocesses and Measure-valued Diffusions*](https://personal.math.ubc.ca/~perkins/stflour.pdf), §II.5, (II.5.5)–(II.5.7) and Proposition II.5.10, has the same backward martingale for a martingale problem posed on linear test functions: take zero growth, no occupation-time term and constant variance $\gamma$.
