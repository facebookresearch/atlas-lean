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

- [The diffusion generator on exponentials](generator-laplace-test.md)
- [Grönwall's inequality in integral form](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

Split this node into two pages: a time-dependent exponential test, which passes from the fixed-time identities in the hypothesis to the martingale property of $F_{u_{T-s}}(X_s)$ for strictly positive terminal data (Ethier and Kurtz, ch. 4, Lemma 3.4), and the boundary step from strictly positive to nonnegative terminal data, through the comparison and continuous dependence of the Riccati solution (Fleischmann and Swart, Lemmas 25–26).

## Sources

- E. Perkins, [*Dawson–Watanabe Superprocesses and Measure-valued Diffusions*](https://personal.math.ubc.ca/~perkins/stflour.pdf), §II.5, (II.5.5)–(II.5.7) and Proposition II.5.10: take zero growth, no occupation-time term and constant variance $\gamma$.
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, ch. 4, Lemma 3.4, (3.10)–(3.17) (time-dependent tests from fixed-time martingale identities).
- K. Fleischmann and J. M. Swart, [*Trimmed trees and embedded particle systems*](https://arxiv.org/pdf/math/0410113), §2.3.1, Lemmas 25–26 (comparison and continuous dependence).
