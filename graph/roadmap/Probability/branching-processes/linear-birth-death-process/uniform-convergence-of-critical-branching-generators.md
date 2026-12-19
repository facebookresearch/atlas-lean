# Taylor expansions on the critical branching grid

Fix $\gamma>0$. On the population grid $E_N=\{k/N:k=0,1,\ldots\}$, a critical binary branching chain jumps from $z>0$ to $z+1/N$ and $z-1/N$ at rate $\gamma N^2 z/2$ each; $0$ has no jumps. For $f\in C_c^2(\mathbb R)$ its generator is

$$A_N f(z)=\frac{\gamma N^2 z}{2}\bigl(f(z+1/N)-2f(z)+f(z-1/N)\bigr),\qquad A_Nf(0)=0,$$

and the limit generator is $Af(z)=\frac{\gamma}{2}z f''(z)$ for $z\ge 0$. For each $z\in E_N$ with $z>0$ there are $\xi_+\in(z,z+1/N)$ and $\xi_-\in(z-1/N,z)$ such that

$$f(z+1/N)=f(z)+\frac1N f'(z)+\frac{1}{2N^2}f''(\xi_+),\qquad f(z-1/N)=f(z)-\frac1N f'(z)+\frac{1}{2N^2}f''(\xi_-).$$

## Expansion

Derived here, not stated by the cited sources: adding the two expansions gives $A_Nf(z)=\frac{\gamma z}{4}\bigl(f''(\xi_+)+f''(\xi_-)\bigr)$, and with $\operatorname{supp}f\subset[-R,R]$ and the uniform continuity of $f''$,

$$\lim_{N\to\infty}\sup_{z\in E_N}|A_Nf(z)-Af(z)|=0,\qquad \sup_{N\ge1}\sup_{z\in E_N}|A_Nf(z)|<\infty.$$

Proof prerequisites:

- [Taylor's theorem with the Lagrange remainder](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Sources

- D. A. Dawson, [*Introductory Lectures on Stochastic Population Systems*](https://arxiv.org/pdf/1705.03781), §4.4.1, equation (4.50): at $m=0$, multiplying the grid generator by $\gamma/2$ gives rate $\gamma N^2z/2$ for each jump. In §4.3, equation (4.24) with $m=0$ and variance parameter $\gamma$ gives $Af(z)=\frac{\gamma}{2}z f''(z)$.
- D. Levy, [*Introduction to Numerical Analysis*](https://www.math.umd.edu/~dlevy/resources/notes.pdf), January 4, 2021, §5.1, equation (5.2), p. 89: the second-derivative remainder used here in both directions. No third or fourth derivative is needed.
