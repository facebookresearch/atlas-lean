# Kandori-Mailath-Rob long-run equilibria

Kandori, Mailath and Rob showed that in a finite population repeatedly playing a symmetric 2x2 coordination game, myopic adjustment plus rare independent mutations select the risk-dominant equilibrium as the unique long-run equilibrium.

**Setting.** A symmetric 2x2 game has actions $A,B$ with row payoffs $u(A,A)=a$, $u(A,B)=b$, $u(B,A)=c$, $u(B,B)=d$, where $a>c$ and $d>b$; $A$ is strictly risk dominant if $a-c>d-b$. A population of $N\ge 2$ players is matched round-robin; with $z$ players on $A$ the average payoffs are

$$
\pi_A(z)=\frac{a(z-1)+b(N-z)}{N-1},\qquad \pi_B(z)=\frac{cz+d(N-z-1)}{N-1}.
$$

Adjustment is a map $\beta:\{0,\dots,N\}\to\{0,\dots,N\}$ with $\mathrm{sign}(\beta(z)-z)=\mathrm{sign}(\pi_A(z)-\pi_B(z))$ for $0<z<N$, and $\beta(0)=0$, $\beta(N)=N$. After adjustment, each player independently switches action with probability $\varepsilon\in(0,1)$. The resulting chain on $\{0,\dots,N\}$ is irreducible and aperiodic with stationary distribution $\mu^\varepsilon$.

**Theorem (Kandori, Mailath and Rob 1993).** If $A$ is strictly risk dominant, then for all sufficiently large $N$, $\mu^\varepsilon$ converges as $\varepsilon\to 0$ to the point mass on the state $z=N$; thus all-$A$ is the unique stochastically stable state.

## Depends on

- [Stochastically stable state](stochastically-stable-state.md)

## Proof depends on

- [Young's evolution of conventions](young-stochastic-stability-trees.md)

## Expansion

- The sign condition makes $\beta$ move monotonically toward $0$ or $N$, so the unperturbed recurrent classes are $\{0\}$ and $\{N\}$.
- With threshold $\alpha^*=(d-b)/(a-c+d-b)$, leaving the basin of $N$ needs about $(1-\alpha^*)N$ mutations and leaving the basin of $0$ about $\alpha^*N$; risk dominance means $\alpha^*<1/2$, so for large $N$ the first count is strictly larger.
- The two-class tree comparison then concentrates the limit distribution on $N$.

## Sources

- Kandori, M., Mailath, G. J., and Rob, R. (1993). Learning, mutation, and long run equilibria in games. Econometrica 61, 29-56. [doi:10.2307/2951777](https://doi.org/10.2307/2951777)
