# Moser estimate for the inhomogeneous conductivity equation

Let $A$ be a measurable symmetric conductivity on $\mathbb R^d$, $d\ge2$, with $\lambda I\le A\le\Lambda I$ almost everywhere for positive functions $\lambda,\Lambda$. For a ball $B$ use the normalized norms $N_r(h;B)=(|B|^{-1}\int_B |h|^r)^{1/r}$, with $N_\infty$ the essential supremum. Suppose $p,q\in(1,\infty]$, $1/p+1/q<2/d$ and

$$
\sup_{s\ge1}\bigl(N_p(\Lambda;B_s(0))+N_q(\lambda^{-1};B_s(0))\bigr)<\infty.
$$

Fix concentric balls $B_r=B_r(x_0)$, $R>0$ and $u\in\mathcal F_{A,\mathrm{loc}}$. Suppose $f$ has bounded weak gradient with $|\nabla f|\le c_f/R$ and

$$
\int_{B_R}(\nabla u)^\top A\nabla v\,dx=-\int_{B_R}(\nabla f)^\top A\nabla v\,dx
$$

for every $v$ in the form closure of $C_c^\infty(B_R)$. For any $\alpha>0$ and $1/2\le\sigma'<\sigma<1$, put $m=N_\alpha(u;B_{\sigma R})$. Then

$$
N_\infty(u;B_{\sigma'R})\le C
\left(\frac{\max\{1,N_q(\lambda^{-1};B_R)N_p(\Lambda;B_R)\}}{(\sigma-\sigma')^2}\right)^\kappa
\max\{m^\gamma,m\}.
$$

Here $C>0$ depends on $p,q,d,c_f$ and the positive exponents $\kappa,\gamma$ depend on $p,q,d,\alpha$.

## Depends on

- [Local energy space of a conductivity](local-conductivity-energy.md)
- [Weak derivative](../../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Completeness of Sobolev spaces on open domains](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md)

## Expansion

Separate the cutoff Sobolev estimate (2.6), the energy estimate for truncated powers in Proposition 2.4, and the iteration from (2.12) to (2.13). Interpolate as in Corollary 2.2 to allow an arbitrary positive initial exponent.

## Sources

- A. Chiarini and J.-D. Deuschel, [*Invariance principle for symmetric diffusions in a degenerate and unbounded stationary and ergodic random medium*](https://www.research.unipd.it/bitstream/11577/3420709/2/15-AIHP688.pdf), Ann. Inst. Henri Poincaré Probab. Stat. 52 (2016), §§2.1–2.3, (b.1)–(b.2), pp. 1540–1541, (2.8), pp. 1543–1544, Theorem 2.1 and Corollary 2.2, (2.14), pp. 1546–1548.
