# Drift and quadratic variation of the truncated coalescent

**Lemma (Norris, Section 4, (4.6)–(4.7) and (4.11)–(4.12)).** Let $E=(0,\infty)$, let $B\subseteq E$ be compact, and let $K:E\times E\to[0,\infty)$ be symmetric and measurable, with $K(x,y)\le\varphi(x)\varphi(y)$ for a continuous positive function $\varphi$ satisfying $\varphi(cx)\le c\varphi(x)$ for $c\ge1$. Take Norris's cutoff process $(X_t^B,\Lambda_t^B)$, with particle counting measure $X_t^B$ and discarded-weight scalar $\Lambda_t^B$, started from a finite deterministic particle configuration. For an integer $N\ge1$, set $\mu_t=N^{-1}X_{t/N}^B$ and $\lambda_t=N^{-1}\Lambda_{t/N}^B$.

For bounded measurable $f:E\to\mathbb R$ and $a\in\mathbb R$, set $Z_t=\int_E f(x)\,\mu_t(dx)+a\lambda_t$. Write $\mathbf 1_C$ for the indicator of a set $C$, put $B^c=E\setminus B$, and define

$$
g(x,y)=f(x+y)\mathbf 1_B(x+y)+a\varphi(x+y)\mathbf 1_{B^c}(x+y)-f(x)-f(y),
\qquad h(x)=a\varphi(x)-f(x).
$$

For $j=1,2$, define

$$
A_j(\mu,\lambda)=\frac12\int_{B\times B}g(x,y)^jK(x,y)\,\mu^{(N)}(dx,dy)
+\lambda\int_B h(x)^j\varphi(x)\,\mu(dx),
$$

where $\mu^{(N)}$ is the normalized ordered-pair measure of distinct particles. Then

$$
M_t=Z_t-Z_0-\int_0^t A_1(\mu_s,\lambda_s)\,ds
$$

is a square-integrable martingale with predictable quadratic variation

$$
\langle M\rangle_t=N^{-1}\int_0^t A_2(\mu_s,\lambda_s)\,ds.
$$

The two possible jumps of $Z$ are $g(x,y)/N$ for a pair event and $h(x)/N$ for a single-particle removal. The drift weights each jump by its rate, while the bracket weights its square by the same rate. The factor $1/2$ converts ordered pairs to unordered pairs.

## Depends on

- [Distinct-particle pair measure for the stochastic coalescent](coalescent-distinct-particle-pair-measure.md)
- [Monotone coupling of Norris's truncated coalescents](norris-truncated-coalescent-coupling.md)

## Sources

- J. R. Norris, *Smoluchowski's coagulation equation: uniqueness, nonuniqueness and a hydrodynamic limit for the stochastic coalescent*, Annals of Applied Probability 9 (1999), 78–109, §4, (4.6)–(4.7) and their rescaling in (4.11)–(4.12) (arXiv:math/9801145v1, pp. 24–26), <https://doi.org/10.1214/aoap/1029962598>.
