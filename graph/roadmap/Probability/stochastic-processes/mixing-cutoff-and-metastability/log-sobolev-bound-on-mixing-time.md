# Diaconis-Saloff-Coste log-Sobolev bound on mixing

For an irreducible reversible finite Markov chain run in continuous time, the log-Sobolev constant controls $L^2$ mixing with only a double-logarithmic dependence on the smallest stationary mass.

**Theorem (Diaconis–Saloff-Coste).** Let $K$ be an irreducible Markov kernel on a finite set $S$ with $|S|\ge2$, reversible with respect to its stationary law $\pi$, with Dirichlet form $\mathcal E(f,f)=\tfrac12\sum_{x,y}(f(x)-f(y))^2K(x,y)\pi(x)$. Let $\lambda=\inf\{\mathcal E(f,f)/\operatorname{Var}_\pi f:\operatorname{Var}_\pi f\ne0\}$ be its spectral gap and $\alpha=\inf\{\mathcal E(f,f)/\operatorname{Ent}_\pi(f^2):\operatorname{Ent}_\pi(f^2)\ne0\}$ its log-Sobolev constant, where $\operatorname{Ent}_\pi(g)=\mathbb E_\pi[g\log(g/\mathbb E_\pi g)]$. Let $H_t=e^{-t(I-K)}$ be the continuous-time semigroup and $h_t^x(y)=H_t(x,y)/\pi(y)$, and write $\log^+u=\max(\log u,0)$. Then for every $x\in S$ and $c\ge0$,

$$\|h_t^x-1\|_{L^2(\pi)}\le e^{1-c}\qquad\text{for}\qquad t=\frac{1}{4\alpha}\log^+\log\frac{1}{\pi(x)}+\frac{c}{\lambda}.$$

Consequently the $L^2$ and total-variation mixing times at any fixed tolerance in $(0,1)$ are $O\bigl(\alpha^{-1}\log^+\log(1/\pi_*)+\lambda^{-1}\bigr)$, where $\pi_*=\min_y\pi(y)$.

## Expansion

Recall the Dirichlet form, spectral gap, entropy functional and log-Sobolev constant of a finite reversible kernel. Prove Gross's theorem that a log-Sobolev inequality is equivalent to hypercontractivity of the semigroup from L^2 to L^q with q(t) = 1 + e^{4 alpha t}. Use hypercontractivity to bring the L^2 norm of h_t^x down to order one in time of order (4 alpha)^{-1} log log(1/pi(x)), then finish with the spectral gap. Total variation is dominated by half the L^2 distance by Cauchy-Schwarz.

## Depends on

- [Log-Sobolev constant of a finite Markov kernel](../../markov-chains/dirichlet-forms/log-sobolev-constant.md)
- [Spectral gap of a finite Markov kernel, in Dirichlet-form terms](../../markov-chains/dirichlet-forms/spectral-gap.md)

## Proof depends on

- [Log-Sobolev inequality with the log-Sobolev constant](../../markov-chains/dirichlet-forms/log-sobolev-constant-mul-entropy-functio.md)
- [The log-Sobolev constant is at most half the spectral gap](../../markov-chains/dirichlet-forms/two-mul-log-sobolev-constant-le-spectral.md)
- [Poincaré inequality with the spectral gap](../../markov-chains/dirichlet-forms/spectral-gap-mul-weighted-variance-le.md)

## Sources

- P. Diaconis and L. Saloff-Coste, Logarithmic Sobolev inequalities for finite Markov chains, Annals of Applied Probability 6 (1996), 695-750, Theorem 3.7, <https://doi.org/10.1214/aoap/1034968224>.
