# Lamperti representation of continuous-state branching processes

A conservative continuous-state branching process is a time change of a spectrally positive Lévy process killed at zero, and conversely.

**Theorem (Lamperti representation).** Let $\psi(\lambda)=a\lambda+b\lambda^2+\int_{(0,\infty)}(e^{-\lambda r}-1+\lambda r\mathbf 1_{\{r<1\}})\,\pi(dr)$ with $a\in\mathbb R$, $b\ge0$ and $\int(1\wedge r^2)\,\pi(dr)<\infty$, and let $Y$ be a Lévy process with no negative jumps whose increments satisfy $\mathbb E e^{-\lambda(Y_t-Y_0)}=e^{t\psi(\lambda)}$ for $\lambda,t\ge0$. Assume the conservativeness condition $\int_{0+}d\lambda/|\psi(\lambda)|=\infty$ (which holds whenever $\int_{[1,\infty)}r\,\pi(dr)<\infty$). For $x>0$ let $Y_0=x$, $T_0=\inf\{t:Y_t=0\}$, $I=\int_0^{T_0}du/Y_u\in(0,\infty]$, and for $t<I$ let $\theta_t=\inf\{s\ge0:\int_0^{s}du/Y_u>t\}$. Define

$$Z_t=Y_{\theta_t}\quad(0\le t<I),\qquad Z_t=0\quad(t\ge I).$$

Then $Z$ is a continuous-state branching process with branching mechanism $\psi$ started at $x$: a Feller process on $[0,\infty)$, absorbed at $0$, with $\mathbb E_xe^{-\lambda Z_t}=e^{-xu_t(\lambda)}$, where $\partial_tu_t(\lambda)=-\psi(u_t(\lambda))$, $u_0(\lambda)=\lambda$. Conversely, if $Z$ is a continuous-state branching process with mechanism $\psi$ started at $x>0$ and $A_t=\int_0^tZ_u\,du$, then the process $Y_s=Z_{A^{-1}(s)}$, $0\le s<A_\infty$, is a Lévy process with Laplace exponent $\psi$ started at $x$ and run until its first hitting time $T_0$ of $0$, and $A_\infty=T_0$.

## Expansion

The reciprocal-clock identity relates the two time changes. The exponential martingale gives the stopped Laplace equation in Lévy time, and the total-population Laplace transform supplies the hitting-time law in the case where zero can be reached. It remains to identify the full stopped Lévy law, construct the time-changed branching process from the Lévy process and prove uniqueness for its martingale problem, and establish the conservativeness criterion.

## Depends on

- [Laplace Exponent](../feller-branching-diffusion/laplace-exponent.md)
- [Lévy process](../../infinite-divisibility-regular-variation/spectrally-negative-levy-processes/levy-process.md)

## Proof depends on

- [The generator on exponentials](../feller-branching-diffusion/has-pointwise-generator-exp-neg-mul.md)
- [Subordinators and the Lévy–Khintchine Laplace exponent](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/subordinators-and-laplace-exponent.md)
- [Reciprocal clocks in the Lamperti transformation](lamperti-reciprocal-clocks.md)
- [Exponential martingale for a continuous-state branching process](csbp-exponential-martingale.md)
- [Laplace equation for the Lamperti transform stopped at zero](lamperti-stopped-laplace-equation.md)
- [Laplace transform of the total integrated population](csbp-total-population-laplace-transform.md)

## Sources

- J. Lamperti, Continuous state branching processes, Bulletin of the American Mathematical Society 73 (1967), 382-386, <https://doi.org/10.1090/S0002-9904-1967-11762-2>.
- M. E. Caballero, A. Lambert and G. Uribe Bravo, Proof(s) of the Lamperti representation of continuous-state branching processes, Probability Surveys 6 (2009), 62-89, <https://doi.org/10.1214/09-PS154>.
