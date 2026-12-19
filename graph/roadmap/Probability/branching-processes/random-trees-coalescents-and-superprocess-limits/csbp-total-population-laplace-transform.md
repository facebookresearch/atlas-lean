# Laplace transform of the total integrated population

**Lemma (Caballero, Lambert and Uribe Bravo, §2.1, equations (10)–(11), pp. 73–74).** Let $Z$ be a continuous-state branching process with branching mechanism $\psi$, absorbed at zero and finite at all finite times almost surely. Denote its law and expectation from initial state $x$ by $\mathbb P_x$ and $\mathbb E_x$. Set $A_\infty=\int_0^\infty Z_t\,dt$ and assume $\mathbb P_x(A_\infty<\infty)>0$ for some $x>0$. For $q>0$, let $\phi(q)$ be the unique positive solution of $\psi(\phi(q))=q$. Then for every $x>0$ and $q>0$,

$$\mathbb E_x[e^{-q A_\infty}]=e^{-x\phi(q)},$$

where the integrand is defined to be zero when $A_\infty=\infty$.

## Proof depends on

- [Exponential martingale for a continuous-state branching process](csbp-exponential-martingale.md)
- [Laplace equation for the Lamperti transform stopped at zero](lamperti-stopped-laplace-equation.md)

## Sources

- M. E. Caballero, A. Lambert and G. Uribe Bravo, *Proof(s) of the Lamperti representation of continuous-state branching processes*, Probability Surveys 6 (2009), 62–89, §2.1, pp. 73–74, the case of a finite hitting time with positive probability and equations (10)–(11), with $\psi=-F$, <https://doi.org/10.1214/09-PS154>.
