# Exponential martingale for a continuous-state branching process

**Lemma (Caballero, Lambert and Uribe Bravo, §2.1, p. 72).** Let $Z$ be a continuous-state branching process absorbed at zero and finite at all finite times almost surely. Write $\mathbb E_x$ for expectation when $Z_0=x$, and let $u_t(\lambda)$ be given by $\mathbb E_x[e^{-\lambda Z_t}]=e^{-x u_t(\lambda)}$. Write $\psi(\lambda)$ for the branching mechanism, the negative of the right time derivative of $u_t(\lambda)$ at $t=0$. For each $\lambda>0$ and each initial state $x\ge0$, the process

$$M_t^\lambda=e^{-\lambda Z_t}-\psi(\lambda)\int_0^t Z_r e^{-\lambda Z_r}\,dr,\qquad t\ge0,$$

is a martingale with respect to the natural filtration of $Z$.

## Sources

- M. E. Caballero, A. Lambert and G. Uribe Bravo, *Proof(s) of the Lamperti representation of continuous-state branching processes*, Probability Surveys 6 (2009), 62–89, §1.3, Propositions 1–2, pp. 68–69, and §2.1, p. 72, martingale calculation preceding equation (7), with $\psi=-F$, <https://doi.org/10.1214/09-PS154>.
