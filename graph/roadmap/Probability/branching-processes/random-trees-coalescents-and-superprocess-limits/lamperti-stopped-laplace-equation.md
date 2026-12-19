# Laplace equation for the Lamperti transform stopped at zero

**Lemma (Caballero, Lambert and Uribe Bravo, §2.1, equation (7), p. 72).** Let $Z$ be a continuous-state branching process with branching mechanism $\psi$, absorbed at zero, finite at all finite times almost surely, and started at $x>0$. Set $A_t=\int_0^t Z_r\,dr$ and $A_\infty=\lim_{t\to\infty}A_t$. For $s<A_\infty$, set $Y_s=Z_{\kappa_s}$ with $\kappa_s=\inf\{t\ge0:A_t>s\}$; set $Y_s=0$ for $s\ge A_\infty$. With $\mathbb E_x$ denoting expectation for this initial state, for every $\lambda>0$ and $s\ge0$ one has

$$\mathbb E_x[e^{-\lambda Y_s}]=e^{-\lambda x}+\psi(\lambda)\int_0^s \mathbb E_x[e^{-\lambda Y_r}\mathbf 1_{\{Y_r>0\}}] \,dr.$$

## Proof depends on

- [Reciprocal clocks in the Lamperti transformation](lamperti-reciprocal-clocks.md)
- [Exponential martingale for a continuous-state branching process](csbp-exponential-martingale.md)

## Sources

- M. E. Caballero, A. Lambert and G. Uribe Bravo, *Proof(s) of the Lamperti representation of continuous-state branching processes*, Probability Surveys 6 (2009), 62–89, §1.1, p. 64, definition of the Lamperti transformation, and §2.1, p. 72, equation (7), with $\psi=-F$, <https://doi.org/10.1214/09-PS154>.
