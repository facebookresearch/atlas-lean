# Schönberg–Chandrasekhar isothermal core mass-fraction limit

An inert isothermal ideal-gas core can support only a bounded external pressure, while the envelope of a star of mass $M$ imposes a pressure at the core boundary, and this pressure is compared to a maximum that decreases as the core mass fraction grows. Comparing the two shows that a star with an isothermal core can be in hydrostatic equilibrium only if the core holds at most a fixed fraction, proportional to $(\mu_e/\mu_c)^2$, of the total mass.

Setting: A star of total mass $M$ consists of a core of mass $M_c$ and radius $R_c$ and an envelope. The core is a non-degenerate ideal gas at uniform temperature $T_c$ with mean molecular weight $\mu_c$, generates no energy, and is in hydrostatic equilibrium; write $a_c^2=k_BT_c/(\mu_cm_u)$. Its gravitational energy is $W_c=-\alpha GM_c^2/R_c$ with a structure constant $\alpha>0$. The envelope has mean molecular weight $\mu_e$, pressure and temperature are continuous at $R_c$, and the envelope structure gives the pressure at its base in the homology form $P_e=\beta\,(k_BT_c/(\mu_em_u))^4/(G^3M^2)$ with a dimensionless constant $\beta>0$.

**Virial estimate derived here under the core and envelope assumptions above.** Under these hypotheses the virial theorem for the core with surface pressure, $4\pi R_c^3P_e=3M_ca_c^2-\alpha GM_c^2/R_c$, admits a solution $R_c>0$ only if $P_e\le P_{\max}$, where

$$
P_{\max}=\frac{2187}{1024\pi\alpha^3}\,\frac{a_c^8}{G^3M_c^2}.
$$

Consequently the core mass fraction $q=M_c/M$ satisfies

$$
q\le\left(\frac{2187}{1024\pi\alpha^3\beta}\right)^{1/2}\left(\frac{\mu_e}{\mu_c}\right)^2.
$$

For the composite models of Schönberg and Chandrasekhar, an isothermal core matched to a radiative envelope, the numerical models give the approximate limit $q\le0.37\,(\mu_e/\mu_c)^2$, and no equilibrium with an isothermal core exists beyond it.

## Depends on

- [Virial theorem for a star](../stellar-structure/virial-theorem-for-a-star.md)
- [Lane–Emden equation](../stellar-structure/lane-emden-equation.md)

## Proof depends on

- [Virial theorem for a star](../stellar-structure/virial-theorem-for-a-star.md)

## Expansion

1. State hydrostatic equilibrium $dP/dr=-Gm(r)\rho/r^2$ and the ideal-gas law $P=\rho a_c^2$ in the core.
2. Prove the virial theorem with boundary pressure, $3\int_0^{R_c}4\pi r^2P\,dr+W_c=4\pi R_c^3P(R_c)$, and rewrite it as $4\pi R_c^3P_e=3M_ca_c^2-\alpha GM_c^2/R_c$.
3. Maximize $R\mapsto(3M_ca_c^2/R^3-\alpha GM_c^2/R^4)/(4\pi)$; the maximum is attained at $R_*=4\alpha GM_c/(9a_c^2)$ with value $P_{\max}$.
4. Use continuity of $P$ and $T$ at $R_c$ and the envelope homology relation to express $P_e$.
5. Combine $P_e\le P_{\max}$ with $a_c^8=(k_BT_c/(\mu_cm_u))^4$ to obtain the bound on $q$.
6. Record the numerical constant obtained from the Schönberg–Chandrasekhar composite models.

## Sources

- M. Schönberg and S. Chandrasekhar, "On the evolution of the main-sequence stars," The Astrophysical Journal 96 (1942), 161–172. DOI: 10.1086/144444. Composite models with isothermal cores and the limiting core mass fraction.
