# Short-time solutions of the filtered BBGKY and Boltzmann hierarchies

Let $\beta_0>0$ and $\mu_0\in\mathbb R$. There are $T>0$ and nonincreasing functions $\boldsymbol\beta>0$ and $\boldsymbol\mu$ on $[0,T]$, with initial values $\beta_0$ and $\mu_0$, for which both statements hold:

- Under $N\varepsilon^{d-1}=1$, every $F_N(0)\in\mathbf X_{\varepsilon,\beta_0,\mu_0}$ has a unique filtered BBGKY solution $G_N(t)=(T_s(-t)f_N^{(s)}(t))_{1\le s\le N}$ in $\mathbf X_{\varepsilon,\boldsymbol\beta,\boldsymbol\mu}$, with
  $|||G_N|||_{\varepsilon,\boldsymbol\beta,\boldsymbol\mu}\le2\|F_N(0)\|_{\varepsilon,\beta_0,\mu_0}$.
- Every $F(0)\in\mathbf X_{0,\beta_0,\mu_0}$ has a unique filtered Boltzmann-hierarchy solution $G(t)=(S_s(-t)f^{(s)}(t))_{s\ge1}$ in $\mathbf X_{0,\boldsymbol\beta,\boldsymbol\mu}$ with the analogous factor-two bound.

The construction gives

$$
T\ge C_de^{\mu_0}(1+\beta_0^{1/2})^{-1}
\max_{\beta\in[0,\beta_0]}\beta e^{-\beta}(\beta_0-\beta)^{(d+1)/2}.
$$

For $\beta_0$ large compared with $d$, this is of order $e^{\mu_0}\beta_0^{d/2}$.

## Depends on

- [Maxwellian-weighted spaces for particle hierarchies](maxwellian-weighted-hierarchy-spaces.md): hierarchy solution spaces
- [Filtered hard-sphere BBGKY hierarchy](filtered-hard-sphere-bbgky-hierarchy.md): rigorous microscopic integral equation
- [Hard-sphere Boltzmann hierarchy](hard-sphere-boltzmann-hierarchy.md): limiting integral equation

## Proof depends on

- [Maxwellian bounds for hard-sphere hierarchy collision operators](hard-sphere-hierarchy-collision-operator-bounds.md): contraction estimates

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, official revised Chapter 5, Theorems 6 and 7 and Remark 5.2.5, <https://ems.press/content/book-files/23154>.
