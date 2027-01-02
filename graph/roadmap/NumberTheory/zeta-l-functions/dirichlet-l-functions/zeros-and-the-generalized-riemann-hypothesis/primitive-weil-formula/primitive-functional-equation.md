# Functional equation of a primitive Dirichlet L-function

Let $q$ be a positive integer and $\chi$ a complex Dirichlet character of conductor $q$ modulo $q$.
Set $\kappa\in\{0,1\}$ by $\chi(-1)=(-1)^\kappa$. Write $\bar\chi$ for the inverse character,
with values $\overline{\chi(n)}$ on units and zero elsewhere. Use the completion without a conductor factor:
for $\eta=\chi$ or $\bar\chi$, let $F_\eta$ be the meromorphic continuation from $\operatorname{Re}s>1$ of

$$
\pi^{-(s+\kappa)/2}\Gamma\!\left(\frac{s+\kappa}{2}\right)
\sum_{n\ge1}\frac{\eta(n)}{n^s}.
$$

Powers of positive real numbers use real logarithms. For $q=1$ the completion is the completed
Riemann zeta function, with the constant term of its Laurent expansion assigned at each of its poles $0$ and $1$.

For every $s\in\mathbb C$,

$$
F_\chi(1-s)=q^{s-1/2}\,\varepsilon_\chi F_{\bar\chi}(s),
\qquad
\varepsilon_\chi=\frac{1}{i^\kappa\sqrt q}\sum_{a=0}^{q-1}\chi(a)e^{2\pi i a/q}.
$$

## Sources

- Mathlib, `Mathlib.NumberTheory.LSeries.DirichletContinuation`, `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`, `DirichletCharacter.completedLFunction`, `DirichletCharacter.gammaFactor` and `DirichletCharacter.rootNumber` (revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- Mathlib, same revision, `Mathlib.NumberTheory.LSeries.RiemannZeta`, `completedRiemannZeta_eq`, for the convention at the poles, with division by zero giving zero.
