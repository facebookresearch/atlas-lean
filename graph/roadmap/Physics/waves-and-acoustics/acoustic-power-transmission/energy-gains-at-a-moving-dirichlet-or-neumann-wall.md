# Reflected pulse energy at a moving Dirichlet or spatial Neumann wall

Let $c>0$ and let the wall $x=b(t)$ be $C^2$ on the whole time line with $\sup_t |b'(t)|<c$. For the wave equation $u_{tt}=c^2u_{xx}$ on $x>b(t)$ write the incident and reflected displacement profiles as $F(t+x/c)$ and $G(t-x/c)$. Take a real $C^2$ incident profile with nonzero compactly supported derivative. Define $a(t)=t+b(t)/c$, $d(t)=t-b(t)/c$ and

$$
 K(a(t))=\frac{1+b'(t)/c}{1-b'(t)/c}.
$$

For the same incident pulse compare a moving **Dirichlet wall**, $u(b(t),t)=0$, and a **spatial Neumann wall**, $u_x(b(t),t)=0$ (not a space-time conormal condition). Their reflected-to-incident energy ratios are respectively

$$
 \frac{E_D}{E_{\rm in}}=\frac{\int_{\mathbb R}K(s)|F'(s)|^2\,ds}{\int_{\mathbb R}|F'(s)|^2\,ds},\qquad
 \frac{E_N}{E_{\rm in}}=\frac{\int_{\mathbb R}K(s)^{-1}|F'(s)|^2\,ds}{\int_{\mathbb R}|F'(s)|^2\,ds}.
$$

Here the incident energy is taken before reflection and the outgoing energy after reflection. Their product as ratios is at least one, with equality exactly when $K$ is constant almost everywhere for the incident energy weight. In particular, for constant wall velocity $v$ the gains are $(c+v)/(c-v)$ and its reciprocal. The sharp lower and upper bounds over all incident pulses are the infimum and supremum of the corresponding weight, not a universal bound of one.

## Depends on

- [Wave Energy](../../../Analysis/partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-energy.md): use energy density $(u_t^2+c^2u_x^2)/2$ and integrate it over the half-line to the right of the wall.
- [Continuous derivatives up to the boundary](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): the boundary quantities are evaluated as continuous traces of the displayed smooth profiles. Dirichlet fixes a value along the moving path; spatial Neumann fixes a partial derivative at the path.

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](../../../Analysis/partial-differential-equations/wave-equation-on-the-line/d-alembert-s-formula.md): the two characteristic profiles solve the homogeneous equation. Both $a,d$ are increasing diffeomorphisms of the real line, since their derivatives have a common positive lower bound. The Dirichlet law gives $G(d(t))=-F(a(t))$, hence $G^\prime(d(t))=-K(a(t))F^\prime(a(t))$. The spatial derivative law instead gives $G^\prime(d(t))=F^\prime(a(t))$, because the two characteristic derivatives with respect to $x$ have opposite signs. Any additive constant in the latter profile leaves its energy unchanged.
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the energy density of the sum is $(F^\prime)^2+(G^\prime)^2$ as the two cross terms cancel. At fixed $t$, its integral equals $c\int_{a(t)}^\infty|F^\prime(s)|^2\,ds+c\int_{-\infty}^{d(t)}|G^\prime(q)|^2\,dq$. Compact support and the profile law give the incident and outgoing energies $c\int|F^\prime|^2$ and $c\int|G^\prime|^2$ at sufficiently early and late times. Substitution $s=a(t)$, $q=d(t)$ has $dq=ds/K(s)$. Squaring the two reflection laws thus gives one power of $K$ rather than two in the Dirichlet energy, and the reciprocal weight in the Neumann energy.
- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): normalize the input energy weight to a probability measure. Apply Cauchy–Schwarz to $\sqrt K$ and its reciprocal: equality is precisely proportionality of these two positive functions on the weighted support. The bounds by the infimum and supremum follow by averaging; to approach either extreme choose the derivative of a smooth bump profile supported in a small neighborhood where the continuous weight is close to that extreme.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=82), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6, Example 2.6.6, (2.6.21)–(2.6.27), printed pp. 72–73. Ivrii solves a speed-three wave at the straight spatial Neumann wall $x=-t$ by tracing the two profiles. Here compactly supported pulse derivatives replace its sinusoidal data. The variable-wall energy formulas, the Dirichlet comparison, and their sharp weighted bounds are deductions.
