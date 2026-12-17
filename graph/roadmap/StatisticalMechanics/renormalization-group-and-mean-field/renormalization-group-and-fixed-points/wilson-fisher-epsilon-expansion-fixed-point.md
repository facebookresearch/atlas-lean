# Wilson–Fisher fixed point and one-loop epsilon-expansion

In $d = 4 - \epsilon$ dimensions ($\epsilon > 0$ small), the one-loop momentum-shell RG flow of $O(N)$ $\phi^4$ theory develops an infrared-stable Wilson–Fisher fixed point $u^* = \frac{48\pi^2}{N+8}\epsilon + O(\epsilon^2)$ with non-mean-field exponents $\nu$ and $\gamma$.

Consider the $O(N)$-symmetric $\phi^4$ theory with interaction $\frac{u}{4!} (\|\phi\|_2^2)^2$ in formal dimension $d = 4 - \epsilon$ ($\epsilon > 0$ small, $N \ge 1$) with momentum cutoff $\Lambda = 1$. Define the surface-area factor $K_d = S_{d-1} / (2\pi)^d$ (with $K_4 = 1 / (8\pi^2)$).

**Theorem (Wilson–Fisher, 1972; one-loop RG flow).** Under infinitesimal momentum-shell integration $b = e^{\ell}$ ($\ell \ge 0$), the one-loop perturbative RG differential equations for the dimensionless couplings $(r, u)$ are

$$
\frac{dr}{d\ell} = 2 r + \frac{N + 2}{6}\, K_d\, \frac{u}{1 + r},
\qquad
\frac{du}{d\ell} = \epsilon\, u - \frac{N + 8}{6}\, K_d\, \frac{u^2}{(1 + r)^2}.
$$

For small $\epsilon > 0$:

1. (Wilson–Fisher fixed point.) Besides the unstable Gaussian fixed point $(0, 0)$, the one-loop flow admits a unique nontrivial fixed point $(r^*, u^*)$ with $u^* > 0$:

$$
u^* = \frac{6}{(N + 8)\, K_4}\, \epsilon + O(\epsilon^2) = \frac{48\pi^2}{N + 8}\, \epsilon + O(\epsilon^2),
\qquad
r^* = -\frac{N + 2}{2(N + 8)}\, \epsilon + O(\epsilon^2).
$$

2. (Stability and one-loop critical exponents.) Linearizing the one-loop flow around $(r^*, u^*)$ gives one irrelevant eigenvalue $y_u^{\mathrm{WF}} = -\epsilon + O(\epsilon^2) < 0$ (stabilizing the fixed point on the critical surface) and thermal eigenvalue $y_t^{\mathrm{WF}} = 2 - \frac{N + 2}{N + 8}\epsilon + O(\epsilon^2)$. Setting $\nu := 1 / y_t^{\mathrm{WF}}$ and, at one loop, $\gamma := 2\nu$,

$$
\nu = \frac{1}{2} + \frac{N + 2}{4(N + 8)}\, \epsilon + O(\epsilon^2),
\qquad
\gamma = 1 + \frac{N + 2}{2(N + 8)}\, \epsilon + O(\epsilon^2).
$$

## Remarks

- *Identification with the model's exponents (attributed; a perturbative result).* Reading $\nu$ and $\gamma$ above as the critical exponents of the $O(N)$ model in $d = 4 - \epsilon$, together with $\eta = O(\epsilon^2)$ (the anomalous dimension vanishes at one loop and is not a quantity of the $(r, u)$ flow), is the $\epsilon$-expansion result for the interacting theory, due to Wilson and Fisher.

## Depends on

- [First-order momentum-shell recursion relations of the Landau–Ginzburg Hamiltonian](first-order-momentum-shell-recursion-relations.md): momentum-shell RG setup
- [Linearized first-order RG and the stability of the Gaussian fixed point](gaussian-fixed-point-linearized-first-order-rg.md): dimensions $y_r = 2$, $y_u = 4 - d$ at the Gaussian fixed point

## Proof depends on

- [First-order momentum-shell recursion relations of the Landau–Ginzburg Hamiltonian](first-order-momentum-shell-recursion-relations.md): shell Gaussian integration and the first-order (tadpole) contraction

## Expansion

Expand into: (1) Wick's theorem and combinatorial symmetry factors $(N+2)/6$ (tadpole) and $(N+8)/6$ (four-point bubble) for the $O(N)$ $\phi^4$ vertex; (2) exact one-loop shell integral evaluation in $d = 4 - \epsilon$ giving the differential RG beta functions; (3) rigorous analysis of the fixed point $(r^*, u^*)$ and Jacobian eigenvalues to $O(\epsilon)$; (4) constructive non-perturbative realization of the infrared fixed point in fractional long-range $\phi^4$ models (Brydges–Mitter–Scoppola, 2003).

## Sources

- K. G. Wilson and M. E. Fisher, "Critical exponents in 3.99 dimensions", *Physical Review Letters* 28 (1972), 240–243, [doi:10.1103/PhysRevLett.28.240](https://doi.org/10.1103/PhysRevLett.28.240).
- K. G. Wilson and J. Kogut, "The renormalization group and the $\epsilon$ expansion", *Physics Reports* 12 (1974), 75–199, §8, [doi:10.1016/0370-1573(74)90023-4](https://doi.org/10.1016/0370-1573(74)90023-4).
- J. Cardy, *Scaling and Renormalization in Statistical Physics*, Cambridge University Press, 1996, Chapter 5, §5.3, [doi:10.1017/CBO9781316036440](https://doi.org/10.1017/CBO9781316036440).
