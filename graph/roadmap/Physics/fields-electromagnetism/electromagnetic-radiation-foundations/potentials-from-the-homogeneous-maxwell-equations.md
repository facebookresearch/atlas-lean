# Fields obeying the homogeneous Maxwell equations on all of space and time have potentials

On $\mathbb R \times \mathbb R^3$, smooth fields with $\nabla\cdot B = 0$ and $\nabla\times E = -\partial_t B$ are of the form $E = -\nabla\phi - \partial_t A$, $B = \nabla\times A$; on a region that is not star-shaped this can fail even when the region is simply connected, as for a magnetic monopole field on $\mathbb R^3 \setminus \{0\}$.

Let $n \ge 2$ and $E, B : \mathbb R \times \mathbb R^3 \to \mathbb R^3$ be of class $C^n$, with

$$\nabla\cdot B = 0, \qquad \nabla\times E + \frac{\partial B}{\partial t} = 0$$

everywhere. Then there are $\phi \in C^{n-1}(\mathbb R \times \mathbb R^3)$ and $A \in C^{n-1}(\mathbb R \times \mathbb R^3; \mathbb R^3)$ with

$$E = -\nabla\phi - \frac{\partial A}{\partial t}, \qquad B = \nabla\times A .$$

Any two such pairs differ by a gauge transformation $(\phi - \partial_t\chi,\ A + \nabla\chi)$ with $\chi$ of class $C^{n-1}$, up to adding a function of $t$ alone to $\phi$ and correcting $\chi$ accordingly. The converse holds on every domain: potentials of class $C^2$ give fields obeying both equations.

The global statement uses that $\mathbb R^3$ is star-shaped, and holds with the same proof on $\mathbb R \times \Omega$ for every star-shaped open $\Omega \subseteq \mathbb R^3$. Simple connectivity is not enough: it makes curl-free fields gradients, but a divergence-free field need not be a curl when the second de Rham cohomology of the region is nonzero. On the simply connected region $U = \mathbb R^3 \setminus \{0\}$, the static field $B(x) = g\,x/|x|^3$ with $g \ne 0$ has $\nabla\cdot B = 0$ on $U$, but no $C^1$ field $A$ on $U$ has $\nabla\times A = B$, because the flux of $B$ through the unit sphere is $4\pi g \ne 0$ while the flux of a curl through a closed surface in $U$ vanishes. On any open set, potentials exist locally, on every ball contained in it, since balls are star-shaped.

## Depends on

None.

## Proof depends on

None.

## Expansion

Choose $A$ with $\nabla\times A = B$ at each time, jointly of class $C^{n-1}$ in $(t, x)$, by the Poincaré lemma for divergence-free fields on $\mathbb R^3$ (the radial homotopy formula) applied with $t$ as a parameter. A primitive chosen separately at each fixed time is not enough: $\partial_t A$ must exist, so the construction has to be regular in $t$, as the homotopy formula is. Then $\nabla\times(E + \partial_t A) = 0$, and the Poincaré lemma for curl-free fields gives $E + \partial_t A = -\nabla\phi$. Two pairs of potentials differ by a curl-free $\Delta A = \nabla\chi$, and then $\Delta\phi = -\partial_t\chi$ up to a function of $t$. A complete version states both directions, the gauge freedom and the counterexample, and records the loss of one derivative or shows that none is lost; the counterexample needs the vanishing flux of a curl through the unit sphere, a consequence of the Kelvin–Stokes theorem on the two hemispheres.

## Sources

- D. Tong, *Lectures on Electromagnetism*, University of Cambridge, [Section 5, “Electromagnetism and Relativity”](https://www.damtp.cam.ac.uk/user/tong/em/em4.pdf), Section 5.3, “Gauge potentials and the electromagnetic tensor”.
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 18-6, Eqs. (18.16)–(18.20); free online edition, California Institute of Technology, [Chapter 18](https://www.feynmanlectures.caltech.edu/II_18.html).
