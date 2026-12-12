# Goldstone's theorem on spontaneous symmetry breaking

When a continuous symmetry group $G$ is broken to the stabilizer $H$ of a vacuum, there are massless modes. Classically, the Hessian of an invariant potential at a minimum has at least $\dim G - \dim H$ zero eigenvalues. In local relativistic quantum field theory, a conserved current whose charge does not annihilate the vacuum forces massless states into the energy-momentum spectrum.

**Classical (Hessian) form.** Let $G$ be a Lie group with Lie algebra $\mathfrak{g}$, let $\rho : G \to \mathrm{GL}(\mathcal{V})$ be a smooth representation on a finite-dimensional real vector space $\mathcal{V}$, and let $V : \mathcal{V} \to \mathbb{R}$ be a $C^2$ function with $V(\rho(g)\phi) = V(\phi)$ for all $g \in G$ and $\phi \in \mathcal{V}$. Let $\phi_0 \in \mathcal{V}$ be a critical point of $V$ (for instance a minimum), let $H = \{g \in G : \rho(g)\phi_0 = \phi_0\}$ be its stabilizer, a closed subgroup with Lie algebra $\mathfrak{h} = \{X \in \mathfrak{g} : d\rho(X)\phi_0 = 0\}$, and let $\operatorname{Hess} V(\phi_0)$ be the symmetric bilinear form of second derivatives of $V$ at $\phi_0$. Then:

1. $d\rho(X) \phi_0 \in \ker \operatorname{Hess} V(\phi_0)$ for every $X \in \mathfrak{g}$, where the kernel is $\{u \in \mathcal{V} : \operatorname{Hess} V(\phi_0)(u, w) = 0 \text{ for all } w\}$;
2. $\dim \ker \operatorname{Hess} V(\phi_0) \ge \dim \{ d\rho(X)\phi_0 : X \in \mathfrak{g} \} = \dim G - \dim H$, the dimension of the orbit $G \cdot \phi_0$.

For a Lagrangian $\tfrac12 \partial_\mu \phi \cdot \partial^\mu \phi - V(\phi)$ expanded about a minimum $\phi_0$, the squared masses of the small oscillations are the eigenvalues of $\operatorname{Hess} V(\phi_0)$ with respect to a $G$-invariant inner product, so at least $\dim G - \dim H$ of them vanish (the Goldstone bosons).

**Quantum field theory form (Goldstone–Salam–Weinberg 1962; Kastler–Robinson–Swieca 1966).** Let $(\mathcal{H}, U, \Omega, \mathcal{D}, \{\phi_j\})$ be a [Wightman quantum field theory](../axiomatic-and-constructive-qft/wightman-axioms-for-quantum-fields.md) on $\mathbb{R}^{1,3}$, with metric $\eta = \operatorname{diag}(+1, -1, -1, -1)$. Assume:

- **Conserved current:** a vector field $j^\mu$ of the theory, Lorentz covariant as a four-vector, local with respect to all fields, with $\partial_\mu j^\mu = 0$ as an operator-valued distribution;
- **Broken symmetry:** a polynomial $A$ in smeared fields $\phi_j(g)$ with test functions $g \in C_c^\infty(\mathbb{R}^4)$ (so $A$ is localized in a bounded region) such that, for test functions $f_R(\mathbf{x}) = f(\mathbf{x}/R)$ with $f \in C_c^\infty(\mathbb{R}^3)$ equal to $1$ near $0$ and $\alpha \in C_c^\infty(\mathbb{R})$ with $\int \alpha = 1$, the limit $\lim_{R \to \infty} \langle \Omega, [j^0(\alpha \otimes f_R), A]\, \Omega \rangle$ exists and is nonzero.

Then the Fourier transform of the tempered distribution $x \mapsto \langle \Omega, j^\mu(x) A\, \Omega \rangle$, which is supported in the closed forward cone $\overline{V}_+$, contains a nonzero term proportional to $p^\mu\, \theta(p^0)\, \delta(p \cdot p)$. Consequently the joint spectrum of the energy-momentum operators $P^\mu$ contains the punctured forward light cone $\{p : p \cdot p = 0,\ p^0 > 0\}$: the theory has massless states, and it has no mass gap.

## Depends on

- [Gårding–Wightman axioms for relativistic quantum fields](../axiomatic-and-constructive-qft/wightman-axioms-for-quantum-fields.md)

## Proof depends on

- [Gårding–Wightman axioms for relativistic quantum fields](../axiomatic-and-constructive-qft/wightman-axioms-for-quantum-fields.md)

## Sources

- J. Goldstone, A. Salam and S. Weinberg, "Broken symmetries", *Physical Review* 127 (1962), 965–970. https://doi.org/10.1103/PhysRev.127.965
- J. Goldstone, "Field theories with 'superconductor' solutions", *Il Nuovo Cimento* 19 (1961), 154–164.
- D. Kastler, D. W. Robinson and A. Swieca, "Conserved currents and associated symmetries; Goldstone's theorem", *Communications in Mathematical Physics* 2 (1966), 108–120.
- S. Weinberg, *The Quantum Theory of Fields, Vol. II: Modern Applications*, Cambridge University Press, 1996. https://doi.org/10.1017/CBO9781139644174, §19.2 (Goldstone bosons, including the counting $\dim G - \dim H$ from the potential).
- F. Strocchi, *Symmetry Breaking*, Lecture Notes in Physics 643, Springer, 2005 (rigorous Goldstone theorem for local relativistic fields).
