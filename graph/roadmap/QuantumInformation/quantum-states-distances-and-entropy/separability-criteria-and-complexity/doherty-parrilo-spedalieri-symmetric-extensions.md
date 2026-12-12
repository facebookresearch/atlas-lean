# Doherty–Parrilo–Spedalieri: symmetric extensions give a complete hierarchy of separability tests

Doherty, Parrilo and Spedalieri showed that a bipartite state is separable if and only if it has a symmetric extension to $k$ copies of one subsystem for every $k$; separable states even have Bose-symmetric PPT extensions, each level is a semidefinite feasibility problem, and every entangled state fails some finite level.

**Theorem (Doherty–Parrilo–Spedalieri, 2004).** Let $\rho_{AB}$ be a density operator on $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$, and for $k \ge 1$ let $B_1, \dots, B_k$ be copies of $B$. A $k$-extension of $\rho_{AB}$ is a density operator $\tilde\rho$ on $A \otimes B_1 \otimes \cdots \otimes B_k$ with $\mathrm{tr}_{B_2 \cdots B_k}\tilde\rho = \rho_{AB}$ (identifying $B_1$ with $B$). It is *symmetric* if it is invariant under every permutation of $B_1, \dots, B_k$, and *Bose-symmetric* if moreover its support lies in $A \otimes \mathrm{Sym}^k(\mathbb{C}^{d_B})$. It is *PPT* if its partial transposes on the subsystems $B_{j+1} \cdots B_k$ are positive semidefinite for $j = 0, \dots, k-1$, equivalently with respect to the cuts $A B_1 \cdots B_j \,|\, B_{j+1} \cdots B_k$; by permutation symmetry and invariance of positivity under full transposition these cover all inequivalent bipartitions, and for $k = 1$ the single condition ($j = 0$) is the PPT test for the cut $A | B_1$. Then:

(a) If $\rho_{AB}$ is separable, then for every $k \ge 1$ it has a Bose-symmetric PPT $k$-extension.

(b) If $\rho_{AB}$ has a symmetric $k$-extension for every $k \ge 1$ (no PPT condition required), then $\rho_{AB}$ is separable.

Consequently the following are equivalent: $\rho_{AB}$ is separable; it has a Bose-symmetric PPT $k$-extension for every $k$; it has a symmetric $k$-extension for every $k$. For each $k$, existence of a symmetric (or Bose-symmetric, PPT) $k$-extension is a semidefinite feasibility problem, and every entangled state fails it for some finite $k$.

## Expansion

For (a), write the separable state with pure product terms, $\rho_{AB} = \sum_i p_i \,|\psi_i\rangle\langle\psi_i| \otimes |\phi_i\rangle\langle\phi_i|$, and take $\tilde\rho = \sum_i p_i \,|\psi_i\rangle\langle\psi_i| \otimes (|\phi_i\rangle\langle\phi_i|)^{\otimes k}$: each $|\phi_i\rangle^{\otimes k}$ lies in the symmetric subspace and every partial transpose of a product of pure states is again positive. A decomposition with mixed factors $\beta_i$ does not suffice for Bose symmetry, since $\beta_i^{\otimes k}$ is permutation invariant but need not be supported on the symmetric subspace; for example $(I/2)^{\otimes 2}$ has weight on the singlet. For (b), the source follows Fannes–Lewis–Verbeure and Raggio–Werner: from extensions for all $k$ it builds, for strictly positive operators $b$ on $B$, exchangeable families of states on copies of $A$ via $\mathrm{tr}_B[(I \otimes b)\tilde\rho]$, applies the quantum de Finetti theorem for exchangeable sequences to write them as integrals of product states with a unique probability measure, and uses this uniqueness and linearity in $b$ to express $\rho_{AB}$ as an integral of product states, hence separable. A finite level that fails yields an entanglement witness by semidefinite duality.

Key unstated prerequisites needed before this node is ready for formalization:

- Separable states, partial transposes and the symmetric subspace $\mathrm{Sym}^k(\mathbb{C}^{d_B})$.
- The quantum de Finetti theorem for exchangeable (infinitely extendible) sequences of finite-dimensional states, with uniqueness of the de Finetti measure.
- Semidefinite programming feasibility and duality.

## Depends on

- [Separable states: convexity, entangled mixed states and Schmidt rank one](../remaining-clauses-of-separable-states.md)
- [Peres PPT necessary condition](../peres-ppt-necessary-condition.md)

## Proof depends on

- [Separable states: convexity, entangled mixed states and Schmidt rank one](../remaining-clauses-of-separable-states.md)
- [Peres PPT necessary condition](../peres-ppt-necessary-condition.md)

## Sources

- A. C. Doherty, P. A. Parrilo and F. M. Spedalieri, “Complete family of separability criteria”, *Physical Review A* 69(2) (2004), 022308, [doi:10.1103/physreva.69.022308](https://doi.org/10.1103/physreva.69.022308) (Section II for PPT symmetric extensions, Section IV for the Bose-symmetric extension of separable states, Theorem 1 (Completeness) for symmetric extensions for all $k$; the paper extends copies of $A$ rather than $B$, which is equivalent by relabelling).
