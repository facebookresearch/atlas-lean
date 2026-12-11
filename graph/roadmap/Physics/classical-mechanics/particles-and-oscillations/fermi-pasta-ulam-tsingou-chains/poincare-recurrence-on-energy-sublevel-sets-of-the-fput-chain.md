# Poincaré recurrence on energy sublevel sets of the FPUT chain

For the Fermi–Pasta–Ulam–Tsingou chain with a positive quartic term, almost every phase point of a bounded energy region returns arbitrarily close to itself infinitely often. This is Poincaré recurrence from Liouville's theorem; it gives no return time and does not explain the near recurrence seen in the 1955 computation.

Let $N \ge 1$ and $\alpha, \beta \in \mathbb{R}$ with $\beta > 0$ or $\alpha = \beta = 0$, and let $\varphi_t$ be the flow on $\mathbb{R}^{2N}$ of the [Fermi–Pasta–Ulam–Tsingou chain](fermi-pasta-ulam-tsingou-chain.md), defined for all $t \in \mathbb{R}$. For $E \in \mathbb{R}$ let $K_E = \{ (q, p) : H(q, p) \le E \}$ and let $\lambda$ be Lebesgue measure on $\mathbb{R}^{2N}$.

1. $K_E$ is compact, $\varphi_t(K_E) = K_E$ for every $t$, and $\varphi_t$ preserves $\lambda$.
2. For every measurable $A \subseteq K_E$, $\lambda$-almost every $x \in A$ has $\varphi_k(x) \in A$ for infinitely many positive integers $k$.
3. For $\lambda$-almost every $x \in \mathbb{R}^{2N}$, $\liminf_{k \to \infty} |\varphi_k(x) - x| = 0$ over positive integers $k$.

The theorem holds for every such chain, harmonic or not, and for the harmonic chain it follows from quasi-periodicity alone; it says nothing about how long a return takes. The near return of energy to the lowest mode observed numerically after about $157$ periods of that mode is a different phenomenon, connected in the later literature with the closeness of the chain to integrable lattices and with the soliton dynamics of a continuum limit (Zabusky and Kruskal, 1965). For $N \ge 2$ and the $\alpha$-chain with $\alpha \neq 0$ the sets $K_E$ are unbounded, since $H(q, 0)$ is unbounded below along the line $q_1 = s$, $q_2 = 2s$, and the theorem does not apply as stated. For $N = 1$ the cubic terms cancel, $H = \tfrac12 p_1^2 + q_1^2 + \tfrac{\beta}{2} q_1^4$, and the $\alpha$-chain is a harmonic oscillator whose sets $K_E$ are compact (ellipses for $E > 0$), although it is outside the hypotheses as stated.

## Depends on

- [Fermi–Pasta–Ulam–Tsingou chain](fermi-pasta-ulam-tsingou-chain.md)

## Proof depends on

- [Fermi–Pasta–Ulam–Tsingou chain](fermi-pasta-ulam-tsingou-chain.md)
- [Liouville's theorem for Hamiltonian flows](../../hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md): the time-one map preserves phase volume.
- [Poincaré recurrence theorem](../../../../Dynamics/ergodic-theory/ae-frequently-mem-of-mem.md)
## Expansion

This node is to be broken down. Part 1: compactness and invariance of $K_E$ come from the coercivity and conservation of $H$ on the chain page; preservation of $\lambda$ is Liouville's theorem, from the vanishing divergence of a Hamiltonian vector field and the Jacobian formula $\frac{d}{dt} \det D\varphi_t = (\operatorname{div} X_H) \det D\varphi_t$. Part 2: the time-one map $\varphi_1$ restricted to $K_E$ preserves the finite measure $\lambda|_{K_E}$, so the [Poincaré recurrence theorem](../../../../Dynamics/ergodic-theory/ae-frequently-mem-of-mem.md) applies. Part 3: apply part 2 to the countably many sets $A = K_E \cap B$ with $E \in \mathbb{N}$ and $B$ a rational ball, and discard the countable union of exceptional null sets. The remaining step to isolate is global existence of the Hamiltonian flow on compact energy sublevels. One can then use the linked phase-volume theorem for the measure-preserving step and the time-one map for recurrence.

## Sources

- H. Poincaré, "Sur le problème des trois corps et les équations de la dynamique", *Acta Mathematica* 13 (1890), 1–270, published by chapter; Chapter II, "Théorie des invariants intégraux", 46–88. [doi:10.1007/BF02392508](https://doi.org/10.1007/BF02392508)
- E. Fermi, J. Pasta and S. Ulam, "Studies of Nonlinear Problems. I", Los Alamos Scientific Laboratory report LA-1940 (May 1955); title page: work done by Fermi, Pasta, Ulam and Tsingou. [doi:10.2172/4376203](https://doi.org/10.2172/4376203)
- N. J. Zabusky and M. D. Kruskal, "Interaction of 'Solitons' in a Collisionless Plasma and the Recurrence of Initial States", *Physical Review Letters* 15 (1965), 240–243. [doi:10.1103/PhysRevLett.15.240](https://doi.org/10.1103/PhysRevLett.15.240)
- G. P. Berman and F. M. Izrailev, "The Fermi–Pasta–Ulam problem: Fifty years of progress", *Chaos* 15 (2005), 015104. [doi:10.1063/1.1855036](https://doi.org/10.1063/1.1855036)
