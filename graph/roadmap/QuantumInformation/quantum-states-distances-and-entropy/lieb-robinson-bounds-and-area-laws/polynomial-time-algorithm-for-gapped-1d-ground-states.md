# Polynomial-time randomized algorithm for 1D gapped ground states (LVV)

A randomized classical algorithm finds an MPS approximation $|\Gamma\rangle$ ($|\langle \Omega | \Gamma \rangle| \ge 1 - \eta$) to the unique gapped ground state of a 1D nearest-neighbor Hamiltonian ($0 \le H_i \le I$, gap $\gamma > 0$, ground-state energy $\varepsilon_0$) with probability $\ge 1 - 1/\operatorname{poly}(n)$ in time $n^{c(d, \varepsilon_0, \gamma)}\operatorname{poly}(n/\eta)$, polynomial when $d$, $\gamma$ and $\varepsilon_0$ are constants.

Let $\mathcal{H} = (\mathbb{C}^d)^{\otimes n}$ ($n \ge 2$, $d \ge 2$) and let $H = \sum_{i=1}^{n-1} H_i$ be any nearest-neighbor local Hamiltonian with $0 \le H_i \le I$ having a unique ground state $|\Omega\rangle$ of energy $\varepsilon_0$, separated from excited states by spectral gap $\gamma > 0$ (frustration-freeness is not required).

(Landau–Vazirani–Vidick 2015, theorem in the Methods) For every accuracy parameter $\eta \in (0, 1)$, there exists a randomized classical algorithm running in time

$$
n^{c(d, \varepsilon_0, \gamma)} \cdot \operatorname{poly}\!\left(\frac{n}{\eta}\right),
$$

that with probability at least $1 - 1/\operatorname{poly}(n)$ outputs a matrix product state $|\Gamma\rangle$ of polynomial bond dimension satisfying $|\langle \Omega | \Gamma \rangle| \ge 1 - \eta$, where $c(d, \varepsilon_0, \gamma) = 2^{O(\log^3 d / \gamma) + O(\varepsilon_0 / \gamma)}$. Thus for fixed $d$, constant spectral gap $\gamma = \Omega(1)$ and constant ground-state energy $\varepsilon_0$, the 1D gapped ground-state problem is classically solvable in randomized polynomial time—contrasting with general 1D local Hamiltonians without a constant-gap promise, which are $\mathrm{QMA}$-complete (Aharonov–Gottesman–Irani–Kempe 2007).

## Expansion

- **Viable-set sweep.** Viability is a condition on a global witness: its prefix density operator is supported on the span of the current family, and its overlap with the full ground state is at least one minus the viability error. The viable-set definition and one-site extension give the invariant and the extension step. The gluing bound supplies the energy estimate used in cardinality reduction. The remaining sweep steps are initialization, construction of a low-rank witness at the cut and a boundary-contraction net, the guarantee for cardinality reduction by constrained convex energy minimization over the prefix span with an auxiliary bond space, and the iteration that maintains polynomial cardinality and bond dimension and inverse-polynomial witness error with high probability. The final extraction by energy minimization over the last span also remains to be justified.
- **Overlap amplification and bond-dimension control.** The sampling-operator definition specifies the random operator used by LVV. The remaining guarantees are that the sampled operator approximates the ground-state filter, that its decomposition across the cut permits the viable-set update with polynomial growth in cardinality and bond dimension, and that the update restores inverse-polynomial error. The separate bond-trimming step still needs its overlap and rank bounds for deterministic Schmidt truncation. Convex energy minimization is part of cardinality reduction, not a randomized bond projection. The cited LVV proof does not establish a Chebyshev-filter or randomized bond-projection variant; either variant would require separate justification.

## Depends on

- [Qudit local Hamiltonians, frustration-freeness and spectral gap](qudit-frustration-free-hamiltonian-and-spectral-gap.md)
- [Rényi area law implies efficient matrix product state approximation](area-law-implies-efficient-mps-approximation.md)

## Proof depends on


- [Hastings 1D area law for gapped local Hamiltonians](hastings-1d-area-law-for-gapped-hamiltonians.md)
- [Approximate ground-state projector (AGSP) entanglement bound](approximate-ground-state-projector-and-entanglement-reduction.md)
- [Rényi area law implies efficient matrix product state approximation](area-law-implies-efficient-mps-approximation.md)
- [Viable prefix set for a quantum state](lvv-viable-prefix-set.md)
- [One-site extension preserves viability error](lvv-viable-set-one-site-extension.md)
- [Gluing energy bound from a boundary contraction](lvv-boundary-contraction-gluing.md)
- [LVV sampling approximate ground-state projector](lvv-sampling-agsp.md)

## Sources

- Z. Landau, U. Vazirani and T. Vidick, *A polynomial time algorithm for the ground state of one-dimensional gapped local Hamiltonians*, Nature Physics 11 (2015), 566–569 (full version arXiv:1307.5143v1, Theorem 1). <https://doi.org/10.1038/nphys3345>
- D. Aharonov, D. Gottesman, S. Irani and J. Kempe, *The power of quantum systems on a line*, Proc. 48th Annual IEEE FOCS (2007), 373–383. <https://doi.org/10.1109/focs.2007.46>
