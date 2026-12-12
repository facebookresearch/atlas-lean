# Renner: exponential quantum de Finetti theorem

Renner proved that tracing out $k$ subsystems of a symmetric state on $n+k$ subsystems leaves a state close, up to an error decaying exponentially in $k(r+1)/(n+k)$ up to a polynomial factor in $k$, to a mixture of states supported on almost-product subspaces, reducing QKD security against general attacks to collective attacks.

**Theorem (Renner, 2007).** Let $\mathcal{H}$ be a Hilbert space of finite dimension $d$ and let $n, k, r \ge 1$ be integers with $r \le n$. For a unit vector $\sigma \in \mathcal{H}$ let

$$
\mathcal{V}^{n,r}_\sigma(\mathcal{H}) = \mathrm{span}\bigl\{\pi\bigl(|\sigma\rangle^{\otimes(n-r)} \otimes |\psi\rangle\bigr) : \pi \in S_n, \ |\psi\rangle \in \mathcal{H}^{\otimes r}\bigr\} \subseteq \mathcal{H}^{\otimes n},
$$

where $\pi$ permutes the $n$ tensor factors. This is the span of the permutations of vectors that are $\sigma$ on at least $n - r$ factors; it is not the convex hull of the corresponding product states.

1. (Symmetric pure states.) For every unit vector $|\Psi\rangle$ in the symmetric subspace $\mathrm{Sym}^{n+k}(\mathcal{H})$ there is a probability measure $\nu$ on unit vectors $\sigma \in \mathcal{H}$, and for each $\sigma$ a density operator $\omega_\sigma$ supported on $\mathcal{V}^{n,r}_\sigma(\mathcal{H})$, such that

    $$
    \Bigl\| \mathrm{tr}_k |\Psi\rangle\langle\Psi| - \int \omega_\sigma \, d\nu(\sigma) \Bigr\|_1 \le 3\, k^{d} \, e^{-k(r+1)/(n+k)},
    $$

    where $\mathrm{tr}_k$ traces out the last $k$ factors.
2. (Permutation-invariant mixed states.) Let $\rho$ be a permutation-invariant density operator on $\mathcal{H}^{\otimes(n+k)}$. It has a purification $|\Psi\rangle \in \mathrm{Sym}^{n+k}(\mathcal{H} \otimes \mathcal{K})$ with $\mathcal{K} \cong \mathcal{H}$. Applying part 1 to $\mathcal{H} \otimes \mathcal{K}$, of dimension $d^2$, and then tracing out $\mathcal{K}^{\otimes n}$ gives a probability measure $\nu$ on unit vectors $\sigma \in \mathcal{H} \otimes \mathcal{K}$ such that

    $$
    \Bigl\| \mathrm{tr}_k \rho - \int \mathrm{tr}_{\mathcal{K}^{\otimes n}}\, \omega_\sigma \, d\nu(\sigma) \Bigr\|_1 \le 3\, k^{d^2} \, e^{-k(r+1)/(n+k)},
    $$

    with $\omega_\sigma$ supported on $\mathcal{V}^{n,r}_\sigma(\mathcal{H} \otimes \mathcal{K})$. After tracing out $\mathcal{K}$, the prototype $\mathrm{tr}_{\mathcal{K}}|\sigma\rangle\langle\sigma|$ on $\mathcal{H}$ is in general mixed.

The bounds decay exponentially only once the whole exponent is taken into account: they equal $3\exp\bigl(d \ln k - k(r+1)/(n+k)\bigr)$ and $3\exp\bigl(d^2 \ln k - k(r+1)/(n+k)\bigr)$, which are small when $k(r+1)/(n+k)$ is large compared with $d \ln k$, respectively $d^2 \ln k$.

## Expansion

The proof of part 1 decomposes the projector onto $\mathrm{Sym}^{n+k}(\mathcal{H})$ as an integral of the projectors onto $|\sigma\rangle^{\otimes(n+k)}$ against the unitarily invariant measure, a coherent-state resolution of the identity. Measuring the $k$ traced-out factors with the corresponding POVM on $\mathrm{Sym}^k(\mathcal{H})$ selects a prototype $\sigma$. An overlap estimate shows that the post-measurement state on the remaining $n$ factors lies in $\mathcal{V}^{n,r}_\sigma(\mathcal{H})$ up to the stated error. The estimate bounds the weight of symmetric vectors outside the span of vectors that are $\sigma$ on at least $n + k - r$ positions, and the polynomial factor comes from the dimension of $\mathrm{Sym}^k(\mathcal{H})$. Part 2 uses the existence of a symmetric purification of a permutation-invariant state, then monotonicity of the trace norm under partial trace.

Key unstated prerequisites needed before this node is ready for formalization:

- The symmetric subspace, its dimension $\binom{m + d - 1}{d - 1}$, and the resolution of its identity by product vectors $|\sigma\rangle^{\otimes m}$.
- Symmetric purifications of permutation-invariant states.
- Overlap estimates for symmetric vectors with the almost-product subspaces $\mathcal{V}^{n,r}_\sigma$.

## Depends on

- [Trace distance: metric, operational form and contractivity](../../quantum-states-distances-and-entropy/remaining-clauses-of-trace-distance-and-contractivity.md)
- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)

## Proof depends on

- [Trace distance: metric, operational form and contractivity](../../quantum-states-distances-and-entropy/remaining-clauses-of-trace-distance-and-contractivity.md)
- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)

## Sources

- R. Renner, “Symmetry of large physical systems implies independence of subsystems”, *Nature Physics* 3(9) (2007), 645–649, [doi:10.1038/nphys684](https://doi.org/10.1038/nphys684) (Appendix A: Theorem 1 for symmetric pure states with the bound $3 k^d e^{-k(r+1)/(n+k)}$, and Lemma 2 on symmetric purifications in $\mathrm{Sym}^{n+k}(\mathcal{H} \otimes \mathcal{K})$).
