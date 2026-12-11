# Kramers–Wannier duality as a non-invertible Ising defect on the spin chain

On a periodic $L$-site transverse-field Ising spin chain at the self-dual point $h = 1$, the lattice Kramers–Wannier operator $\mathsf{D}$ commutes with the Hamiltonian, satisfies $\eta \mathsf{D} = \mathsf{D} \eta = \mathsf{D}$ and $\mathsf{D}^2 = \frac{1}{2}(I + \eta) T$, and has a $2^{L-1}$-dimensional kernel, realizing the non-invertible Ising duality defect.

Let $L \ge 2$ and consider the tensor-product Hilbert space $\mathcal{H} = (\mathbb{C}^2)^{\otimes L}$ with computational $Z$-basis $\{|s_1, \dots, s_L\rangle : s_j \in \{0, 1\}\}$ ($Z_j |s\rangle = (-1)^{s_j} |s\rangle$, $X_j$ flipping bit $j$, periodic indexing $j + L \equiv j$). The **transverse-field Ising chain Hamiltonian** at coupling $h \in \mathbb{R}$ is

$$
H_{\mathrm{TFIM}}(h) = -\sum_{j=1}^L \bigl(Z_j Z_{j+1} + h X_j\bigr),
$$

with global $\mathbb{Z}/2$ spin-flip symmetry $\eta = \prod_{j=1}^L X_j$ ($\eta^2 = I$) and unitary one-site lattice translation $T$ ($T O_j T^{-1} = O_{j+1}$). Following the normalization of Seiberg–Shao (Section 6, eqs. (6.6)–(6.11), up to the sitewise Hadamard swap $X_j \leftrightarrow Z_j$), define the **lattice Kramers–Wannier operator** $\mathsf{D} \in \operatorname{End}(\mathcal{H})$ in the $Z$-basis by

$$
\langle t_1, \dots, t_L | \mathsf{D} | s_1, \dots, s_L \rangle = \frac{1}{2^{(L+1)/2}} (-1)^{\sum_{j=1}^L s_j (t_j + t_{j+1})}.
$$

**Theorem (Lattice Ising non-invertible symmetry algebra).**

1. **Duality intertwining and exact symmetry at criticality:** For every site $j \in \{1, \dots, L\}$,

$$
\mathsf{D} \, Z_j Z_{j+1} = X_{j+1} \, \mathsf{D}, \qquad \mathsf{D} \, X_j = Z_j Z_{j+1} \, \mathsf{D}.
$$

In particular, at the self-dual point $h = 1$, $[\mathsf{D}, H_{\mathrm{TFIM}}(1)] = 0$.
2. **Non-invertible fusion algebra with lattice translation:** The operators $I, \eta, \mathsf{D}$ obey

$$
\eta^2 = I, \qquad \eta \mathsf{D} = \mathsf{D} \eta = \mathsf{D}, \qquad \mathsf{D}^2 = \frac{1}{2}(I + \eta) T, \qquad \mathsf{D}^\dagger \mathsf{D} = \mathsf{D} \mathsf{D}^\dagger = \frac{1}{2}(I + \eta),
$$

realizing the [Ising fusion rules](../fusion-and-modular-tensor-categories/ising-fusion-category-and-quantum-dimensions.md) on the lattice up to the translation operator $T$ (rescaling $\mathsf{D}$ by $\sqrt{2}$ recovers the integer fusion coefficient $1 + \eta$).
3. **Non-invertibility:** The kernel $\ker(\mathsf{D}) = \{|\psi\rangle \in \mathcal{H} : \eta |\psi\rangle = -|\psi\rangle\}$ has dimension $2^{L-1} \ge 2$, so $\mathsf{D}$ is not invertible (matching the [non-invertibility bound](non-invertible-symmetry-quantum-dimension-criterion.md) $d_\sigma = \sqrt{2} > 1$).

## Depends on

- [Ising fusion ring, quantum dimensions, and non-invertibility](../fusion-and-modular-tensor-categories/ising-fusion-category-and-quantum-dimensions.md)
- [Quantum-dimension lower bound for topological defect lines](non-invertible-symmetry-quantum-dimension-criterion.md)
- [Anyonic spin chains and matrix product operator symmetry algebras](fusion-category-symmetries-on-spin-chains.md)

## Proof depends on

- [Ising fusion ring, quantum dimensions, and non-invertibility](../fusion-and-modular-tensor-categories/ising-fusion-category-and-quantum-dimensions.md)
- [Quantum-dimension lower bound for topological defect lines](non-invertible-symmetry-quantum-dimension-criterion.md)
- [Anyonic spin chains and matrix product operator symmetry algebras](fusion-category-symmetries-on-spin-chains.md)

## Informally uses

- [Kramers–Wannier duality](../../../StatisticalMechanics/exact-solutions/kramers-wannier-duality/ising-z-self-dual-of-edge-crossing.md)

## Sources

- [N. Seiberg, S.-H. Shao, *Majorana chain and Ising model – (non-invertible) translations, anomalies, and emanant symmetries*, SciPost Phys. 16 (2024), 064, Section 6, eqs. (6.6)–(6.11)](https://doi.org/10.21468/SciPostPhys.16.3.064)
- [N. Seiberg, S. Seifnashri, S.-H. Shao, *Non-invertible symmetries and LSM-type constraints on a tensor product Hilbert space*, SciPost Phys. 16 (2024), 154, eqs. (1.4) and (2.65)](https://doi.org/10.21468/scipostphys.16.6.154)
