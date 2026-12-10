# AKLT spin-1 chain as an exact injective MPS with spectral gap

The Affleck–Kennedy–Lieb–Tasaki (AKLT) spin-$1$ chain $H_{\mathrm{AKLT}} = \sum_k P^{(2)}_{k, k+1}$ is the exact frustration-free parent Hamiltonian of a bond-dimension-$2$ injective MPS with transfer eigenvalues $\{1, -1/3, -1/3, -1/3\}$, giving correlation length $\xi = 1/\ln 3$, a unique gapped ground state on every ring ($N \ge 3$), and four-fold edge degeneracy on an open chain.

Let each site of an $N$-site chain carry a spin-$1$ Hilbert space $\mathbb{C}^3$ with basis $\{|+1\rangle, |0\rangle, |-1\rangle\}$ and spin-$1$ operators $\mathbf{S} = (S^x, S^y, S^z)$ ($\mathbf{S}^2 = 2I$). On any adjacent pair $(k, k+1)$, the orthogonal projector onto the total spin-$2$ subspace (dimension $5$ inside $\mathbb{C}^3 \otimes \mathbb{C}^3 = \mathbb{C}^5 \oplus \mathbb{C}^3 \oplus \mathbb{C}^1$) is

$$
P^{(2)}_{k, k+1} = \frac{1}{3} I + \frac{1}{2}\,\mathbf{S}_k \cdot \mathbf{S}_{k+1} + \frac{1}{6}\,(\mathbf{S}_k \cdot \mathbf{S}_{k+1})^2.
$$

Define the $2 \times 2$ right-canonical MPS matrices

$$
A^{[+1]} = \sqrt{\frac{2}{3}}\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}, \qquad A^{[0]} = \sqrt{\frac{1}{3}}\begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix}, \qquad A^{[-1]} = \sqrt{\frac{2}{3}}\begin{pmatrix} 0 & 0 \\ -1 & 0 \end{pmatrix}.
$$

(Affleck–Kennedy–Lieb–Tasaki 1987, 1988)

**(1) Exact injective MPS ground state.** The matrices $\{A^{[s]}\}$ satisfy $\sum_{s} A^{[s]} (A^{[s]})^\dagger = I_2$ and are injective at length $L = 2$ (their two-site products span $M_2(\mathbb{C})$), and the four-dimensional subspace $\mathcal{S}_2 = \operatorname{im}(\Gamma_2)$ equals the orthogonal complement $\operatorname{ker}(P^{(2)})$ (spin-$0 \oplus$ spin-$1$). Hence $H_{\mathrm{AKLT}} = \sum_{k=1}^{N} P^{(2)}_{k, k+1}$ is the exact parent Hamiltonian of this MPS: it is frustration-free, has unique ground state $|\psi_N^{\mathrm{AKLT}}\rangle$ on every periodic ring $N \ge 3$, and has a four-dimensional ground-state manifold on every open chain $N \ge 2$ (corresponding to two free spin-$1/2$ edge degrees of freedom).

**(2) Exact correlations and spectral gap.** The transfer operator $\mathbb{E}(X) = \sum_s A^{[s]} X (A^{[s]})^\dagger$ has exact eigenvalues $\{1, -1/3, -1/3, -1/3\}$ on $\{I, X, Y, Z\}$, yielding in the thermodynamic limit $N \to \infty$ exact exponential spin–spin correlation decay $\langle S^z_1 S^z_{1+r} \rangle = \frac{4}{3}(-1/3)^r$ ($r \ge 1$) with correlation length $\xi = 1/\ln 3$, and $H_{\mathrm{AKLT}}$ has a uniform strictly positive spectral gap $\gamma > 0$ independent of $N$.

## Proof sketch

Direct $2 \times 2$ multiplication verifies $\sum_s A^{[s]}(A^{[s]})^\dagger = I_2$, $\mathbb{E}(X) = -\frac{1}{3}X$, $\mathbb{E}(Y) = -\frac{1}{3}Y$, $\mathbb{E}(Z) = -\frac{1}{3}Z$, and $A^{[+1]} A^{[+1]} = 0$ together with $A^{[+1]}A^{[0]} + A^{[0]}A^{[+1]} = 0$; by $SO(3)$ spin-rotation covariance of $A^{[s]}$ (transforming under the spin-$1/2$ adjoint action of $SU(2)$), $\Gamma_2$ vanishes on the entire $5$-dimensional spin-$2$ irreducible subspace and is injective on $M_2(\mathbb{C})$, so $\operatorname{im}(\Gamma_2) = \ker(P^{(2)})$. Uniqueness on rings of length $N \ge 2L + 1 = 5$, four-fold degeneracy on open chains ($D^2 = 4$), and the uniform spectral gap follow from the parent-Hamiltonian theorem for injective MPS (with uniqueness for $N = 3, 4$ and an explicit gap lower bound established directly in Affleck–Kennedy–Lieb–Tasaki 1988, Sections II and V).

## Depends on

- [Frustration-free parent Hamiltonian of an injective MPS](frustration-free-parent-hamiltonian-of-injective-mps.md)
- [Uniqueness and spectral gap of the parent Hamiltonian of an injective MPS](uniqueness-and-spectral-gap-of-mps-parent-hamiltonian.md)

## Proof depends on

- [Uniqueness and spectral gap of the parent Hamiltonian of an injective MPS](uniqueness-and-spectral-gap-of-mps-parent-hamiltonian.md)
- [MPS transfer operator and exponential decay of correlations](mps-transfer-operator-and-exponential-correlation-decay.md)

## Sources

- I. Affleck, T. Kennedy, E. H. Lieb and H. Tasaki, *Rigorous results on valence-bond ground states in antiferromagnets*, Phys. Rev. Lett. 59 (1987), 799–802. <https://doi.org/10.1103/PhysRevLett.59.799>
- I. Affleck, T. Kennedy, E. H. Lieb and H. Tasaki, *Valence bond ground states in isotropic quantum antiferromagnets*, Commun. Math. Phys. 115 (1988), 477–528, Sections II and V. <https://doi.org/10.1007/BF01218021>
