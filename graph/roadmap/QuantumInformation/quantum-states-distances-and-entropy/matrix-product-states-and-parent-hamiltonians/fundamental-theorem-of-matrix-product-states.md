# Fundamental theorem of matrix product states

Two injective translation-invariant MPS tensors $\{A^{[i]}\}$ and $\{B^{[i]}\}$ of the same bond dimension $D$ in canonical form generate the same periodic state $|\psi_N(A)\rangle = |\psi_N(B)\rangle$ at a sufficiently large system size $N$ if and only if they are related by a unitary similarity up to a phase, $B^{[i]} = e^{i\theta} U A^{[i]} U^\dagger$ with $e^{iN\theta} = 1$, where $U$ is unique up to phase.

Let $\{A^{[i]}\}_{i=1}^{d} \subset M_{D_A}(\mathbb{C})$ and $\{B^{[i]}\}_{i=1}^{d} \subset M_{D_B}(\mathbb{C})$ ($d \ge 2$, $D_A, D_B \ge 1$) be injective translation-invariant MPS tensors in right-canonical form (each with $\sum_i A^{[i]}(A^{[i]})^\dagger = I_{D_A}$, $\sum_i B^{[i]}(B^{[i]})^\dagger = I_{D_B}$, and strictly positive left fixed-point density matrices $\Lambda_A, \Lambda_B$).

(Perez-Garcia–Verstraete–Wolf–Cirac 2007, Theorem 7, with the phase $e^{i\theta}$ added) Assume $D_A = D_B = D$, that both tensors give unique open-boundary canonical representations, with injectivity reached by blocks of length $L_0$. Then the periodic-boundary states $|\psi_N(A)\rangle$ and $|\psi_N(B)\rangle$ are equal for some $N > 2 L_0 + D^4$ if and only if there exist a unitary matrix $U \in U(D)$ and a phase $e^{i\theta}$ with $e^{iN\theta} = 1$ such that

$$
B^{[i]} = e^{i\theta} U A^{[i]} U^\dagger \qquad \text{for all } i \in \{1, \dots, d\}.
$$

Moreover, $U$ is unique up to a scalar phase. Consequently, a global on-site symmetry $u^{\otimes N} |\psi_N(A)\rangle = e^{i\phi_N} |\psi_N(A)\rangle$ ($u \in U(d)$) acts on the virtual bond space by a unitary $V_u$, unique up to phase, with $\sum_j u_{ij} A^{[j]} = e^{i\theta_u} V_u^\dagger A^{[i]} V_u$; for a group $G$ of such symmetries, $u \mapsto V_u$ is then a projective unitary representation.

## Proof sketch

If $B^{[i]} = e^{i\theta} U A^{[i]} U^\dagger$ with $e^{iN\theta} = 1$, cyclicity of the trace gives $|\psi_N(B)\rangle = e^{iN\theta} |\psi_N(A)\rangle = |\psi_N(A)\rangle$. Conversely, consider the mixed transfer operator $\mathbb{E}_{A,B}(X) = \sum_{i=1}^d A^{[i]} X (B^{[i]})^\dagger$. By Cauchy–Schwarz applied to the Kraus maps $\mathbb{E}_A$ and $\mathbb{E}_B$, the spectral radius of $\mathbb{E}_{A,B}$ is at most $1$, with equality achieved (by $|\langle \psi_N(B) | \psi_N(A) \rangle| / (\|\psi_N(A)\|\|\psi_N(B)\|) = 1$) if and only if there exists a nonzero matrix $V$ satisfying $\mathbb{E}_{A,B}(V) = e^{-i\theta} V$. Right-canonical normalization and strict positivity of $\Lambda_A, \Lambda_B$ force $V^\dagger V = c I_{D_B}$ and $V V^\dagger = c I_{D_A}$ (so $U = V/\sqrt{c}$ is unitary) together with the equality condition $A^{[i]} U = e^{-i\theta} U B^{[i]}$ for every $i$.

## Remarks

**The source's version.** Perez-Garcia, Verstraete, Wolf and Cirac, Section 3.2.5, Theorem 7 (Uniqueness of the canonical form): "Let $|\psi\rangle = \sum_{i_1,\dots,i_N=0}^{d-1} \operatorname{tr}(B_{i_1} \cdots B_{i_N}) |i_1 \cdots i_N\rangle$ be a TI canonical $D$-MPS such that (i) condition $C_1$ holds, (ii) the OBC canonical representation of $|\psi\rangle$ is unique, and (iii) $N > 2L_0 + D^4$ (a condition polynomial in $D$). Then, if $|\psi\rangle$ admits another TI canonical $D$-MPS representation $|\psi\rangle = \sum_{i_1,\dots,i_N=0}^{d-1} \operatorname{tr}(C_{i_1} \cdots C_{i_N}) |i_1 \cdots i_N\rangle$, there exists a unitary matrix $U$ such that $B_i = U C_i U^\dagger$ for every $i$ (which implies in the case where $\Lambda$ is non-degenerate that $B_i = C_i$ up to permutations and phases)."

- Classifying 1D symmetry-protected topological phases by the class of $u \mapsto V_u$ in $H^2(G, U(1))$ needs more than the theorem above: a specified symmetry group $G$, its on-site action, and a notion of equivalence of symmetric gapped phases. It is a separate result and is not stated here.

## Depends on

- [Injective MPS and the quantum Wielandt inequality](injective-mps-and-quantum-wielandt-bound.md)
- [Canonical form and Schmidt spectrum of matrix product states](canonical-form-and-schmidt-spectrum-of-mps.md)

## Proof depends on

- [Injective MPS and the quantum Wielandt inequality](injective-mps-and-quantum-wielandt-bound.md)
- [MPS transfer operator and exponential decay of correlations](mps-transfer-operator-and-exponential-correlation-decay.md)

## Sources

- D. Perez-Garcia, F. Verstraete, M. M. Wolf and J. I. Cirac, *Matrix product state representations*, Quantum Inf. Comput. 7 (2007), 401–430, Section 3.2.5, Theorem 7. <https://doi.org/10.26421/QIC7.5-6-1>
- J. I. Cirac, D. Perez-Garcia, N. Schuch and F. Verstraete, *Matrix product states and projected entangled pair states: concepts, symmetries, theorems*, Rev. Mod. Phys. 93 (2021), 045003, Section II.D, Theorem II.4. <https://doi.org/10.1103/RevModPhys.93.045003>
