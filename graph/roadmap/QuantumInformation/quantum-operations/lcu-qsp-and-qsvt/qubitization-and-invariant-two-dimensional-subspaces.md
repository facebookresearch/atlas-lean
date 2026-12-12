# Qubitization and invariant two-dimensional walk subspaces

For a Hermitian block-encoding $U$ of $H/\alpha$ with $U^2 = I$, the walk operator $W = (2\Pi - I) U$ ($\Pi = |0^a\rangle\langle 0^a| \otimes I$) decomposes an invariant subspace containing $\operatorname{ran}(\Pi)$ into $2\mathrm{D}$ blocks $\mathcal{B}_\lambda$ acting as rotations by $\arccos(\lambda/\alpha)$ with eigenvalues $e^{\pm i\arccos(\lambda/\alpha)}$.

Let $H \in \mathcal{L}(\mathcal{H})$ be a Hermitian operator with eigenstates $\{|\lambda\rangle\}$ and eigenvalues $\lambda \in [-\alpha, \alpha]$ ($\alpha > 0$), let $\Pi = |0^a\rangle\langle 0^a| \otimes I_{\mathcal{H}}$ on $\mathcal{H}_A \otimes \mathcal{H}$, and let $U \in U(\mathcal{H}_A \otimes \mathcal{H})$ be a unitary $(\alpha, a, 0)$-block-encoding of $H$ satisfying $\Pi U \Pi = |0^a\rangle\langle 0^a| \otimes (H/\alpha)$ and $U^2 = I$ (achieved from any block-encoding using one extra ancilla qubit controlling $U$ and $U^\dagger$). Define the *qubitized quantum walk operator*

$$
W = (2\Pi - I)\, U.
$$

(Low–Chuang 2019, Theorem 2 and Corollary 9, numbered as in arXiv:1610.06546) For each eigenstate $|\lambda\rangle$ of $H$, set $a_\lambda = \lambda / \alpha \in [-1, 1]$ and $|0_\lambda\rangle = |0^a\rangle \otimes |\lambda\rangle$. If $|a_\lambda| = 1$, then $W|0_\lambda\rangle = a_\lambda |0_\lambda\rangle$ spans a $1$-dimensional invariant subspace. If $|a_\lambda| < 1$, define the orthogonal unit vector

$$
|0_\lambda^\perp\rangle = \frac{(I - \Pi)\, U |0_\lambda\rangle}{\sqrt{1 - a_\lambda^2}} \perp |0_\lambda\rangle.
$$

Then $\mathcal{B}_\lambda = \operatorname{span}\{|0_\lambda\rangle, |0_\lambda^\perp\rangle\}$ is $W$-invariant, distinct eigenstates give orthogonal subspaces $\mathcal{B}_\lambda \perp \mathcal{B}_{\lambda'}$, and in the ordered orthonormal basis $(|0_\lambda\rangle, |0_\lambda^\perp\rangle)$,

$$
W\big|_{\mathcal{B}_\lambda} = \begin{pmatrix} a_\lambda & \sqrt{1 - a_\lambda^2} \\ -\sqrt{1 - a_\lambda^2} & a_\lambda \end{pmatrix} = \exp\!\bigl(i \arccos(a_\lambda)\, Y\bigr),
$$

with eigenvalues $e^{\pm i \arccos(\lambda/\alpha)}$ and $k$-th power $\langle 0_\lambda | W^k | 0_\lambda \rangle = T_k(\lambda/\alpha)$ (the $k$-th Chebyshev polynomial of the first kind).

*Formalization note.* In the Lean, the blocks have dimension at most two: for an eigenvalue $\lambda$ with $|\lambda| = \alpha$ the block is the one-dimensional span of $w_0 = |0^a\rangle \otimes v$, on which $W$ acts as multiplication by $\lambda/\alpha$; otherwise it is the two-dimensional span of $w_0$ and $w_1 = (I - \Pi) U w_0 / \sqrt{1 - \lambda^2/\alpha^2}$.

## Proof sketch

Since $U |0_\lambda\rangle = \Pi U |0_\lambda\rangle + (I - \Pi) U |0_\lambda\rangle = a_\lambda |0_\lambda\rangle + \sqrt{1 - a_\lambda^2} |0_\lambda^\perp\rangle$ and $\Pi |0_\lambda\rangle = |0_\lambda\rangle$, $\Pi |0_\lambda^\perp\rangle = 0$, applying $2\Pi - I$ gives $W|0_\lambda\rangle = a_\lambda |0_\lambda\rangle - \sqrt{1 - a_\lambda^2} |0_\lambda^\perp\rangle$. Next, because $U^2 = I$, $U|0_\lambda^\perp\rangle = \frac{1}{\sqrt{1-a_\lambda^2}}(|0_\lambda\rangle - a_\lambda U|0_\lambda\rangle) = \sqrt{1 - a_\lambda^2} |0_\lambda\rangle - a_\lambda |0_\lambda^\perp\rangle$; applying $2\Pi - I$ yields $W|0_\lambda^\perp\rangle = \sqrt{1 - a_\lambda^2} |0_\lambda\rangle + a_\lambda |0_\lambda^\perp\rangle$. Hence the column matrix in $(|0_\lambda\rangle, |0_\lambda^\perp\rangle)$ is $\begin{pmatrix} a_\lambda & \sqrt{1-a_\lambda^2} \\ -\sqrt{1-a_\lambda^2} & a_\lambda \end{pmatrix}$, a planar rotation by $-\arccos(a_\lambda)$ whose $k$-th power has top-left entry $\cos(k\arccos(a_\lambda)) = T_k(a_\lambda)$.

## Expansion

Statement prerequisites:

- [Block encoding](../../../ComputerScience/quantum-algorithms/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/block-encodings-and-their-products/is-block-encoding.md)

Proof prerequisites:

- [Block encoding](../../../ComputerScience/quantum-algorithms/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/block-encodings-and-their-products/is-block-encoding.md)

## Sources

- G. H. Low and I. L. Chuang, *Hamiltonian simulation by qubitization*, Quantum 3 (2019), 163, Theorem 2 and Corollary 9 (numbered as in arXiv:1610.06546). <https://doi.org/10.22331/q-2019-07-12-163>
