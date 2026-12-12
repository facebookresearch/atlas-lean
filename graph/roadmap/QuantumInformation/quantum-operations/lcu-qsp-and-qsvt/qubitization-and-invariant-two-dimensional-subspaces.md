# Qubitization and invariant two-dimensional walk subspaces

For an exact involutory block encoding, each normalized eigenstate of $H$ gives an invariant line of the walk operator when $|\lambda|=\alpha$. When $|\lambda|<\alpha$, it gives an invariant plane on which the walk rotates through $-\arccos(\lambda/\alpha)$ in the ordered basis below, with eigenvalues $e^{\pm i\arccos(\lambda/\alpha)}$.

Let $H$ be a Hermitian matrix on a finite system register and $|o\rangle$ a distinguished basis state of a finite ancilla register. Put $\Pi=|o\rangle\langle o|\otimes I$. Let $\alpha>0$ and let $U$ be unitary with $\langle o|U|o\rangle=H/\alpha$ on the system and $U^2=I$. Define the *qubitized quantum walk operator*

$$
W = (2\Pi - I)\, U.
$$

(Low–Chuang 2019, Theorem 2 and Corollary 9, numbered as in arXiv:1610.06546) For each normalized eigenstate $|\lambda\rangle$ of $H$ with eigenvalue $\lambda$, $|\lambda| \le \alpha$, set $a_\lambda = \lambda / \alpha \in [-1, 1]$ and $|0_\lambda\rangle = |o\rangle \otimes |\lambda\rangle$. If $|a_\lambda| = 1$, then $W|0_\lambda\rangle = a_\lambda |0_\lambda\rangle$ spans a $1$-dimensional invariant subspace. If $|a_\lambda| < 1$, define the orthogonal unit vector

$$
|0_\lambda^\perp\rangle = \frac{(I - \Pi)\, U |0_\lambda\rangle}{\sqrt{1 - a_\lambda^2}} \perp |0_\lambda\rangle.
$$

Then $\mathcal{B}_\lambda = \operatorname{span}\{|0_\lambda\rangle, |0_\lambda^\perp\rangle\}$ is $W$-invariant, and in the ordered orthonormal basis $(|0_\lambda\rangle, |0_\lambda^\perp\rangle)$,

$$
W\big|_{\mathcal{B}_\lambda} = \begin{pmatrix} a_\lambda & \sqrt{1 - a_\lambda^2} \\ -\sqrt{1 - a_\lambda^2} & a_\lambda \end{pmatrix} = \exp\!\bigl(i \arccos(a_\lambda)\, Y\bigr),
$$

where $Y=\left(\begin{smallmatrix}0&-i\\ i&0\end{smallmatrix}\right)$ is the Pauli matrix in the displayed basis; $W$ has eigenvalues $e^{\pm i \arccos(\lambda/\alpha)}$, and for every nonnegative integer $k$, $\langle 0_\lambda | W^k | 0_\lambda \rangle = T_k(\lambda/\alpha)$ (the $k$-th Chebyshev polynomial of the first kind).

For any two mutually orthogonal normalized eigenstates, including ones with the same eigenvalue, their invariant subspaces are orthogonal.

## Expansion

Statement prerequisites:

- [Block encoding](../../../ComputerScience/quantum-algorithms/factoring-and-order-finding-by-shors-algorithm/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/block-encodings-and-their-products/is-block-encoding.md)

Proof prerequisites:

- [Block encoding](../../../ComputerScience/quantum-algorithms/factoring-and-order-finding-by-shors-algorithm/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/block-encodings-and-their-products/is-block-encoding.md)

## Sources

- G. H. Low and I. L. Chuang, *Hamiltonian simulation by qubitization*, Quantum 3 (2019), 163, Theorem 2 and Corollary 9 (numbered as in arXiv:1610.06546). <https://doi.org/10.22331/q-2019-07-12-163>
