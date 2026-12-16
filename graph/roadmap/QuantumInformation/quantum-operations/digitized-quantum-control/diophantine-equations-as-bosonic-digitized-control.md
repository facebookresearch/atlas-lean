# Diophantine equations as bosonic digitized control

Let $n \ge 1$ be an integer. The $n$-mode bosonic Fock space is $\bigotimes_{l=1}^{n} \ell^2(\mathbb{N})$, where the $l$-th factor has the orthonormal basis of number states $|k\rangle_l$, $k \ge 0$; its vacuum vector is $|0, \dots, 0\rangle = \bigotimes_{l=1}^{n} |0\rangle_l$. A finite number vector is a finite linear combination of the product number states $|k_1, \dots, k_n\rangle$. For $l = 1, \dots, n$, the annihilation operator $\hat a_l$ is the closed operator whose domain consists of the vectors $\sum_k c_k |k_1, \dots, k_n\rangle$ with $\sum_k k_l |c_k|^2 < \infty$, that is, with finite first number moment in mode $l$. It acts on the $l$-th factor as the weighted shift $\hat a_l |k\rangle_l = \sqrt{k}\, |k-1\rangle_l$ for $k \ge 1$ and $\hat a_l |0\rangle_l = 0$, and as the identity on the other factors. Its adjoint $\hat a_l^\dagger$ has the same domain and acts by $\hat a_l^\dagger |k\rangle_l = \sqrt{k+1}\, |k+1\rangle_l$. Let $D \in \mathbb{Z}[x_1, \dots, x_n]$ be a polynomial in $n$ variables with integer coefficients. The equation $D(x_1, \dots, x_n) = 0$ is solvable in nonnegative integers when there are integers $x_1, \dots, x_n$ with each $x_l \ge 0$ such that $D(x_1, \dots, x_n) = 0$.

Take the initial [density operator](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) $\hat\rho_0 = |0, \dots, 0\rangle\langle 0, \dots, 0|$, the projector onto the vacuum vector $|0, \dots, 0\rangle$. For $l = 1, \dots, n$, let $\hat D_l = \exp(\hat a_l^\dagger - \hat a_l)$ be the unitary exponential of the closure of $\hat a_l^\dagger - \hat a_l$ on the finite number vectors, which is skew-adjoint. Already one displacement takes the vacuum to a vector that is not a finite number vector. Let the control maps act by $\Phi_l[\hat\rho] = \hat D_l \hat\rho \hat D_l^\dagger$ for a density operator $\hat\rho$. A control policy is a finite sequence $\mathbf{p} = (p_1, \dots, p_P)$ with each $p_j \in \{1, \dots, n\}$ and length $P \ge 0$ arbitrary, including the empty policy with $P = 0$; it produces $\hat\rho(\mathbf{p}) = \Phi_{p_P} \cdots \Phi_{p_1}[\hat\rho_0]$, with $\hat\rho(\mathbf{p}) = \hat\rho_0$ for the empty policy. Let $A$ be the closure of the operator $D(\hat a_1, \dots, \hat a_n)$, the polynomial $D$ with $\hat a_l$ in place of $x_l$, on the finite number vectors. For the observable

$$\hat O = -A^\dagger A$$

on its domain $\{\psi \in \operatorname{Dom} A : A\psi \in \operatorname{Dom} A^\dagger\}$, the objective is $J_{\hat O}(\mathbf{p}) = \operatorname{Tr}(\hat O \hat\rho(\mathbf{p}))$. It is defined for every policy: $\hat\rho(\mathbf{p})$ is the projector onto a coherent state with nonnegative integer amplitudes. The number coefficients of this vector decay factorially, so their sums with polynomial weights converge, and the vector and its image under $A$, a multiple of it, lie in the domains of $A$ and $A^\dagger$. Hence $\hat O \hat\rho(\mathbf{p})$ is bounded and has rank at most one.

The equation $D(x_1, \dots, x_n) = 0$ is solvable in nonnegative integers if and only if there is a control policy $\mathbf{p}$ with $J_{\hat O}(\mathbf{p}) = 0$.

## Depends on

- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

None.

## Expansion

- Prove that $\hat a_l^\dagger - \hat a_l$ on the finite number vectors has a skew-adjoint closure, that $D(\hat a_1, \dots, \hat a_n)$ on them is closable, and that every coherent state defined below lies in the domain of $A^\dagger A$, by the factorial decay of its number coefficients.
- Define, for complex numbers $\alpha_1, \dots, \alpha_n$, the $n$-mode coherent state $|\alpha_1, \dots, \alpha_n\rangle = \bigotimes_{l=1}^{n} e^{-|\alpha_l|^2/2} \sum_{k \ge 0} \frac{\alpha_l^k}{\sqrt{k!}} |k\rangle_l$, where $|k\rangle_l$ is the $k$-th number state of mode $l$ (used without proof in Bondar and Pechen, 2020, arXiv:1907.10082v2, discussion after Theorem 1).
- Prove that for $l = 1, \dots, n$ and complex numbers $\alpha_1, \dots, \alpha_n$, the coherent state defined above satisfies $\hat a_l |\alpha_1, \dots, \alpha_n\rangle = \alpha_l |\alpha_1, \dots, \alpha_n\rangle$ (stated without proof in Bondar and Pechen, 2020, arXiv:1907.10082v2, discussion after Theorem 1).
- Prove that the coherent state with $\alpha_1 = \dots = \alpha_n = 0$ is the vacuum vector $|0, \dots, 0\rangle$ (stated without proof in Bondar and Pechen, 2020, arXiv:1907.10082v2, discussion after Theorem 1).
- Prove that for $l = 1, \dots, n$ and nonnegative integers $x_1, \dots, x_n$, the coherent states defined above satisfy $\hat D_l |x_1, \dots, x_l, \dots, x_n\rangle = |x_1, \dots, x_l + 1, \dots, x_n\rangle$ (stated without proof in Bondar and Pechen, 2020, arXiv:1907.10082v2, discussion after Theorem 1).

## Sources

- D. I. Bondar and A. N. Pechen, "Uncomputability and complexity of quantum control", *Scientific Reports* 10, 2020, article 1195, doi:10.1038/s41598-019-56804-1; read in arXiv:1907.10082v2, whose numbering is used: the definition of digitized quantum control in the section "Digitized Quantum Control", and Theorem 1 with the discussion after it in the section "Simulation of a Diophantine equation with digitized quantum control".
- arXiv:1907.10082v2 (2020), read; published as D. I. Bondar and A. N. Pechen, *Scientific Reports* 10 (2020), article 1195.
