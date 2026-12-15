# Diophantine equations as bosonic digitized control

On $n$ bosonic modes with annihilation operators $\hat a_1, \dots, \hat a_n$, where $n \ge 1$ is an integer, let $D \in \mathbb{Z}[x_1, \dots, x_n]$ be a polynomial in $n$ variables with integer coefficients. The equation $D(x_1, \dots, x_n) = 0$ is solvable in nonnegative integers when there are integers $x_1, \dots, x_n$ with each $x_l \ge 0$ such that $D(x_1, \dots, x_n) = 0$; the constant polynomial $D = c$ is solvable exactly when $c = 0$.

Take the initial [density operator](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) $\hat\rho_0 = |0, \dots, 0\rangle\langle 0, \dots, 0|$, the projector onto the vacuum vector $|0, \dots, 0\rangle$. For $l = 1, \dots, n$, let $\hat D_l = \exp(\hat a_l^\dagger - \hat a_l)$, where $\hat a_l^\dagger$ is the adjoint of $\hat a_l$, and let the control maps act by $\Phi_l[\hat\rho] = \hat D_l \hat\rho \hat D_l^\dagger$ for a density operator $\hat\rho$. A control policy is a finite sequence $\mathbf{p} = (p_1, \dots, p_P)$ with each $p_j \in \{1, \dots, n\}$ and length $P \ge 0$ arbitrary, including the empty policy with $P = 0$; it produces $\hat\rho(\mathbf{p}) = \Phi_{p_P} \cdots \Phi_{p_1}[\hat\rho_0]$, with $\hat\rho(\mathbf{p}) = \hat\rho_0$ for the empty policy. For the observable

$$\hat O = -D(\hat a_1, \dots, \hat a_n)^\dagger D(\hat a_1, \dots, \hat a_n),$$

where $D(\hat a_1, \dots, \hat a_n)$ is the polynomial $D$ with $\hat a_l$ in place of $x_l$, the objective is $J_{\hat O}(\mathbf{p}) = \operatorname{Tr}(\hat O \hat\rho(\mathbf{p}))$, which is finite on the states reached.

The equation $D(x_1, \dots, x_n) = 0$ is solvable in nonnegative integers if and only if there is a control policy $\mathbf{p}$ with $J_{\hat O}(\mathbf{p}) = 0$. The solution may be $(0, \dots, 0)$, reached by the empty policy.

## Depends on

- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

None.

## Expansion

- Prove that for $l = 1, \dots, n$, applying $\hat D_l$ to an $n$-mode coherent state shifts its $l$-th amplitude by $1$ (discussion after Theorem 1).
- Prove that for $l = 1, \dots, n$ and complex numbers $\alpha_1, \dots, \alpha_n$, $\hat a_l |\alpha_1, \dots, \alpha_n\rangle = \alpha_l |\alpha_1, \dots, \alpha_n\rangle$ (discussion after Theorem 1).

## Sources

- D. I. Bondar and A. N. Pechen, "Uncomputability and complexity of quantum control", *Scientific Reports* 10, 2020, article 1195, doi:10.1038/s41598-019-56804-1; read in arXiv:1907.10082v2, whose numbering is used: the definition of digitized quantum control, Theorem 1 with the discussion after it, in the section "Simulation of a Diophantine equation with digitized quantum control".
