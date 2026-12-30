# Staggered order parameter of the Heisenberg antiferromagnet with edge-dependent couplings

Let $d \ge 1$, let $S \in \{\frac12, 1, \frac32, \dots\}$, let $L \ge 4$ be even, let $T_L = (\mathbb{Z} / L\mathbb{Z})^d$, and let $E_L$ be the set of pairs of
nearest neighbours in $T_L$. At each site $x \in T_L$ let $\mathbf{S}_x = (S^1_x, S^2_x, S^3_x)$ be the spin-$S$ operators, as in the
[quantum Heisenberg model](quantum-spin-and-hubbard-lattice-hamiltonians.md). For positive couplings $J = (J_e)_{e \in E_L}$ put

$$
H_J = \sum_{\{x, y\} \in E_L} J_{\{x, y\}}\, \mathbf{S}_x \cdot \mathbf{S}_y .
$$

For $0 < \beta < \infty$ let $\langle A \rangle_{\beta, J} = \operatorname{tr}(A e^{-\beta H_J}) / \operatorname{tr}(e^{-\beta H_J})$, and for
$\beta = \infty$ let $\langle A \rangle_{\infty, J} = \operatorname{tr}(A P) / \operatorname{tr}(P)$, where $P$ is the projection onto the eigenspace of the
smallest eigenvalue of $H_J$. The **staggered order parameter** is

$$
m_L(\beta, J) = \frac{1}{|T_L|^2} \sum_{x, y \in T_L} (-1)^{x - y} \langle S^3_x S^3_y \rangle_{\beta, J} ,
$$

where $(-1)^{x - y}$ is $1$ if the coordinates of $x - y$ have an even sum and $-1$ if not; this is well defined since $L$ is even.
One has $m_L(\beta, J) \ge 0$, since the double sum is the expectation of the square of a selfadjoint operator.

## Depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md)

## Expansion

A good expansion adds the convergence of $m_L(\beta, J)$ to $m_L(\infty, J)$ as $\beta \to \infty$.

## Sources

- The order parameter for general couplings is defined here.
