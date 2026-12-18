# Energy spectrum of the free Dirac Hamiltonian

At fixed momentum $p$, the free Dirac Hamiltonian is a $4\times4$ matrix with square $E_p^2$ times the identity. When $E_p>0$, the two eigenspaces, of energies $+E_p$ and $-E_p$, each have dimension two. As momentum varies, the negative branch is unbounded below.

**Theorem.** Let $\gamma^0, \gamma^1, \gamma^2, \gamma^3 \in M_4(\mathbb C)$ be the Dirac-representation gamma matrices, given in $2 \times 2$ blocks by $\gamma^0 = \operatorname{diag}(1, 1, -1, -1)$ and $\gamma^j = \begin{pmatrix} 0 & \sigma_j \\ -\sigma_j & 0 \end{pmatrix}$ for $j = 1, 2, 3$, where $\sigma_1 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $\sigma_2 = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ and $\sigma_3 = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. They satisfy $\gamma^\mu \gamma^\nu + \gamma^\nu \gamma^\mu = 2\eta^{\mu\nu}\, 1$ for $\eta = \operatorname{diag}(1, -1, -1, -1)$. Thus $\gamma^0$ is Hermitian and $(\gamma^j)^\dagger=-\gamma^j$ for each spatial index. Put $\beta = \gamma^0$ and $\alpha_j = \gamma^0 \gamma^j$ for $j = 1, 2, 3$. For $c > 0$, $m \ge 0$ and $p \in \mathbb R^3$ let

$$
H(p) = c \sum_{j=1}^{3} p_j\, \alpha_j + m c^2\, \beta, \qquad E_p = \sqrt{c^2 |p|^2 + m^2 c^4} .
$$

1. $H(p)$ acts on all of $\mathbb C^4$ for each fixed $p$. The matrices $\beta$ and the $\alpha_j$ are Hermitian, each squares to $1$, and any two distinct ones anticommute.
2. $H(p)$ is Hermitian, $\operatorname{tr} H(p) = 0$ and $H(p)^2 = E_p^2\, 1$.
3. If $E_p > 0$, that is $m > 0$ or $p \ne 0$, the eigenvalues of $H(p)$ are exactly $E_p$ and $-E_p$, each with a two-dimensional eigenspace, and $\Lambda_\pm(p) = \tfrac12\big(1 \pm H(p)/E_p\big)$ are the orthogonal projections onto them. If $E_p = 0$ then $H(p) = 0$.
4. Consequently, for $m > 0$, the plane waves $\psi(t, x) = u\, e^{i(p \cdot x - Et)/\hbar}$ with $u \in \mathbb C^4 \setminus \{0\}$ solve $i\hbar\, \partial_t \psi = -i\hbar c \sum_j \alpha_j \partial_j \psi + mc^2 \beta \psi$ exactly when $E = \pm E_p$ and $\Lambda_\pm(p) u = u$; the positive energies fill $[mc^2, \infty)$ and the negative energies fill $(-\infty, -mc^2]$.

The two energy signs have two-dimensional eigenspaces when $E_p>0$; at the zero-energy point $m=0$, $p=0$, there is one four-dimensional eigenspace. The two-fold degeneracy of each nonzero-energy sign is the electron's spin. That the negative-energy solutions cannot be discarded, since perturbations couple the two branches, is the motivation, per the support source, for the hole theory, whose charge-conjugate reading is [charge conjugation of the Dirac equation](charge-conjugation-of-the-dirac-equation.md). The identification of the vacancies with observed particles is an empirical matter outside the statement.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1 follows from the anticommutation relations, $(\gamma^0)^2 = 1$, $(\gamma^j)^2 = -1$, and unitarity of the gamma matrices (which makes $\gamma^0$ Hermitian and each $\gamma^j$ anti-Hermitian): for instance $\alpha_j^2 = \gamma^0 \gamma^j \gamma^0 \gamma^j = -(\gamma^0)^2 (\gamma^j)^2 = 1$ and $\alpha_j^\dagger = (\gamma^j)^\dagger \gamma^0 = -\gamma^j \gamma^0 = \alpha_j$. Squaring $H(p)$ kills every cross term by part 1. The traces vanish because $\operatorname{tr}(\gamma^0) = 0$ and $\operatorname{tr}(\gamma^0\gamma^j) = 0$. A Hermitian matrix with $H^2 = E_p^2$ has eigenvalues in $\{\pm E_p\}$, and trace zero forces equal multiplicities. In Physlib at the linked revision, the matrices are `γ0`, …, `γ3` with `γ_anticomm` and `γ_mem_unitary` in [`Physlib/Relativity/CliffordAlgebra.lean`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/CliffordAlgebra.lean), and their trace orthogonality is `trace_star_γProd_mul_γProd` there.

## Sources

For the explicit matrix convention, see [*The Dirac Field*, Physics 529, Spring 2013, slide 2, “Explicit representations”](https://www.sas.upenn.edu/~pgl/SMB/529/Lecture_notes/LN4_Dirac.pdf): the Pauli–Dirac block matrices and the three Pauli matrices are displayed there. For fixed $p$, $H(p)$ acts on all of $\mathbb C^4$; boundedness of this single matrix is not boundedness of the energy as $p$ varies.

Support (read for this page):

- "Dirac equation", *Wikipedia*, revision 1387836656, section "Covariant formulation" ([permanent link](https://en.wikipedia.org/w/index.php?title=Dirac_equation&oldid=1387836656)) and section "Plane wave solutions": $\alpha_j$, $\beta$ Hermitian, mutually anticommuting, squaring to the identity, and plane waves of energy $\pm\sqrt{p^2 + m^2}$.
- "Plane-wave solutions to the Dirac equation", *Wikipedia*, revision 1354534173, section "Completeness" ([permanent link](https://en.wikipedia.org/w/index.php?title=Plane-wave_solutions_to_the_Dirac_equation&oldid=1354534173)) and section "Energy eigenstate projection matrices": two independent solutions of each sign of energy and the projections onto them.

Attribution (originals were not consulted; cited for attribution only):

- P. A. M. Dirac, "The quantum theory of the electron", *Proceedings of the Royal Society of London A* 117 (1928), 610–624, [doi:10.1098/rspa.1928.0023](https://doi.org/10.1098/rspa.1928.0023)
- P. A. M. Dirac, "A theory of electrons and protons", *Proceedings of the Royal Society of London A* 126 (1930), 360–365, [doi:10.1098/rspa.1930.0013](https://doi.org/10.1098/rspa.1930.0013)

Scope: the matrix statement for fixed $p$ (trace zero, multiplicities) is the finite-dimensional content of the support; the hole-theory reading is attribution only.
