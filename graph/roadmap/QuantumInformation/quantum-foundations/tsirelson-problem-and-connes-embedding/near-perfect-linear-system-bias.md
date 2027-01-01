# Winning-bias criterion for perfect quantum-approximate play

Let $m,n\ge 1$, $A\in\mathbb F_2^{m\times n}$, and $b\in\mathbb F_2^m$. Require every row to contain a nonzero entry and the question distribution to have full support on incident pairs $(i,j)$ with $A_{ij}=1$. Write $V_i=\{j:1\le j\le n,\ A_{ij}=1\}$ for $1\le i\le m$. The linear system game of $Ax=b$ has a perfect correlation in $C_{qa}$, meaning one that wins on every incident pair with probability one, if and only if the following holds for every $\varepsilon>0$.

There exist nonzero finite-dimensional complex Hilbert spaces $H_A,H_B$, a unit vector $\psi\in H_A\otimes H_B$, self-adjoint unitaries $X_j$ on $H_B$ for $1\le j\le n$, and self-adjoint unitaries $Y_{ij}$ on $H_A$ for $1\le i\le m$ and $j\in V_i$. For each $i$, the $Y_{ij}$ with $j\in V_i$ commute pairwise and their product is $(-1)^{b_i}I_{H_A}$, with $b_i$ read as $0$ or $1$ and the empty product equal to $I_{H_A}$. For every $1\le i\le m$ and $j\in V_i$ they satisfy

$$
\langle\psi,(Y_{ij}\otimes X_j)\psi\rangle\ge 1-\varepsilon.
$$

## Depends on

- [Linear constraint system games and operator solutions](../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/linear-constraint-system-games.md)
- [Quantum correlation sets C_q, C_qs, C_qa and C_qc](quantum-correlation-sets-q-qs-qa-qc.md)

## Proof depends on

None.

## Sources

- W. Slofstra, "The set of quantum correlations is not closed", Forum of Mathematics, Pi 7 (2019), e1, doi:10.1017/fmp.2018.3; arXiv:1703.08618v2, Equation (3.1), p. 10, and Lemma 3.5, p. 11.
