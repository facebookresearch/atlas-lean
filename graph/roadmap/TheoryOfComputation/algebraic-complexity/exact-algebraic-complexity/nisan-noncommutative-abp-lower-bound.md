# Nisan's theorem: exact rank characterization and exponential lower bounds for non-commutative ABPs

In the non-commutative setting, the exact size of the smallest algebraic branching program computing a homogeneous polynomial is determined by the ranks of its partial-derivative (Hankel) matrices, yielding exponential $2^{\Omega(N)}$ lower bounds for both the $N \times N$ Permanent and Determinant.

**Theorem (Nisan, 1991).** Let $\mathbb{F}$ be a field and let $f \in \mathbb{F}\langle x_1, \dots, x_n \rangle$ be a homogeneous non-commutative polynomial of degree $d$. For each $0 \le k \le d$, let $M_k(f)$ be the $n^k \times n^{d-k}$ matrix indexed by non-commutative monomials $u$ of degree $k$ and $v$ of degree $d-k$ whose $(u, v)$-entry is the coefficient of $u v$ in $f$. Then the minimum number of vertices in layer $k$ of any homogeneous non-commutative algebraic branching program (ABP) computing $f$ equals $\operatorname{rank}_{\mathbb{F}}(M_k(f))$, so the minimum total ABP size is

$$
\mathrm{ABP}_{\mathrm{nc}}(f) = \sum_{k=0}^d \operatorname{rank}_{\mathbb{F}}(M_k(f)).
$$

Consequently, both the $N \times N$ non-commutative Permanent and the $N \times N$ non-commutative Determinant (homogeneous degree-$N$ polynomials in $n = N^2$ non-commuting variables) require non-commutative ABP size at least $2^N$, and hence non-commutative arithmetic formula size $2^{\Omega(N)}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Add planned definition pages for the free associative algebra $\mathbb{F}\langle x_1, \dots, x_n \rangle$, homogeneous non-commutative algebraic branching programs (layered DAGs with homogeneous linear edge weights), and the $k$-th coefficient matrix $M_k(f)$ (no non-commutative circuit/ABP page exists on `main`; commutative `arithmetic-circuit.md` does not apply). Prove the exact rank characterization: (1) every homogeneous ABP with $w_k$ nodes in layer $k$ factors $M_k(f) = L_k R_k$ through an intermediate space of dimension $w_k$, giving $w_k \ge \operatorname{rank}(M_k(f))$; (2) conversely, choosing bases for the row spaces of $M_k(f)$ constructs a canonical minimal homogeneous ABP with exactly $\operatorname{rank}(M_k(f))$ nodes in layer $k$. Evaluate $\operatorname{rank}(M_k(\mathrm{Perm}_N)) = \operatorname{rank}(M_k(\mathrm{Det}_N)) = \binom{N}{k}$ to obtain total ABP size $\sum_{k=0}^N \binom{N}{k} = 2^N$.

## Sources

- N. Nisan, "Lower bounds for non-commutative computation", *Proceedings of the 23rd Annual ACM Symposium on Theory of Computing (STOC 1991)*, 410–418.
