# Nisan's theorem: exact rank characterization and exponential lower bounds for non-commutative ABPs

In the non-commutative setting, the exact size of the smallest algebraic branching program computing a homogeneous polynomial is determined by the ranks of its Hankel (partial-derivative) matrices, yielding unconditional $2^{\Omega(n)}$ lower bounds for both the Permanent and the Determinant.

**Theorem (Nisan, 1991).** Let $\mathbb{F}$ be a field and let $f \in \mathbb{F}\langle x_1, \dots, x_n \rangle$ be a homogeneous non-commutative polynomial of degree $d$. For each $0 \le k \le d$, let $M_k(f)$ be the $n^k \times n^{d-k}$ matrix indexed by non-commutative monomials $u$ of degree $k$ and $v$ of degree $d-k$ whose $(u, v)$-entry is the coefficient of $u v$ in $f$. Then the minimum number of vertices in layer $k$ of any homogeneous non-commutative algebraic branching program (ABP) computing $f$ equals exactly $\operatorname{rank}_{\mathbb{F}}(M_k(f))$, so the minimum total ABP size is

$$
\mathrm{ABP}_{\mathrm{nc}}(f) = \sum_{k=0}^d \operatorname{rank}_{\mathbb{F}}(M_k(f)).
$$

Consequently, both the $n \times n$ non-commutative Permanent and the $n \times n$ non-commutative Determinant require non-commutative ABP size at least $2^n$ (and hence non-commutative arithmetic formula size $2^{\Omega(n)}$).

## Depends on

- [Arithmetic circuit](../arithmetic-circuits/arithmetic-circuit.md)

## Proof depends on

- [Arithmetic circuit](../arithmetic-circuits/arithmetic-circuit.md)

## Expansion

Define the free associative algebra $\mathbb{F}\langle x_1, \dots, x_n \rangle$, non-commutative algebraic branching programs (layered DAGs with homogeneous linear edge weights), and the $k$-th coefficient matrix $M_k(f)$. Prove the exact rank characterization: (1) every ABP with $w_k$ nodes in layer $k$ factors $M_k(f) = L_k R_k$ through an intermediate space of dimension $w_k$, giving $w_k \ge \operatorname{rank}(M_k(f))$; (2) conversely, choosing bases for the row spaces of $M_k(f)$ constructs a canonical minimal homogeneous ABP with exactly $\operatorname{rank}(M_k(f))$ nodes in layer $k$. Evaluate $\operatorname{rank}(M_k(\mathrm{Perm}_n)) = \operatorname{rank}(M_k(\mathrm{Det}_n)) = \binom{n}{k}$ to obtain total ABP size $\sum_{k=0}^n \binom{n}{k} = 2^n$.

## Sources

- N. Nisan, "Lower bounds for non-commutative computation", *Proceedings of the 23rd Annual ACM Symposium on Theory of Computing (STOC 1991)*, 410–418.
