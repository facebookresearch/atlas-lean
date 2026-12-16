# Forster's theorem: spectral lower bound on sign-rank and unbounded-error communication

The sign-rank of any sign matrix is lower-bounded by its dimension divided by its operator norm, giving a linear $\Omega(n)$ lower bound on unbounded-error communication complexity for Inner Product modulo $2$.

**Theorem (Forster, 2002).** Let $N\ge 1$ and let $M \in \{-1, +1\}^{N \times N}$ be a sign matrix with spectral (operator) norm $\|M\| = \max_{\|v\|_2 = 1} \|M v\|_2$. The *sign-rank* $\operatorname{rank}_{\pm}(M)$ (the minimum rank of a real matrix $A \in \mathbb{R}^{N \times N}$ with $A_{ij} M_{ij} > 0$ for all $i, j$) satisfies

$$
\operatorname{rank}_{\pm}(M) \ge \frac{N}{\|M\|}.
$$

In particular, for the $2^n \times 2^n$ Hadamard matrix $H_n$ of the Inner Product function $\mathrm{IP}_n(x, y) = (-1)^{\langle x, y \rangle}$, $\|H_n\| = 2^{n/2}$, so $\operatorname{rank}_{\pm}(H_n) \ge 2^{n/2}$. By Paturi and Simon's equivalence between private-coin unbounded-error communication complexity $U(f)$ and $\log_2 \operatorname{rank}_{\pm}(M_f)$, it follows that $U(\mathrm{IP}_n) \ge n/2 - 1$.

## Depends on

- [Communication matrix](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/comm-matrix.md)
- [Randomized protocol](randomized-protocol.md)

## Proof depends on

None.

## Expansion

Add planned prerequisite pages for sign-rank $\operatorname{rank}_{\pm}(M)$, private-coin unbounded-error randomized communication complexity $U(f)$, the Paturi–Simon equivalence $\lceil \log_2 \operatorname{rank}_{\pm}(M_f) \rceil \le U(f) \le \lceil \log_2 \operatorname{rank}_{\pm}(M_f) \rceil + 1$, the Hadamard spectral-norm identity $\|H_n\| = 2^{n/2}$, and Forster's (Barthe's) radial isotropic position theorem: given $N\ge r\ge1$ and $N$ nonzero vectors $u_1, \dots, u_N \in \mathbb{R}^r$ in general position (or after small perturbation), there exists $T \in \mathrm{GL}_r(\mathbb{R})$ such that the unit vectors $\tilde{u}_i = T u_i / \|T u_i\|_2$ satisfy $\sum_{i=1}^N \tilde{u}_i \tilde{u}_i^{\top} = (N/r) I_r$. Bound $\sum_{i,j} M_{ij} \langle \tilde{u}_i, \tilde{v}_j \rangle$ from above by $N \|M\|$ via Cauchy–Schwarz and from below via the isotropic identity to conclude $r \ge N / \|M\|$.

## Sources

- J. Forster, "A linear lower bound on the unbounded error probabilistic communication complexity", *Journal of Computer and System Sciences* 65(4) (2002), 612–625 (conference version: *CCC 2001*, 100–106).
- R. Paturi and J. Simon, "Probabilistic communication complexity", *Journal of Computer and System Sciences* 33(1) (1986), 106–123.
