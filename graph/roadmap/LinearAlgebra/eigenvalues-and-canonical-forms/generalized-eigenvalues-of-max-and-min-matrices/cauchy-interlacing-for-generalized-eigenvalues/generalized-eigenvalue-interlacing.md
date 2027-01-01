# Cauchy interlacing for generalized eigenvalues

Let $n \in \mathbb{N}$ (dropping $n \ge 1$ is derived here), let $A$ be a Hermitian
and $B$ a positive definite complex $(n+1) \times (n+1)$ matrix, and let $A'$ and $B'$ be their
leading principal $n \times n$ submatrices (rows and columns $1, \dots, n$). Let
$\lambda_1 \ge \dots \ge \lambda_{n+1}$ be real numbers such that the roots of the polynomial
$\det(A - XB)$, counted with multiplicity, are exactly $\lambda_1, \dots, \lambda_{n+1}$, and
let $\lambda'_1 \ge \dots \ge \lambda'_n$ be real numbers such that the roots of
$\det(A' - XB')$, counted with multiplicity, are exactly $\lambda'_1, \dots, \lambda'_n$. Then
$\lambda_{k+1} \le \lambda'_k \le \lambda_k$ for every $k = 1, \dots, n$.

## Sources

- Jorma K. Merikoski, Pentti Haukkanen, Antonio Sasaki, and Timo Tossavainen, *On Generalized Eigenvalues of MAX Matrices to MIN Matrices and LCM Matrices to GCD Matrices*, Journal of Integer Sequences 28 (2025), Article 25.7.1, Theorem 6 (`jis-2025-25.7.1-thm-6`).
