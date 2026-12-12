# Strassen's degree bound: Ω(n log d) arithmetic circuit lower bound via Bézout's theorem

Any algebraic circuit over an algebraically closed field computing a polynomial map whose graph has high geometric degree requires logarithmically many non-scalar multiplications, giving classical $\Omega(n \log d)$ and $\Omega(n \log n)$ algebraic lower bounds.

**Theorem (Strassen, 1973).** Let $\mathbb{F}$ be an algebraically closed field (e.g., $\mathbb{C}$), let $f_1, \dots, f_m \in \mathbb{F}[x_1, \dots, x_n]$ be polynomials, and let $V = \{(x, f_1(x), \dots, f_m(x)) : x \in \mathbb{F}^n\} \subseteq \mathbb{F}^{n+m}$ be the graph of the polynomial map $f = (f_1, \dots, f_m)$. If an arithmetic circuit computes $f_1, \dots, f_m$ using $L$ non-scalar multiplications and divisions, then

$$
L \ge \log_2 \deg(V),
$$

where $\deg(V)$ is the geometric degree of the affine algebraic variety $V$. In particular:

1. Computing the $n$ power functions $(x_1^d, \dots, x_n^d)$ requires at least $n \log_2 d$ non-scalar multiplications/divisions.
2. Computing all elementary symmetric polynomials $(e_1, \dots, e_n)$ requires $\Omega(n \log n)$ operations.
3. Over any field of characteristic $0$ (or characteristic $p \nmid d$), combining item 1 with the Baur–Strassen theorem gives an $\Omega(n \log d)$ lower bound for the single power-sum polynomial $\sum_{i=1}^n x_i^d$.

## Depends on

- [Arithmetic circuit](arithmetic-circuit.md)
- [Circuit evaluation](evaluate-3.md)

## Proof depends on

- [Arithmetic circuit](arithmetic-circuit.md)
- [Circuit evaluation](evaluate-3.md)

## Expansion

Formalize the degree of a constructible/algebraic variety in $\mathbb{A}^N_{\mathbb{F}}$ (number of points in the intersection with a generic complementary-dimension affine subspace) and prove the affine Bézout inequality $\deg(X \cap Y) \le \deg(X) \deg(Y)$ (or the projective closure version) and projection monotonicity $\deg(\overline{\pi(X)}) \le \deg(X)$. Associate to a straight-line program with $L$ non-scalar gates $z_1, \dots, z_L$ the graph variety $W \subseteq \mathbb{A}^{n + L}$ cut out by $L$ quadratic hypersurfaces $z_k = \ell_k \cdot \ell'_k$ (or $\ell_k = z_k \ell'_k$); apply Bézout inductively to bound $\deg(W) \le 2^L$, project linearly onto $V$ to get $\deg(V) \le 2^L$, and compute $\deg(V) = d^n$ for $(x_1^d, \dots, x_n^d)$ and $n!$ for $(e_1, \dots, e_n)$.

## Sources

- V. Strassen, "Die Berechnungskomplexität von elementarsymmetrischen Funktionen und von Interpolationskoeffizienten", *Numerische Mathematik* 20 (1973), 238–251.
- P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*, Springer, 1997.
