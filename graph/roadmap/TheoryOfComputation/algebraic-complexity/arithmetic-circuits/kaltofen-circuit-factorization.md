# Kaltofen's theorem: arithmetic circuit closure under polynomial factorization

Irreducible factors of a multivariate polynomial computed by a small arithmetic circuit themselves have small arithmetic circuits, and can be computed in randomized polynomial time under the field and size assumptions below.

**Theorem (Kaltofen, 1989).** Let $\mathbb{F}$ be a field of characteristic $0$ (or characteristic $p > 0$, where factors are obtained up to purely inseparable $p$-th powers $g^{p^e}$), and let $f \in \mathbb{F}[x_1, \dots, x_n]$ be a nonzero polynomial of total degree $d$ computed by a straight-line program (arithmetic circuit) of size $s$. Then:

1. (**Circuit closure**) Every irreducible factor $g$ of $f$ (or $g^{p^e}$ in characteristic $p$) can be computed by an arithmetic circuit of size $\mathrm{poly}(s, d, n)$.
2. (**Algorithmic factorization**) Given a straight-line program for $f$, a randomized algorithm outputs straight-line programs for all irreducible factors of $f$ (up to $p$-th powers in characteristic $p$) together with their multiplicities with high probability:
    - over $\mathbb{Q}$, in bit complexity $\mathrm{poly}(s, d, n, L)$, where $L$ bounds the bit lengths of the input rational constants and the numerators and denominators of the coefficients of $f$;
    - over a finite field $\mathbb{F}_q$, in bit complexity $\mathrm{poly}(s, d, n, \log q)$;
    - over any field $\mathbb{F}$ equipped with an oracle for univariate polynomial factorization, using $\mathrm{poly}(s, d, n)$ field operations and oracle calls.

In particular, over characteristic $0$, the algebraic complexity class $\mathsf{VP}$ is closed under taking factors. A corresponding factorization algorithm in the black-box evaluation model was subsequently given by Kaltofen and Trager (1990).

## Depends on

- [Arithmetic circuit](arithmetic-circuit.md)
- [Circuit evaluation](evaluate-3.md)

## Proof depends on

None.

## Expansion

Formalize multivariate polynomial factorization in $\mathbb{F}[x_1, \dots, x_n]$ and effective Hilbert irreducibility (first separate multiplicities; pass to a sufficiently large auxiliary field if needed, then after a generic invertible affine change of variables, normalize the leading coefficient in $x_1$ and restrict the squarefree part to a generic plane preserving the required factorization; include descent by recombining factors over the original field). Build the algorithmic/circuit pipeline: (1) univariate factorization at a generic point; (2) Newton–Hensel lifting of factorizations of $f(x_1, y_2, \dots, y_n)$ modulo powers of $(y_2, \dots, y_n)$ up to degree $2d$ inside an arithmetic circuit of size $\mathrm{poly}(s, d, n)$; and (3) bivariate linear-system recombination (via linear algebra over truncated power series) to isolate each true irreducible factor $g$.

## Sources

- E. Kaltofen, "Factorization of polynomials given by straight-line programs", in *Randomness and Computation* (S. Micali, ed.), *Advances in Computing Research* 5 (1989), JAI Press, 375–412.
- E. Kaltofen and B. M. Trager, "Computing with polynomials given by black boxes for their evaluations: greatest common divisors, factorization, separation of numerators and denominators", *Journal of Symbolic Computation* 9(3) (1990), 301–320.
