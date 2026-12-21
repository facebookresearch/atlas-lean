# Polynomial Calculus Resolution cannot efficiently prove algebraic circuit lower bounds

Garlík, Gryaznov, Lu, Santhanam and Tzameret prove that refuting the statement that a polynomial $f$ has a small algebraic circuit requires superpolynomially many monomials in Polynomial Calculus Resolution over $\mathbb{F}_2$, for every $f$ once the size bound is a large enough polynomial.

For a polynomial $f(\bar{u})$ in $n$ variables, a size $s$ and a degree bound $\ell$, $\mathrm{lb}(f, s, \ell)$ (written $\mathsf{AlgCircuit}(f, s, \ell)$ in the source) is the polynomial system whose variables encode, for each of $s$ gates, its type (variable, constant, $+$ or $\times$), its inputs and the coefficient vector over all $N$ monomials of degree at most $\ell$ of the polynomial it computes, and whose axioms force the encoded object to be an algebraic circuit of size $s$ and syntactic degree $\ell$ computing $f$; its size is $\mathrm{poly}(s, n, N^\ell)$. A refutation of $\mathrm{lb}(f, s, \ell)$ is thus a proof that $f$ has no such circuit.

**Theorem.** There is a real constant $c > 0$ such that for every $k \in \mathbb{N}$ there is a threshold $T_k$ with the following property. Let $n, \ell, s \in \mathbb{N}$, let $f$ be a polynomial over $\mathbb{F}_2$ in $n$ variables of total degree at most $\ell$, let $N$ be the number of monomials in $n$ variables of total degree at most $\ell$, and suppose that $(\ell n)^c \le s$ and $s + n + N^\ell \ge T_k$. Then every $\mathsf{PCR}_{\mathbb{F}_2}$ refutation of $\mathrm{lb}(f, s, \ell)$ has more than $(s + n + N^\ell)^k$ distinct monomials across its lines.

## Proof sketch

The proof reduces the negation of the iterated weak rank principle, that an $m \times m$ matrix of rank greater than $n$ cannot be written as a product of an $m \times n$ and an $n \times m$ matrix, to $\mathrm{lb}(f, s, \ell)$: under a substitution, every axiom of $\mathrm{lb}(f, s, \ell)$ has a short $\mathsf{PCR}$ derivation from the iterated rank axioms, so a short refutation of $\mathrm{lb}$ would give a short refutation of the rank system, which is known to be hard for $\mathsf{PCR}$ over $\mathbb{F}_2$. This is the first unconditional hardness result for proving an algebraic circuit lower bound and a weak algebraic analogue of the Krajíček–Razborov conjecture; in contrast, the rank-based constant-depth lower bounds for the Permanent are provable in $\mathsf{VNC}^2$.

## Expansion

Statement prerequisites:

- [Arithmetic circuits](../../../../algebraic-complexity/arithmetic-circuits/arithmetic-circuit.md)

## Sources

- Michal Garlik, Svyatoslav Gryaznov, Jiaqi Lu, Rahul Santhanam and Iddo Tzameret, "Meta-Mathematics of Algebraic Complexity", *LICS* 2026, LIPIcs 380, Article 49, DOI 10.4230/LIPIcs.LICS.2026.49 (Theorem 2; Definition 14 of AlgCircuit(f, s, ell); Theorem 20 with its proof); arXiv:2610.33938v1 numbers these Theorem 1.2 (Section 1.2), Definition 3.1 and Theorem 3.7 (Section 3).
