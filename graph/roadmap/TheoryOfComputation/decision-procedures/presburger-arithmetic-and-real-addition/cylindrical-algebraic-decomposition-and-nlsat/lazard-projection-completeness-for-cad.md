# Lazard projection and McCallum–Parusiński–Paunescu validity theorem

Lazard's projection operator shrinks Collins's projection set to leading and trailing (constant-in-$x_n$) coefficients, discriminants, and pairwise resultants for an irreducible basis in $\mathbb{Z}[x_1, \dots, x_n]$, and McCallum, Parusiński, and Paunescu proved its unconditional validity for CAD via valuation invariance.

Let $n \ge 2$ and let $P \subset \mathbb{Z}[x_1, \dots, x_n]$ be a finite *irreducible basis* of pairwise relatively prime irreducible polynomials of positive degree in $x_n$.

Define *Lazard's projection set* $\mathrm{Proj}_L(P) \subset \mathbb{Z}[x_1, \dots, x_{n-1}]$ (McCallum–Parusiński–Paunescu 2019, Definition 2.1) to consist of:

- the leading coefficient $\mathrm{ldcf}(f)$ and the trailing coefficient $\mathrm{trcf}(f)$ (the coefficient independent of $x_n$) of every $f \in P$;
- the discriminant $\mathrm{disc}_{x_n}(f)$ of every $f \in P$; and
- the resultant $\mathrm{res}_{x_n}(f, g)$ of every pair of distinct $f, g \in P$.

For a nonzero polynomial $f \in \mathbb{R}[x_1, \dots, x_n]$ and a point $a \in \mathbb{R}^{n-1}$, the *Lazard valuation* $\nu_a(f) = (v_1, \dots, v_{n-1}) \in \mathbb{N}^{n-1}$ (Definition 2.4 and Remark 2.9) is the lexicographically least exponent multi-index appearing with a nonzero polynomial in $x_n$ in the Taylor expansion of $f(a + u, x_n)$ around $u = 0$, and the *Lazard evaluation* $f_a(x_n) \in \mathbb{R}[x_n]$ (Definition 2.6) is the corresponding nonzero univariate coefficient polynomial. A polynomial $f$ is *valuation-invariant* on $S \subseteq \mathbb{R}^{n-1}$ if $\nu_a(f)$ is constant for all $a \in S$.

**Theorem (Lazard; McCallum–Parusiński–Paunescu, Theorem 5.1 and Section 5.3).** Let $S \subseteq \mathbb{R}^{n-1}$ be a connected analytic submanifold on which every element of $\mathrm{Proj}_L(P)$ is valuation-invariant. Then every $f \in P$ is *Lazard delineable* over $S$ (Definition 2.10): the real roots of the pointwise Lazard evaluations $\{f_a(x_n) : f \in P\}$ form finitely many continuous, non-crossing analytic sections partitioning $S \times \mathbb{R}$ into cells on which every $f \in P$ is both sign-invariant and valuation-invariant. Iterating Lazard projection and lifting constructs a valid $P$-sign-invariant CAD of $\mathbb{R}^n$ in every dimension without McCallum's well-orientedness restriction.

## Depends on

- [Delineability and Collins's projection theorem](delineability-and-collins-projection-operator.md)
- [Collins's CAD algorithm and quantifier elimination for real closed fields](collins-cad-existence-and-quantifier-elimination.md)

## Proof depends on

- [Delineability and Collins's projection theorem](delineability-and-collins-projection-operator.md)

## Sources

- S. McCallum, A. Parusiński, and L. Paunescu, "Validity proof of Lazard's method for CAD construction", *Journal of Symbolic Computation* 92:52–69, 2019, [doi:10.1016/j.jsc.2017.12.002](https://doi.org/10.1016/j.jsc.2017.12.002) (Definition 2.1: Lazard projection on an irreducible basis in $\mathbb{Z}[x_1, \dots, x_n]$; Definitions 2.4, 2.6, 2.10 and Remark 2.9: Lazard valuation, evaluation, and delineability; Theorem 5.1 and Section 5.3: complete validity proof).
- D. Lazard, "An improved projection for cylindrical algebraic decomposition", in *Algebraic Geometry and Its Applications*, Springer, 1994, pp. 467–476, [doi:10.1007/978-1-4612-2628-4_29](https://doi.org/10.1007/978-1-4612-2628-4_29) (original Lazard projection operator).
