# Forbes–Shpilka: quasipolynomial hitting sets for read-once oblivious ABPs

Forbes and Shpilka constructed quasipolynomial-size hitting sets for read-once oblivious algebraic branching programs, giving quasipolynomial-time black-box identity testing for them and for noncommutative ABPs.

**Theorem (Forbes–Shpilka, 2013).** Let $F$ be a field with more than $(n w d)^{c}$ elements, for a suitable absolute constant $c$, and integers $n, w, d \ge 1$. There is an explicit set $H \subseteq F^n$ of size $(n w d)^{O(1 + \log n)}$, computable with a number of field operations polynomial in its size, such that every nonzero polynomial computed by a read-once oblivious algebraic branching program of width $w$ in the variable order $x_1, \dots, x_n$ with individual degrees at most $d$ is nonzero at some point of $H$. Consequently black-box identity testing of such programs, and of noncommutative ABPs, is in quasipolynomial time.

## Expansion

A read-once oblivious ABP computes $f = u^{\mathsf T} M_1(x_1) \cdots M_n(x_n) v$ with $w \times w$ matrices of univariate polynomials. Forbes and Shpilka recursively merge adjacent variables by a rank-preserving substitution: pairs $(x_{2i-1}, x_{2i})$ are replaced by a univariate map built from a rank condenser so that the span of the partial products is preserved, halving the number of variables while keeping width $w$. After $\log n$ rounds the result is univariate and checked by interpolation.

Key unstated prerequisites needed before this node is ready for formalization:

- Read-once oblivious algebraic branching programs and their coefficient span.
- Explicit rank condensers (seeded rank-preserving linear maps).

## Depends on

- [Deterministic polynomial identity testing](../../randomized-and-quantum-complexity/deterministic-polynomial-identity-testing.md)

## Proof depends on

- [Deterministic polynomial identity testing](../../randomized-and-quantum-complexity/deterministic-polynomial-identity-testing.md)

## Sources

- M. A. Forbes and A. Shpilka, "Quasipolynomial-time identity testing of non-commutative and read-once oblivious algebraic branching programs", 54th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2013), 243–252, [doi:10.1109/FOCS.2013.34](https://doi.org/10.1109/FOCS.2013.34) (main theorem, stated in the abstract and Section 1).
