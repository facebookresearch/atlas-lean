# Gröbner bases

A Gröbner basis of an ideal $I$ of a polynomial ring over a field, for a monomial order, is a subset
of $I$, finite in practice, whose leading monomials generate the initial ideal of $I$. Division by a
Gröbner basis has a unique remainder, which decides ideal membership, and Buchberger's criterion,
that every S-polynomial reduces to zero, turns this into an algorithm. For the lexicographic order a
Gröbner basis contains Gröbner bases of all elimination ideals, which is how Gröbner bases eliminate
variables.

- [Monomial ideals](monomial-ideals/README.md)
- [Gröbner basis](is-groebner-basis.md)
- [Strong robustness in codimension two](strong-robustness-in-codimension-two/README.md)
- [Standard monomials are a basis of the quotient by an ideal](standard-monomials-are-a-basis-of-the-quotient.md)
- [Ideal membership by remainder zero](mem-iff-remainder-eq-zero.md)
- [Monomials modulo a binomial ideal](monomials-modulo-a-binomial-ideal/README.md)
- [A Gröbner basis generates its ideal](span-eq.md)
- [Mixed walks and reduced Gröbner bases of graph toric ideals](mixed-walks-in-graph-toric-ideals.md)
- [S-polynomials of a Gröbner basis reduce to zero](s-polynomial-remainder-eq-zero.md)
- [Buchberger's criterion](is-groebner-basis-of-s-polynomial.md)
- [When the minors of a two-row monomial matrix form a robust basis](universal-groebner-bases-of-two-row-monomial-matrices.md)
- [Lexicographic order and final segments of variables](lex-le-vanish.md)
- [Restricted Gröbner fans](restricted-groebner-fans/README.md)
- [Elimination Theorem](elimination.md)
- [Toric fiber products](toric-fiber-products/README.md)
- [Monomial order](monomial-order.md)
- [Realizing initial ideals by positive weights](realizing-initial-ideals-by-positive-weights/README.md)
- [Division algorithm for multivariate polynomials](division-algorithm.md)
- [Every ideal of a polynomial ring has a finite Gröbner basis](existence-of-groebner-bases.md)
- [Reduced Gröbner basis](reduced-groebner-basis.md)
- [Uniqueness of the reduced Gröbner basis](uniqueness-of-the-reduced-groebner-basis.md)
- [Gröbner test for an empty zero set](groebner-test-for-an-empty-zero-set.md)
- [Buchberger's algorithm terminates with a Gröbner basis](buchberger-algorithm-terminates.md)
- [Reciprocal linear spaces](reciprocal-linear-spaces/README.md)
- [Border bases and commuting multiplication matrices](border-bases-and-multiplication-matrices/README.md)

## Related topics

- [Toric ideals and Markov bases](../toric-ideals-and-markov-bases/README.md): the reduced Gröbner basis of a toric ideal consists of binomials, and its moves form a Markov basis, which is how Diaconis and Sturmfels compute moves.
- [Hilbert's Nullstellensatz](../hilbert-s-nullstellensatz/README.md): Gröbner bases decide the membership questions that the Nullstellensatz reduces to, such as whether a system of polynomial equations has no common zero.
