# Integral-root existence is recursively enumerable uniformly in the polynomial

Given the arity and finite monomial code of an integer polynomial, there is a single partial
recursive recognizer that halts exactly when some integer tuple makes the polynomial zero.
Negative coordinates and coefficients are allowed; for arity zero the only tuple is empty.
Failure to find a root is not a decision of nonexistence.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §5.4.1, Theorem 5.4.3, p. 176 (algorithm on pp. 174–176), proves enumerability for encoded integer polynomials by systematic lattice search. Here a partial-recursive predicate uses a computable list coding of signed tuples rather than visiting them in shell order.
