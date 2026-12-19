# A finite code for an integer polynomial of variable arity

Store the number of variables together with a list of monomials. Each coefficient is a pair
of natural numbers denoting their integer difference. A monomial lists its variable indices,
repeating an index for a higher power. An empty list of indices gives a constant. An index
outside the declared arity denotes zero, so the semantics is total on all codes.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §5.4.1, Theorem 5.4.3, pp. 174–176, considers encoded integer polynomials. The concrete monomial-list and signed-coefficient conventions are defined here.
