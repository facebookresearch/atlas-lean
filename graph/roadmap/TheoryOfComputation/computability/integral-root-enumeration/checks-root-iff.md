# The tuple checker accepts exactly the integral roots of the right arity

For a monomial-list code and any list of natural pairs, acceptance is equivalent to having the
specified number of coordinates and evaluating to zero at their integer differences. Access to
a missing coordinate is given the default pair $(0,0)$; the separate length test disallows it.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §5.4.1, proof of Theorem 5.4.3, pp. 174–176, uses exact integer evaluation. Correctness of the concrete checker and padding convention is proved here.
