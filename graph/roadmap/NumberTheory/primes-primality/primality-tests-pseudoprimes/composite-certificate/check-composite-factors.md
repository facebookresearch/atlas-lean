# Checking a factor certificate

For natural numbers $x,a,b$, the verifier accepts the
certificate $(a,b)$ exactly when both proposed factors are at least two and their product is
$x$. The two binary fields are supplied separately, not concatenated without a separator.

## Sources

- Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024, §6.3, Eq. (6.2) and its proof, pp. 206–207, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. For a composite input the source allows two extra bits for the sum of the separate binary widths of its two proper factors. The executable product-and-lower-bound verifier is defined here; the text also explicitly tests that each factor is smaller than the input.
