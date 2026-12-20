# Binary width of a positive product

For positive integers $a$ and $b$, let $s(x)$
count the digits in the base-two representation of $x$ without leading zeroes. The width
$s(ab)$ is at most $s(a)+s(b)$ and at least one less than that sum.

## Sources

- Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024, §6.3, Eq. (6.2) and its proof, pp. 206–207, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. For a composite input the source allows two extra bits for the sum of the separate binary widths of its two proper factors. Both product-width bounds for arbitrary positive factors, including the one-bit slack, are proved here.
