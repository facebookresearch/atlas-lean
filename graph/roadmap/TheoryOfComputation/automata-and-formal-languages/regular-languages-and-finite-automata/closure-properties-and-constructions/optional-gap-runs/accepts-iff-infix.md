# Two ones with at most one intervening zero characterize acceptance

A finite binary word is accepted by the four-state optional-gap machine exactly if it contains
$11$ or $101$ contiguously. The two ones are required, while the middle step may consume one
zero or no input at all. Other bits can occur before and after the chosen occurrence.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §2.4.1, diagram on p. 35 and accepted-language characterization on p. 37. Here both directions refer to the native epsilon-NFA; the optional edge is not silently erased.
