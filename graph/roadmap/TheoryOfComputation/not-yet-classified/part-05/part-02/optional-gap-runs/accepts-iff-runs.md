# The finite trace search agrees with epsilon-NFA acceptance

For every binary word $w$, the optional-gap machine accepts $w$ exactly when the enumerated set
of accepting edge traces is nonempty. Two different runs can end at the same state; counting
reachable states therefore need not count runs.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §2.4.1, pp. 35–37, derives acceptance from the existence of an accepting branch. Here the explicit finite search is proved equivalent to native path semantics for every input.
