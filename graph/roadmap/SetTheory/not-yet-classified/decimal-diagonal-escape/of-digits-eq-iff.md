# A decimal made only of fours and fives has no second expansion

Let $s$ be an infinite decimal digit stream with every digit either four or five. For an arbitrary
decimal stream $d$, their real sums $\sum_{i\ge0}d_i/10^{i+1}$ (and likewise for $s$) agree if
and only if the streams agree at every position. No convention restricting $d$ to a canonical
expansion is needed: even eventual zeros or nines on that side are allowed.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, proof of Theorem 5.2.4, pp. 166–167, compares digits of the constructed real with the corresponding listed real. Here we justify that comparison for the chosen digits, without assuming uniqueness for decimal expansions in general.
