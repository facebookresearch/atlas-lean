# Expectation

Expectation for independent retention of each element of `U` with probability `p`.
The inner sum runs over individual samples, **not** over equally likely sample sizes:
each specific `r`-subset has product mass `p ^ r * (1 - p) ^ (U.card - r)`.
