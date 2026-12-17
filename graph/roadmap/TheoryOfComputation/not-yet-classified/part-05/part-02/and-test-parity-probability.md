# The AND test on a parity

On two independent uniform bit strings, compare the AND of
their parity answers with the parity answer on their coordinatewise AND. For a parity on $k$
positions, the probability of agreement is
$1/2+(3(1/2)^k-(-1/2)^k)/4$. In particular the empty parity and every single-bit parity pass
with certainty. The random input is indexed by independent pairs of bits, one per coordinate.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 7.8(a), p. 196, asks for the endpoint probabilities and suggests the exact formula for the AND test on a parity. The formula and its two endpoint cases are proved here.
