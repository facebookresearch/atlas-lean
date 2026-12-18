# Conditioning the planted distribution for set disjointness

Choose a uniformly random marked coordinate among $n>0$ positions. Off the mark, draw the
two membership bits independently across positions and uniformly from $00,01,10$. At the
mark draw a uniform pair of bits independently of everything else. The sets are disjoint
with probability $3/4$. Conditioned on disjointness, the mark remains uniform and independent
of the whole input, which now has independent uniform $00,01,10$ pairs at every position.
Otherwise the intersection consists of the mark alone. Both laws are stated as joint
expectation identities for every real statistic of the mark and input, before division by
the respective probabilities $3/4$ and $1/4$.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
