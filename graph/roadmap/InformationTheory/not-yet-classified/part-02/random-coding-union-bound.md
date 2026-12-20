# Random-coding union bound

For a finite channel, an input law, and $M\ge1$ equiprobable
messages, a deterministic code exists whose mean error is at most the expected clipped union
bound. Given the transmitted input and received output, count a fresh independent input as a
rival if its likelihood is at least that of the transmitted input; multiply this probability
by $M-1$ and clip at one before taking the expectation.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §18.5, Theorem 18.8, (18.14), pp. 359–360. Likelihood ordering agrees with information-density ordering on outputs of positive marginal mass. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
