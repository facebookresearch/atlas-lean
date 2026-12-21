# Error probability of majority decoding

Repeat a bit $b$ an odd number $N$ of times,
flip each copy independently with probability $0\le f\le1$, and decode by majority vote.
For either value of $b$, the resulting bit error probability is
$\sum_{j=(N+1)/2}^N \binom Nj f^j(1-f)^{N-j}$.

## Sources

- D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press (2003). Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §17.2, p. 345, uses majority voting for binary repetition and expresses its bit error as a binomial upper tail in the worked channel with crossover 0.11. The odd-length formula for either bit at every crossover in [0,1] is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> The statement and proof here are this formalization’s own.
