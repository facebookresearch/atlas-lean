# Decoder side information cannot rescue collisions when all errors must be detected

Let a finite source and a finite side alphabet have positive joint mass at every pair, and
fix an encoder into an arbitrary set of bins. A decoder takes a bin and side symbol and either
produces a source symbol or declares an erasure. If its total probability of a wrong
non-erased answer is zero, it can accept only singleton encoder fibers. A decoder ignoring
the side symbol and accepting exactly those fibers weakly improves its success. The best
success probability equals the total marginal mass of the singleton fibers. The identities
also hold for strictly positive unnormalized masses.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §11.5, Remark 11.5, p. 224, gives the collision and singleton argument for decoding without undetected errors. In the finite full-support case this formalization proves the exact maximum success mass, also for unnormalized weights. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
