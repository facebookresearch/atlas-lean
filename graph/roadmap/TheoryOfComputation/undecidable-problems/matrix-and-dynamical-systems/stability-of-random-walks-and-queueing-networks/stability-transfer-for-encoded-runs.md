# Transferring stability along the counter-machine simulation

For the walk simulating a two-counter machine, compare the run from a designated zero-counter configuration with the walk from its encoded point. The counter question asks whether both registers stay bounded; the walk question asks whether it visits a bounded set infinitely often. An expansion should account for both directions of the stability test on the encoded run, including the behavior at a halting configuration. It need not impose a condition on walks started outside the encoding.

## Depends on

- [Two-counter machines with a zero-test table](two-counter-zero-test-table.md)
- [Stability of a two-counter computation](two-counter-stability.md)
- [Stability of an orthant walk from a given point](stability-from-a-given-point.md)

## Proof depends on

- [Simulating two counters by a deterministic orthant walk](deterministic-walk-simulation.md)

## Sources

- D. Gamarnik, “On the undecidability of computing stationary distributions and large deviation rates for constrained random walks,” *Mathematics of Operations Research* 32 (2007), 257–265, [doi:10.1287/moor.1060.0247](https://doi.org/10.1287/moor.1060.0247). [arXiv:math/0204268v1](https://arxiv.org/abs/math/0204268v1), §5, proof of Theorem 2, pp. 9–10, identifying the deterministic simulation used in the [2002 stability result](https://doi.org/10.1287/moor.27.2.272.321).
- D. Gamarnik and D. Katz, [arXiv:0708.1034v2](https://arxiv.org/abs/0708.1034v2), §3.2 (bounded counters); B. Poonen, [arXiv:1204.0299v2](https://arxiv.org/abs/1204.0299v2), §11 (returns from a prescribed starting point).
