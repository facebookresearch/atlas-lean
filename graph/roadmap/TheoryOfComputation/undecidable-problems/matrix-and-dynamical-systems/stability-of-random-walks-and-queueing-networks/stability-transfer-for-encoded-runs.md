# Transferring stability along the counter-machine simulation

Fix a two-counter machine with control states $S$, starting configuration $c_0=(s,0,0)$, and designated halting configuration $h=(s^*,z_1^*,z_2^*)\in S\times\mathbb N^2$. Let $E$ be the configuration encoding of the deterministic orthant simulation. Compare the machine run from $c_0$ with the walk started at $E(c_0)$.

The counter question asks for bounds on both registers at times $0,\ldots,T$ if an update first reaches $h$ at time $T$, and at every $t\in\mathbb N$ otherwise. When $h=c_0$, halting means returning to $h$ at a positive time. The walk question asks whether it visits a bounded set infinitely often. An expansion should account for both directions on encoded runs, including what the walk does after a finite machine run ends at $h$. It need not impose a condition on walks started outside the encoding.

## Depends on

- [Two-counter machines with a zero-test table](two-counter-zero-test-table.md)
- [Stability of a two-counter computation](two-counter-stability.md)
- [Stability of an orthant walk from a given point](stability-from-a-given-point.md)
- [Simulating two counters by a deterministic orthant walk: the encoding of configurations](deterministic-walk-simulation.md)

## Proof depends on

None.

## Sources

- D. Gamarnik, “On the undecidability of computing stationary distributions and large deviation rates for constrained random walks,” *Mathematics of Operations Research* 32 (2007), 257–265, [doi:10.1287/moor.1060.0247](https://doi.org/10.1287/moor.1060.0247). [arXiv:math/0204268v1](https://arxiv.org/abs/math/0204268v1), §5, the return to the initial configuration in the proof outline (p. 8) and the deterministic simulation used in the [2002 stability result](https://doi.org/10.1287/moor.27.2.272.321) (proof of Theorem 2, pp. 9–10).
- D. Gamarnik and D. Katz, [arXiv:0708.1034v2](https://arxiv.org/abs/0708.1034v2), §§3.1–3.2, p. 9 (halting configuration and bounded counters); B. Poonen, [arXiv:1204.0299v2](https://arxiv.org/abs/1204.0299v2), §11 (returns from a prescribed starting point).
