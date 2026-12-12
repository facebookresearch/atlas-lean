# Transferring stability along the counter-machine simulation

In Gamarnik's reduction the machine starts at $c_0=(s_0,0,0)$ and its designated halting configuration is **that same** $c_0$. It halts on the first return to $c_0$ after at least one update, not at time zero. The configuration encoding $E$ sends $c_0$ to the origin, where the deterministic walk starts.

If the first return is at time $T>0$, the counter bounds concern times $0,\ldots,T$, including both endpoints. If there is no return, they concern all $t\in\mathbb N$. The walk question asks whether the walk visits a bounded set infinitely often. An expansion should relate these two boundedness tests for machines with this start and target: it must cover both the walk after a positive return to the origin and the walk when no such return occurs.

## Depends on

- [Two-counter machines with a zero-test table](two-counter-zero-test-table.md)
- [Stability of a two-counter computation](two-counter-stability.md)
- [Stability of an orthant walk from a given point](stability-from-a-given-point.md)
- [Simulating two counters by a deterministic orthant walk: the encoding of configurations](deterministic-walk-simulation.md)

## Proof depends on

None.

## Sources

- D. Gamarnik, “On the undecidability of computing stationary distributions and large deviation rates for constrained random walks,” *Mathematics of Operations Research* 32 (2007), 257–265, [doi:10.1287/moor.1060.0247](https://doi.org/10.1287/moor.1060.0247). [arXiv:math/0204268v1](https://arxiv.org/abs/math/0204268v1), §5, pp. 8–10: the return to the initial configuration (p. 8) and its encoding at the origin in the deterministic simulation used in the [2002 stability result](https://doi.org/10.1287/moor.27.2.272.321) (proof of Theorem 2, pp. 9–10).
- D. Gamarnik and D. Katz, [arXiv:0708.1034v2](https://arxiv.org/abs/0708.1034v2), §§3.1–3.2, p. 9 (halting configuration and bounded counters); B. Poonen, [arXiv:1204.0299v2](https://arxiv.org/abs/1204.0299v2), §11 (returns from a prescribed starting point).
