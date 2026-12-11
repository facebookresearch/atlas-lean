# Stability of random walks and queueing networks

Stability, stationary distributions and large deviation rates of constrained random walks in the orthant and of queueing networks, which can simulate counter machines and so are undecidable or uncomputable.

- [Constrained homogeneous random walks in the orthant](constrained-homogeneous-random-walks.md)
- [Two-counter machines with a zero-test table](two-counter-zero-test-table.md)
- [Stability of a two-counter computation](two-counter-stability.md)
- [From two-counter halting to bounded counters](halting-to-counter-boundedness.md)
- [Two-counter stability from zero counters is undecidable](undecidability-of-two-counter-stability.md)
- [Simulating two counters by a deterministic orthant walk](deterministic-walk-simulation.md)
- [Stability of an orthant walk from a given point](stability-from-a-given-point.md)
- [Transferring stability along the counter-machine simulation](stability-transfer-for-encoded-runs.md)
- [Undecidability of orthant-walk stability from a given point](undecidability-of-orthant-walk-stability.md)
- [Stationary probabilities and large deviation rates of constrained random walks are uncomputable](stationary-probabilities-of-constrained-random.md)
- [Stability of multiclass queueing networks under static buffer priority policies is undecidable](stability-of-multiclass-queueing-networks-under.md)

## Which notion of stability?

[Poonen's survey, §11](https://arxiv.org/abs/1204.0299v2), asks about returns from **one specified starting point**. [Gamarnik, §3, Definition 1](https://arxiv.org/abs/math/0204268v1), uses *positive recurrence*: for some finite $C>0$ the walk visits $X_C=\{z:\sum_i z_i\le C\}$ infinitely often almost surely, and the expected first hitting time of $X_C$ is finite from **every** state. The latter condition is not part of Poonen's question.

## A single station with a generalized priority policy

Gamarnik also proved undecidability of stability for a single-station queue with a generalized priority policy ([2002 paper](https://doi.org/10.1287/moor.27.2.272.321); [model and result recalled in §7 of the 2007 paper](https://arxiv.org/abs/math/0204268v1)). There are $I$ types of parts. A type-$i$ part visits the station $J_i$ times, requiring one unit of service at each visit, with a separate buffer for each type and visit. At each nonnegative multiple of a fixed positive integer $M$, one type-$i$ part arrives with probability $p_i$ and none otherwise, independently across types and arrival epochs. The station can serve only one part at a time.

At each integer time a fixed function of the set of nonempty buffers chooses a nonempty buffer to serve or tells the server to idle. For this policy $u$, the system $(Q,u)$ is stable if for some finite $C>0$ the total number of parts is at most $C$ at infinitely many times with probability one. This generalized policy permits idling even when a buffer is nonempty; it is not the nonpreemptive static buffer priority policy in the [multiclass network theorem](stability-of-multiclass-queueing-networks-under.md).
