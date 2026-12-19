# Reachability reduction for single-sided future games of repeating values

The proof obligation behind Theorem 6.1 of Figueira, Majumdar and Praveen is to give an effective transformation from a deterministic two-counter machine with initial state $q_0$ and target $q_f$ to a winning condition $\varphi$ with the following equivalence:

$$
(q_0,0,0)\text{ reaches }(q_f,m,n)\text{ for some }m,n\in\mathbb N
\quad\Longleftrightarrow\quad
\text{the system has a winning strategy for }\varphi.
$$

The required game has one environment Boolean $b$ and three system data variables $x,y,z$ over an infinite domain. In each round the environment chooses its bit first, and the system sees it before choosing its data. A winning strategy must make the infinite word satisfy $\varphi$ at its first position against every environment strategy. The required fragment is $\mathrm{LRV}[\top,\approx,\rightarrow]$: a remote test asks only whether the present value of one variable occurs in another (possibly the same) variable at a **strictly later** position. Local offset equalities and the ordinary temporal operators remain available.

## Reduction to be justified

The proposed construction first lets the system move first and use Boolean transition labels. It writes an instruction and a *bis* marker for each machine step, using $x,y$ to represent the two counters. An increment not yet matched by a decrement represents a unit of the corresponding counter. The system's variable $z$ and the environment's bit $b$ are used to challenge a decrement with no matching increment, or a zero test with an increment still outstanding. The idea is to make a false simulation commit the system to a future repetition that the environment can prevent.

The two directions to establish are that a target-reaching run yields a strategy against every bit sequence, and that when the target is unreachable the environment can defeat every proposed simulation. In particular, the latter direction must account for an outstanding increment at a zero test even if no later decrement matches it. To obtain the stated variable bound and move order, the construction calls for encoding the temporary transition labels in data blocks and shifting the environment's bit one position to the right. The equivalence must hold for the resulting game, not just its labeled, system-first version.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [The logic of repeating values and its games](logic-of-repeating-values-and-its-games.md)

## Proof depends on

- [Two-position encoding of counter instructions](two-position-counter-instructions.md)
- [Boolean guards for challenging counter instructions](counter-challenge-guards.md)
- [An increment matches at most one later decrement](unique-future-decrement-match.md)

## Sources

- D. Figueira, A. Majumdar and M. Praveen, [“Playing with Repetitions in Data Words Using Energy Games”](https://arxiv.org/pdf/1802.07435v7), *Logical Methods in Computer Science* 16(3):1 (2020), §§2–3 (fragment, reachability and game), §4.2 (data blocks for labels), §6, Theorem 6.1 and its construction and correctness argument, pp. 1:24–1:29.
