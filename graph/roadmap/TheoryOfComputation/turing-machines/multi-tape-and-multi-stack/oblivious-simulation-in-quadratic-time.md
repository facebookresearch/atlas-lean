# Oblivious simulation of a Turing machine in quadratic time

Use Arora and Barak's multitape model, with a read-only input tape, work tapes and an output tape. A machine in this model is *oblivious* if its head movement does not depend on the input beyond its length: for every input $x$ and every $i$, the position of each of its heads, the input and output heads as well as the work-tape heads, at the $i$-th step of the computation on $x$ is a function of $|x|$ and $i$ only.

For every time-constructible $T : \mathbb{N} \to \mathbb{N}$ (time-constructible functions satisfy $T(n) \ge n$), if a deterministic machine in this model decides a language $L$ within time $T(n)$, then an oblivious machine in the same model decides $L$ in time $O(T(n)^2)$.

## Proof sketch

Simulate the given machine on a single work tape that holds all its tapes on separate tracks. Each simulated step is one left-to-right and one right-to-left sweep over the first $O(T(n))$ cells, a length fixed in advance from $n$ through the time-constructibility of $T$, so the work-tape head position depends only on $|x|$ and the step number. The source asserts that, with some care, all head movements of the simulating machine are of this form, the input and output heads included (Remark 1.10); in the plain quadratic simulation the input and output tapes are still used as the simulated machine uses them, so that care is part of the construction.

## Depends on

- [Textbook multitape machines](../../complexity-classes/time-and-space-complexity-classes/logspace-uniform-circuit-characterization/textbook-multitape-polynomial-time.md): the one-sided tapes, including the read/write output tape, and the one-bit decision convention. The polynomial time bound on that page is not assumed here.

## Proof depends on

For the [local binary decision machine](../../complexity-classes/machine-models-and-simulation-overheads/oblivious-sweep/machine.md), the following results take the horizon $H(n)$ as given for inputs of length $n$:

- [Verdict, movement trace and exact tick count of the packed-track simulation](../../complexity-classes/machine-models-and-simulation-overheads/oblivious-sweep/simulation.md)
- [Preservation of early decisions and equality of input, work and output head positions on equal-length inputs](../../complexity-classes/machine-models-and-simulation-overheads/oblivious-sweep/padded-decision.md)

## Expansion

The remaining prerequisites are:

- The definition of time-constructibility, including $T(n) \ge n$ (statement prerequisite).
- Model comparison: [deterministic time classes on multi-tape machines](../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dtime.md) use CSLib's read-only input, two-way infinite work tapes and write-only output. A formulation in that model needs a definition of obliviousness for every head and a comparison of the two models' time bounds.
- A realization of the packed-track simulation by a single textbook machine with one work tape for a given $k$-tape decider. The simulation must account for the source alphabet, start markers and read/write output tape. The $O(T(n)^2)$ bound and obliviousness of every head must cover the construction of the schedule from the input length as well as the scheduled run (proof prerequisite). The [quadratic overhead of the single-tape emulation](../../complexity-classes/machine-models-and-simulation-overheads/quadratic-overhead-of-single-tape-simulation/exists-tm0-run-of-tm2-run.md) concerns multi-stack machines and does not give oblivious head movement.

The [logarithmic-space head schedule](../../complexity-classes/time-and-space-complexity-classes/logspace-uniform-circuit-characterization/logspace-head-schedule.md)
uses this quadratic sweep construction with additional control over the head
positions.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, web draft of 2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Remark 1.5 (time-constructible functions, which satisfy $T(n) \ge n$), Claim 1.9 (simulation with one work tape plus input and output tapes in time $5kT(n)^2$) and Remark 1.10 (the head movements of the simulating machine can be made independent of the tape contents and dependent only on the input length); Exercise 8 defines obliviousness for each of the machine's heads and restates the quadratic bound. The additional two-tape refinement of that exercise is not part of this statement.
- CSLib, [`Configuration.lean` at commit `22b39634cb3dc80d829683ad1f65c5680b722309`](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Computability/Machines/Turing/MultiTape/Configuration.lean): the module's model description and `Cfg` distinguish the read-only input, two-way work tapes and write-only output used in the scoping item above.
