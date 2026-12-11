# Timed output language of a delay-block automaton

The timed output language $L(A)$ of an automaton with delay blocks $A$ is the set of timed words produced by its generating runs. A timed word here is a finite sequence of pairs $(\sigma,s)$ consisting of a letter and a nonnegative integer timestamp, with nondecreasing timestamps.

Start the run at time zero. For each transition that schedules a letter $\sigma$ with delay $d$, record $(\sigma,k+d)$, where $k$ is the number of tick transitions **before** that transition. Silent transitions record nothing. Sort all recorded pairs by timestamp, retaining their order in the run when the timestamps agree. This includes letters still pending when the run ends at an accepting location: no further tick transition is required. A generating run that schedules no letters produces the empty word.

## Depends on

- [Finite automata with delay blocks](delay-block-automaton.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, T. A. Henzinger and V. S. Prabhu, [*Finite automata with time-delay blocks*](https://doi.org/10.1145/2380356.2380370), EMSOFT 2012; [extended version](https://arxiv.org/abs/1207.7019v4), §2, “Discrete Timed words,” the function `outword`, and “Output languages of ADBs.”
