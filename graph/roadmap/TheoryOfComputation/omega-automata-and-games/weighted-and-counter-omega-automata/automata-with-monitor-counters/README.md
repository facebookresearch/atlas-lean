# Automata with monitor counters

Automata with monitor counters extend weighted automata on infinite words with integer counters that are started, updated and terminated along a run without influencing the transitions; the values of terminated counters form the sequence to which a value function such as $\sup$ or $\limsup$ is applied.

- [Automata with monitor counters](automata-with-monitor-counters.md)
- [Bounded width for nested weighted automata with sum-valued slaves](bounded-width-nested-sum-automata.md)
- [Translating bounded-width nested sum automata to monitor counters](bounded-width-translation-to-monitor-counters.md)

## Emptiness with eight counters

The classical emptiness question asks, given a deterministic automaton $A$ and a rational threshold $\lambda$, whether some infinite word $w$ has value $A(w)\leq\lambda$. Theorem 5.1 of Chatterjee, Henzinger and Otop states that this question is [undecidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) with eight monitor counters, both when the value function is supremum and when it is limit supremum. The width bound matters: undecidability for nested automata of unrestricted width does not by itself give undecidability for a fixed number of monitor counters. The paper relates these cases to the sum row of its classification of deterministic nested automata.

The proof starts from [undecidability of two-counter halting](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md). The reduction encodes finite computations as blocks of an infinite word. Its target is a nested automaton of width eight that admits a word of value at most zero exactly when the machine has an accepting computation. The translation above then passes from width eight to eight monitor counters. The two parts of the block check are:

- [Boolean consistency of encoded two-counter computations](boolean-consistency-of-computation-blocks.md)
- [The width-eight counter-consistency obligation](width-eight-counter-consistency.md)

In the worked example on p. 16:17 of the proof of Theorem 5.1, the instruction increments the first counter and decrements the second. If $x$ and $x'$ are the old and new values of the first counter, the paper prints the two slave returns $-x+x'+1$ and $x-x'-1$ and gives their maximum as $|x-(x'+1)|$. Checking the returns against the prescribed update is part of the [counter-consistency obligation](width-eight-counter-consistency.md).

## Sources

- K. Chatterjee, T. A. Henzinger and J. Otop, [“Quantitative Automata under Probabilistic Semantics”](https://arxiv.org/pdf/1604.06764v4), *Logical Methods in Computer Science* 15(3):16 (2019), [doi:10.23638/LMCS-15(3:16)2019](https://doi.org/10.23638/LMCS-15%283%3A16%292019), §§3.1–3.3, §4.1 and §5 (Table 1 and Theorem 5.1).
