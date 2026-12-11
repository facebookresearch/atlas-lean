# Trace equivalence of one-counter nets

Trace inclusion asks whether every finite word executable by one process is executable by another. Trace equivalence asks whether their sets of executable words are equal. Both problems are undecidable for one-counter nets, even though these nets cannot test for zero. The processes may belong to separate nets over the same alphabet, or to their two components in a disjoint union.

- [Finite traces of a one-counter net process](finite-traces-of-a-net-process.md)
- [Maximum reward of a word in a finite automaton](maximum-reward-of-a-word.md)
- [Containment of complete min-cost automata is undecidable](min-cost-containment-is-undecidable.md)
- [Encoding weighted containment by unit counter steps](encoding-weighted-containment-by-unit-counter-steps.md)
- [Undecidability of trace inclusion for one-counter nets](undecidability-of-trace-inclusion.md)
- [Reducing trace inclusion to trace equivalence](inclusion-reduces-to-equivalence.md)
- [Undecidability of trace equivalence for one-counter nets](undecidability-of-trace-equivalence.md)

## Why a suffix can distinguish traces

Hofman, Mayr and Totzke use the counter as an accumulator of rewards. In their proof sketch a fresh letter $d$ leads from each original state to a new state $D$, and $D$ has only a $d$-loop. Both kinds of step subtract one. If a run on $w$ has accumulated $v$, it can perform the suffix $d^v$. When $v$ is the maximum reward in the first automaton and exceeds the maximum in the second, the witness in the accumulator sketch is $w d^v$; in a unit-step net, the decrement suffix $d^v$ must follow the [encoded prefix for $w$](encoding-weighted-containment-by-unit-counter-steps.md). Conversely, if each run on $w$ can be matched by one with at least as much reward, every feasible decrement suffix can be matched. The proof invokes the reduction from inclusion to equivalence for nondeterministic systems. Krob’s [undecidability result for max-plus automata](../../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/equivalence-of-max-plus-weighted-automata-is-undecidable.md) is related; the weighted-containment reference in this proof is Almagor, Boker and Kupferman.

## Related comparisons

Hofman, Mayr and Totzke also report undecidability of **weak** trace inclusion, which ignores silent actions. They cite Jančar, Moller and Sawa and Valiant for earlier undecidability results on one-counter automata with zero tests, and Esparza and Nielsen for the open question on nets. Two contrasts matter: weak **simulation** on one-counter nets is decidable, and so is inclusion when the process on the **left** is finite-state and the one on the right is a one-counter net. The latter follows from the Petri-net result of Jančar, Esparza and Moller cited in §8.

## Sources

- P. Hofman, R. Mayr and P. Totzke, [“Decidability of weak simulation on one-counter nets”](https://doi.org/10.1109/LICS.2013.26), LICS 2013, pp. 203–212; [extended version](https://arxiv.org/abs/1304.4104v2), abstract, §§1–2, §7 (Definition 19 and Theorem 20), and §8 (“Trace Inclusion”).
- S. Almagor, U. Boker and O. Kupferman, [“What’s decidable about weighted automata?”](https://doi.org/10.1007/978-3-642-24372-1_37), ATVA 2011, pp. 482–491, Theorem 4.
