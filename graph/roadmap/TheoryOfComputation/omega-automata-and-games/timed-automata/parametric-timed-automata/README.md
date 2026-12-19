# Parametric timed automata

Timed automata with parameters in place of constants: emptiness and universality of reachability, liveness, deadlock and cycle properties, and preservation of the untimed language or traces, are undecidable already with few clocks and parameters.

In §5.1 of [André, Lime and Roux (2022)](https://arxiv.org/pdf/2004.09171v4), Theorem 5.1 states undecidability of AF-emptiness for closed bounded L/U automata with three clocks and two rational parameters. AF asks that **every maximal run** visit a target; by contrast, EF asks that **some run** visit a target, and EF-emptiness is decidable for L/U automata (§1.1.2). The proof of Corollary 5.2 uses $(0,1]$ instead of $[0,1]$ for both parameters. Corollary 5.3 gives the bounded integer-points, integer-points, and bounded PTA variants. For the integer-points condition the proof uses non-strict inequalities, the parameter valuation $(a^-,a^+)=(0,1)$ in each reachable symbolic state's parameter projection, and Lemma 3.4 to obtain integer clock coordinates as well.

- [Halting reduction for AF-emptiness of closed bounded L/U automata](closed-bounded-lu-af-halting-reduction.md)
- [Initial gadget for AF-emptiness of bounded L/U automata](bounded-lu-af-entry-gadget.md)
- [A zero lower bound permits a maximal run that misses the machine entry](zero-lower-bound-allows-the-sink.md)
- [Increment gadget with split lower and upper bounds](bounded-lu-af-increment-gadget.md)
- [Cycle-existence emptiness of parametric timed automata is undecidable](cycle-existence-emptiness-of-parametric-timed.md)
- [Deadlock-existence emptiness of bounded L/U parametric timed automata is undecidable](deadlock-existence-emptiness-of-bounded-l-u.md)
- [EF-emptiness of closed bounded parametric timed automata is undecidable](ef-emptiness-of-closed-bounded-parametric-timed.md)
- [EF-universality of parametric timed automata is undecidable](ef-universality-of-parametric-timed-automata.md)
- [EG-emptiness of L/U parametric timed automata is undecidable](eg-emptiness-of-l-u-parametric-timed-automata.md)
- [Language preservation for one-parameter timed automata is undecidable](language-preservation-for-one-parameter-timed.md)
- [Parametric timed automata](parametric-timed-automata.md)
- [Robust language preservation for parametric timed automata is undecidable](robust-language-preservation-for-parametric.md)
- [Time-bounded EF-emptiness of parametric timed automata is undecidable](time-bounded-ef-emptiness-of-parametric-timed.md)
- [Trace preservation for one-parameter timed automata is undecidable](trace-preservation-for-one-parameter-timed-automata-is-undecidable.md)
- [Language emptiness of parametric timed automata with one integer parameter and three clocks is undecidable](language-emptiness-of-pta-with-one-integer.md)
- [Language preservation for parametric event-recording automata is undecidable](language-preservation-for-parametric-event-recording-automata-is-undecidable.md)
- [TCTL emptiness is undecidable for bounded parametric timed automata with parameters only in upper-bound invariants](tctl-emptiness-is-undecidable-for-bounded-parame.md)
