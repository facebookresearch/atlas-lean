# Functionality of polynomial register automata on a one-letter alphabet is undecidable

Fix the alphabet consisting of one unary symbol $a$ and one nullary symbol $\bot$. No algorithm decides, given a finite description of a bottom-up register automaton over this alphabet with registers in $\mathbb Q[x]$ and operations $+$, $\times$ and polynomial composition, whether its output relation is single-valued. Thus the question is whether, for every $k\ge 0$, any two outputs on $a^k\bot$ are equal. There need not be an output, and the automaton need not be deterministic.

**Proof sketch.** In the proof of Theorem 20 the letter $a$ no longer specifies a counter-machine transition. Instead the simulator guesses a transition for each occurrence of $a$. The reduction also permits the constant-zero computation. A wrong guess yields zero; a valid length-$k$ run ending in the target gives a nonzero output on the same input as the zero computation. Consequently the resulting relation is single-valued exactly when the target state is unreachable.

## Depends on

- [Finite descriptions of polynomial register automata](polynomial-register-automaton-descriptions.md)
- [Monadic input](monadic.md)
- [Functionality of the output relation](functional.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of two-counter control-state reachability](two-counter-control-state-reachability.md)
- [Zeroness of the counter-machine simulator](zeroness-of-the-counter-machine-simulator.md)

## Sources

- A. Boiret, R. Piórkowski and J. Schmude, [“Reducing Transducer Equivalence to Register Automata Problems Solved by ‘Hilbert Method’”](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.48), FSTTCS 2018, §2, Definition 3 and functionality, pp. 48:4–48:5; §4, p. 48:14, the nondeterministic choice with the zero automaton and Theorem 20, second assertion and its proof.
