# The one-letter guessing automaton is functional exactly when the last state is unreachable

Relabelling every transition symbol of the register automaton of a two-counter machine by one letter gives an automaton that guesses which transition to simulate at each step; it is functional exactly when the last state of the machine is unreachable.

**Theorem.** Let $M$ be a two-counter machine with states $1, \dots, n$, and let $M'$ be its [register automaton](register-automaton-of-a-two-counter-machine.md) over the composition algebra $\mathcal C = (\mathbb Q[x], +, \times, \circ)$, with single state $s$. Let $M''$ be the [bottom-up register automaton](bottom-up-register-automaton.md) over $\mathcal C$ whose input symbols are $\bot$, of rank $0$, and one letter $a$, of rank $1$, whose state, registers, rule for $\bot$ and output are those of $M'$, and which has, for every transition $\tau$ of $M$, a rule $a(s) \to s$ carrying the update of the rule $\tau(s) \to s$ of $M'$. Then $M''$ is [functional](functional.md) if and only if state $n$ is not reachable from state $1$ in $M$.

## Depends on

- [The register automaton of a two-counter machine](register-automaton-of-a-two-counter-machine.md)
- [Composition algebra](composition-algebra.md)
- [Bottom-up register automaton](bottom-up-register-automaton.md)
- [Functionality](functional.md)

## Proof depends on

- [The register automaton of a two-counter machine detects computations reaching the last state](two-counter-runs-and-nonzero-outputs.md)

## Sources

- Adrien Boiret, Radosław Piórkowski and Janusz Schmude, "Reducing Transducer Equivalence to Register Automata Problems Solved by \"Hilbert Method\"", in *FSTTCS 2018*, LIPIcs 122, 2018, pp. 48:1–48:16, doi:[10.4230/LIPIcs.FSTTCS.2018.48](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.48); numbering of arXiv:1806.04361v2 ([arXiv](https://arxiv.org/abs/1806.04361v2)): Section 4, p. 17 (the proof of the second point of Theorem 20: the input alphabet $\{a, \bot\}$, the automaton guessing at each letter which transition to emulate, and the equivalence between its functionality and the unreachability of state $n$).
