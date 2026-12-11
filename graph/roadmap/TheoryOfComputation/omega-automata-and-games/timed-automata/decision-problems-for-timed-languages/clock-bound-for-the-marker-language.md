# The marker construction preserves the clock bound

Fix $n\ge 2$, a distinguished letter $a$ in a finite alphabet $\Sigma$, and a fresh marker $c$. From a finite-word timed automaton over $\Sigma$ with at most $n$ clocks accepting a language $L$, one can construct a timed automaton over $\Sigma\cup\{c\}$ with at most $n$ clocks accepting [the marker language $V_n$](clock-minimization-marker-language.md).

The output accepts words with zero or multiple markers. On a word with one marker it accepts if the prefix before the marker is in $L$ or the suffix after the marker is an all-$a$ word with at least $n$ pairs of positions exactly one time unit apart. All delays, including the delay attached to the marker, are strictly positive.

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [The marker language for clock minimization](clock-minimization-marker-language.md)

## Proof depends on

- [The unit-pair language needs exactly n clocks](clocks-for-unit-separated-pairs.md) (the upper bound)

## Sources

- O. Finkel, [“Undecidable problems about timed automata”](https://doi.org/10.1007/11867340_14), FORMATS 2006, LNCS 4202, pp. 187–199; [author's version](https://arxiv.org/pdf/0712.1363v1), §4, construction in the proof of Theorem 2, in particular the paragraph following the definition of $V_{n,3}$.
