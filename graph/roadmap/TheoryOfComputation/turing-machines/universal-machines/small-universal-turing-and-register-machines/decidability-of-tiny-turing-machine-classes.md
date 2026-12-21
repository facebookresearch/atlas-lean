# Non-universality and decidability of the smallest Turing machine classes

Under the standard blank-background model with at least one halting transition, the halting problem is decidable for every Turing machine in $(1, n)$, $(m, 1)$, $(2, 2)$, and $(3, 2)$, proving that none of these state-symbol classes contains a strongly universal machine.

Consider deterministic single-tape Turing machines $M \in \mathrm{TM}(m, n)$ operating on finitely initialized (blank-background) tapes with at least one halting transition (an undefined pair in $\delta$).

**Theorem (Shannon; Hermann; Pavlotskaya; Kudlek).** The halting problem (given any finite initial tape configuration, decide whether $M$ halts) is decidable for every machine $M$ in the following classes:

1. $\mathrm{TM}(m, 1)$ for every $m \ge 1$ (a single tape symbol cannot store information, so the machine is a finite automaton);
2. $\mathrm{TM}(1, n)$ for every $n \ge 1$ (Shannon 1956; Hermann 1968: a single-state machine moves monotonically or oscillates in a bounded region);
3. $\mathrm{TM}(2, 2)$ (Pavlotskaya 1973; Kudlek 1996: exhaustive structural classification of all $2$-state, $2$-symbol machines with a halt transition shows every computation has decidable halting);
4. $\mathrm{TM}(3, 2)$ (Pavlotskaya 1978: every $3$-state, $2$-symbol machine with a halt transition has a decidable halting problem).

Consequently, no strongly universal Turing machine exists in $(1, n)$, $(m, 1)$, $(2, 2)$, or $(3, 2)$. (Pavlotskaya 1973 also announced decidability for $(2, 3)$ with a halt transition without publishing a full proof; the $(2, 3)$ boundary is tracked separately in the universality frontier.)

**Proof sketch.** For $(1, n)$, the sole state maps each symbol to a fixed write and direction, so once the head leaves the finite input it executes a fixed loop on blanks; for $(2, 2)$ and $(3, 2)$, Kudlek and Pavlotskaya classify all transition tables up to symmetry, showing that every machine without immediate halting reduces to finite-state / regular tape trajectories or simple periodic sweeping patterns whose halting is decidable.

## Depends on

- [State-symbol complexity and strong, semi-weak, and weak universality](state-symbol-complexity-of-universal-turing-machines.md)
- [Halting is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Proof depends on

- [State-symbol complexity and strong, semi-weak, and weak universality](state-symbol-complexity-of-universal-turing-machines.md)
- [Halting is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- C. E. Shannon, "A universal Turing machine with two internal states", in *Automata Studies*, Annals of Mathematics Studies 34, Princeton University Press, 1956, pp. 157–165, [doi:10.1515/9781400882618-007](https://doi.org/10.1515/9781400882618-007) (non-universality of $(1, n)$).
- G. T. Hermann, "The uniform halting problem for generalized one state Turing machines", in *9th Annual Symposium on Switching and Automata Theory (SWAT / FOCS 1968)*, IEEE, 1968, pp. 368–372, [doi:10.1109/SWAT.1968.31](https://doi.org/10.1109/SWAT.1968.31) (decidability of one-state machines).
- M. Kudlek, "Small deterministic Turing machines", *Theoretical Computer Science* 168(2):241–255, 1996, [doi:10.1016/S0304-3975(96)00078-3](https://doi.org/10.1016/S0304-3975(96)00078-3) (Theorem 1: decidability of halting for $\mathrm{TM}(2, 2)$).
- L. M. Pavlotskaya, "Solvability of the halting problem for certain classes of Turing machines", *Mathematical Notes of the Academy of Sciences of the USSR* 13(6):537–541, 1973, [doi:10.1007/BF01163965](https://doi.org/10.1007/BF01163965) (decidability of $(2, 2)$) and "Sufficient conditions for the halting problem to be decidable for Turing machines", *Problemy Kibernetiki* 33:91–118, 1978 (decidability of $(3, 2)$).
- M. Margenstern, "Frontier between decidability and undecidability: a survey", *Theoretical Computer Science* 231(2):217–251, 2000, [doi:10.1016/S0304-3975(99)00102-4](https://doi.org/10.1016/S0304-3975(99)00102-4) (Section 2: non-universality curve for small Turing machines).
