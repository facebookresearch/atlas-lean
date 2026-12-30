# Cyclic tag systems that signal the halting of a Turing machine

There is an algorithm that takes a single-tape Turing machine $M$ with a finite tape alphabet and finitely many states, and an input word $x$ of $M$, and returns a [cyclic tag system](cyclic-tag-systems.md) with appendants $\beta_0, \dots, \beta_{m-1}$, an index $h$ with $0 < h < m$, and a tape $w \in \{Y, N\}^*$, such that $M$ [halts](../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md) on $x$ if and only if the run of the cyclic tag system from phase $0$ and tape $w$ reaches a configuration with phase $h$ whose tape begins with $Y$.

In other words, the system appends the appendant $\beta_h$ exactly when $M$ halts.

## Depends on

- [Cyclic tag systems](cyclic-tag-systems.md)
- [Halting of a single-tape machine](../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

- [Tag systems emulate Turing machines](tag-systems-emulate-turing-machines.md)
- [Cyclic tag systems emulate tag systems](cyclic-tag-systems-emulate-tag-systems.md)

## Expansion

A good expansion starts by finding the place in the second source below that gives a cyclic tag system for a Turing machine with an appendant that is appended exactly when the
machine halts, and by checking the statement against it and against the first source at its locator. It then has a page for this system, and one for the passage to a
system whose index $h$ is positive.

## Sources

- T. Neary, "Undecidability in binary tag systems and the Post correspondence problem for five pairs of words", in *32nd Symposium on Theoretical Aspects of Computer Science (STACS 2015)*, LIPIcs 30, pp. 649–661, 2015, <https://drops.dagstuhl.de/storage/00lipics/lipics-vol030-stacs2015/LIPIcs.STACS.2015.649/LIPIcs.STACS.2015.649.pdf>, proof of Lemma 9, p. 655, which states that a cyclic tag system simulates an arbitrary Turing machine and appends a distinguished appendant if and only if the machine halts, and takes this from the next paper.
- T. Neary and D. Woods, "P-completeness of cellular automaton Rule 110", in *Automata, Languages and Programming (ICALP 2006), Part I*, LNCS 4051, Springer, 2006, pp. 132–143 (not read; unverified).
- The condition $h > 0$ is derived here.
