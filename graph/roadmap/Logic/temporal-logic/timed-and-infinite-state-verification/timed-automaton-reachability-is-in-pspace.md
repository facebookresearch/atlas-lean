# Timed automaton reachability is in PSPACE

This page asks whether some run of a timed automaton reaches a given location, and how much space it takes to decide this.

Let $\mathcal{A}$ be a timed automaton with locations $S$, initial locations $S_0$, clocks $C$ and edges $(s, s', a, \lambda, \delta)$ carrying a clock constraint $\delta$ and a set $\lambda \subseteq C$ of clocks to reset. A finite run of $\mathcal{A}$ starts in a location of $S_0$ with every clock at $0$, and at each step lets a positive amount of time pass, takes an edge whose constraint $\delta$ the clock values then satisfy, and resets the clocks of its $\lambda$. *Location reachability* asks, for $\mathcal{A}$ and a target location $s_f \in S$, whether some finite run of $\mathcal{A}$ reaches $s_f$.

**Theorem.** Location reachability is decidable in polynomial space.

Location reachability reduces to emptiness: make the target location the only accepting one and give it a self-loop with no constraint and no reset. A finite run reaching it then extends to a time-divergent accepting run.

## Depends on

None.

## Proof depends on

- [Timed Büchi emptiness is PSPACE-complete](timed-b-chi-emptiness-is-pspace-complete.md)

## Sources

- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994: Theorems 4.16 and 4.17.
