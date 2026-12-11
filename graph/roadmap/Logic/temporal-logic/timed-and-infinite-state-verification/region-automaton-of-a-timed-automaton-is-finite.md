# Region automaton of a timed automaton is finite

This page is about the size of the region automaton, the abstraction of a timed automaton built from its clock regions, and asks how many states it has.

Let $\mathcal{A}$ be a timed automaton with locations $S$, initial locations $S_0$, clocks $C$ and edges $(s, s', a, \lambda, \delta)$ carrying a clock constraint $\delta$ and a set $\lambda \subseteq C$ of clocks to reset, and use the [clock regions](clock-regions-of-timed-automata.md) of $\mathcal{A}$: a clock valuation $\nu$ assigns a nonnegative real to each clock, $[\nu]$ is the clock region containing $\nu$, and $[\mathbf{0}]$ is the region of the valuation that is $0$ on every clock. For $t \in \mathbb{R}$, $\nu + t$ adds $t$ to every clock; a region satisfies $\delta$ when its valuations do; and $[\lambda \mapsto 0]\alpha''$ is the region of the valuations of $\alpha''$ with the clocks of $\lambda$ set to $0$.

A region $\alpha'$ is a *time-successor* of a region $\alpha$ if for each $\nu \in \alpha$ there is a positive $t \in \mathbb{R}$ with $\nu + t \in \alpha'$, matching the strictly increasing time sequences of timed runs. The *region automaton* $R(\mathcal{A})$ has states $(s, \alpha)$ for $s \in S$ and clock regions $\alpha$, initial states $(s_0, [\mathbf{0}])$ for $s_0 \in S_0$, and an $a$-labelled edge from $(s, \alpha)$ to $(s', \alpha')$ whenever $\mathcal{A}$ has an edge $(s, s', a, \lambda, \delta)$ and a time-successor $\alpha''$ of $\alpha$ satisfies $\delta$ and $\alpha' = [\lambda \mapsto 0]\alpha''$.

**Theorem.** $R(\mathcal{A})$ is finite: it has at most $|S|$ times the number of clock regions states.

## Depends on

- [Clock regions of timed automata](clock-regions-of-timed-automata.md)

## Proof depends on

- [Clock regions of timed automata](clock-regions-of-timed-automata.md)

## Sources

- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994: the size bound on $R(\mathcal{A})$ after Example 4.9.
