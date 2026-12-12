# Region search decides timed Büchi emptiness

This page is about checking whether a timed Büchi automaton accepts any timed word, using the finite region automaton in place of the infinite space of clock valuations.

Let $\mathcal{A}$ be a timed automaton with locations $S$, initial locations $S_0$, clocks $C$ and edges $(s, s', a, \lambda, \delta)$ carrying a clock constraint $\delta$ and a set $\lambda \subseteq C$ of clocks to reset, and use the [clock regions](clock-regions-of-timed-automata.md) of $\mathcal{A}$: a clock valuation $\nu$ assigns a nonnegative real to each clock, $[\mathbf{0}]$ is the region of the valuation that is $0$ on every clock, and $c_x$ is the largest integer constant that the clock $x$ is compared with in the clock constraints of $\mathcal{A}$. For $t \in \mathbb{R}$, $\nu + t$ adds $t$ to every clock; a region satisfies $\delta$ when its valuations do; and $[\lambda \mapsto 0]\alpha''$ is the region of the valuations of $\alpha''$ with the clocks of $\lambda$ set to $0$.

A region $\alpha'$ is a *time-successor* of a region $\alpha$ if for each $\nu \in \alpha$ there is a positive $t \in \mathbb{R}$ with $\nu + t \in \alpha'$, matching the strictly increasing time sequences of timed runs. The *region automaton* $R(\mathcal{A})$ has states $(s, \alpha)$ for $s \in S$ and clock regions $\alpha$, initial states $(s_0, [\mathbf{0}])$ for $s_0 \in S_0$, and an $a$-labelled edge from $(s, \alpha)$ to $(s', \alpha')$ whenever $\mathcal{A}$ has an edge $(s, s', a, \lambda, \delta)$ and a time-successor $\alpha''$ of $\alpha$ satisfies $\delta$ and $\alpha' = [\lambda \mapsto 0]\alpha''$. A run of $R(\mathcal{A})$ starts at an initial state and follows its edges.

A *timed Büchi automaton* is a timed automaton $\mathcal{A}$ with a set $F \subseteq S$ of accepting locations. Its language is the set of timed words, infinite sequences of letters paired with a strictly increasing, unbounded sequence of times, over which $\mathcal{A}$ has a run whose locations lie in $F$ infinitely often. A run of $R(\mathcal{A})$ is *accepting* if its states $(s, \alpha)$ have $s \in F$ infinitely often, and *progressive* if every clock $x$ infinitely often lies in a region satisfying $x = 0 \vee x > c_x$.

**Theorem.** Emptiness of the language of a timed Büchi automaton is decidable by searching $R(\mathcal{A})$ for a progressive accepting run.

## Depends on

- [Clock regions of timed automata](clock-regions-of-timed-automata.md)

## Proof depends on

- [Clock regions of timed automata](clock-regions-of-timed-automata.md)
- [Runs of a timed automaton project to region runs](runs-of-a-timed-automaton-project-to-region-runs.md)
- [Progressive region runs lift to timed runs](progressive-region-runs-lift-to-timed-runs.md)

## Sources

- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994: Theorem 4.16.
