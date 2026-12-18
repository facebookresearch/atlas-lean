# Progressive region runs lift to timed runs

This page asks which runs of the region automaton of a timed automaton come from actual timed runs, and singles out the progressive ones, in which no clock stays forever below its largest constant without being reset.

Let $\mathcal{A}$ be a timed automaton with locations $S$, initial locations $S_0$, clocks $C$ and edges $(s, s', a, \lambda, \delta)$ carrying a clock constraint $\delta$ and a set $\lambda \subseteq C$ of clocks to reset, and use the [clock regions](clock-regions-of-timed-automata.md) of $\mathcal{A}$: a clock valuation $\nu$ assigns a nonnegative real to each clock, $[\nu]$ is the clock region containing $\nu$, $[\mathbf{0}]$ is the region of the valuation that is $0$ on every clock, and $c_x$ is the largest integer constant that the clock $x$ is compared with in the clock constraints of $\mathcal{A}$. For $t \in \mathbb{R}$, $\nu + t$ adds $t$ to every clock; $[\lambda \mapsto 0]\nu$ sets the clocks of $\lambda$ to $0$; a region satisfies a constraint when its valuations do; and $[\lambda \mapsto 0]\alpha''$ is the region of the valuations of $\alpha''$ with the clocks of $\lambda$ set to $0$.

A region $\alpha'$ is a *time-successor* of a region $\alpha$ if for each $\nu \in \alpha$ there is a positive $t \in \mathbb{R}$ with $\nu + t \in \alpha'$, matching the strictly increasing time sequences of timed runs. The *region automaton* $R(\mathcal{A})$ has states $(s, \alpha)$ for $s \in S$ and clock regions $\alpha$, initial states $(s_0, [\mathbf{0}])$ for $s_0 \in S_0$, and an $a$-labelled edge from $(s, \alpha)$ to $(s', \alpha')$ whenever $\mathcal{A}$ has an edge $(s, s', a, \lambda, \delta)$ and a time-successor $\alpha''$ of $\alpha$ satisfies $\delta$ and $\alpha' = [\lambda \mapsto 0]\alpha''$. A run of $R(\mathcal{A})$ over letters $a_1 a_2 \cdots$ starts at an initial state and follows an $a_i$-labelled edge at each step $i$.

A *time sequence* $\tau_1 < \tau_2 < \cdots$ is a strictly increasing, unbounded sequence of positive reals; put $\tau_0 = 0$. A *run* $(s_i, \nu_i)_i$ of $\mathcal{A}$ over letters $a_1 a_2 \cdots$ and a time sequence $(\tau_i)_i$ has $s_0 \in S_0$, $\nu_0$ equal to $0$ on every clock, and for each $i \ge 1$ an edge $(s_{i-1}, s_i, a_i, \lambda_i, \delta_i)$ of $\mathcal{A}$ such that $\nu_{i-1} + \tau_i - \tau_{i-1}$ satisfies $\delta_i$ and $\nu_i = [\lambda_i \mapsto 0](\nu_{i-1} + \tau_i - \tau_{i-1})$. Its *projection* is the sequence $(s_i, [\nu_i])_i$.

**Theorem.** Every progressive run of $R(\mathcal{A})$, one in which every clock $x$ infinitely often lies in a region satisfying $x = 0 \vee x > c_x$, is the projection of a run of $\mathcal{A}$ over some time sequence.

## Depends on

- [Clock regions of timed automata](clock-regions-of-timed-automata.md)

## Proof depends on

- [Clock regions of timed automata](clock-regions-of-timed-automata.md)

## Sources

- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994: Theorem 4.14.
