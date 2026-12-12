# Finite voter-model duality with coalescing random walks

Let $\Lambda$ be a finite set of sites, $S$ a finite nonempty set of possible values, and $p(x,y)\ge0$ for distinct sites $x,y$. The voter model is the [finite interacting particle system](poisson-construction-of-finite-interacting-particle-systems.md) in which $x$ copies the current value at $y$ at rate $p(x,y)$. Draw a directed arrow $y\to x$ at each point of an independent [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md) $N_{xy}$ of rate $p(x,y)$. Equivalently, the rate of a change at $x$ to $s\ne\eta(x)$ is $\sum_{y\ne x:\,\eta(y)=s}p(x,y)$.

Fix a deterministic initial configuration $\eta_0$ and a time $t\ge0$. From every $(x,t)$, trace backwards to time $0$, following a copy arrow encountered at its receiver back to its donor. Write $Y^{x,t}_u$ for the site reached after backwards time $u\in[0,t]$. These walks each have rates $p(z,y)$ from $z$ to $y$; distinct lineages evolve as independent walks up to their first meeting, and lineages that meet follow the same path thereafter. On this coupling, almost surely simultaneously for all $x$,

$$\eta_t(x)=\eta_0\bigl(Y^{x,t}_t\bigr).$$

For $S=\{0,1\}$ and $A\subseteq\Lambda$, let $A_t$ be the set of terminal sites at time $t$ of coalescing walks started from $A$ (in the backwards clock, started at time $0$). Then

$$\mathbb P^{\eta_0}(\eta_t\equiv1\text{ on }A)=\mathbb P(\eta_0\equiv1\text{ on }A_t).$$

Constant $p(x,y)$ on distinct pairs gives the complete-graph copying chain (the neutral Moran model with the corresponding clock convention); its dual walks coalesce on the complete graph.

## Proof

There are finitely many arrows in $[0,t]$ almost surely and no simultaneous ones. Independent increments give the Markov property for the forward chain. A single ring of the clock indexed by $(x,y)$ in a small interval of length $h$ has probability $p(x,y)h+O(h^2)$, and multiple rings have probability $O(h^2)$. Thus $P_h=I+hQ+O(h^2)$ for the rate matrix $Q$ of the displayed changes. As in the construction proof, the finite transition semigroup and the initial law determine the finite-dimensional distributions and hence the coordinate path law. At each copy event, a value at the receiver immediately after the event is the donor's value immediately before it; any other site's value is unaffected. Applying this rule successively to the arrows in decreasing time proves the pathwise identity. If two traces are at the same site and time, the next backwards update is the same for both.

Reflecting the clock points in $[0,t]$ preserves their joint distribution: the intensities are constant, increments over disjoint intervals remain independent, and the different ordered pairs remain independent. No clock has a point at the fixed endpoints almost surely; take the right-continuous version in backwards time at an arrow. A trace at $z$ jumps exactly when a clock indexed by $(z,y)$ rings. Before a meeting, the clocks for the distinct current receivers are disjoint, so the first-event rates are those of the independent walks stopped at their meeting. After coalescence a shared trace has those same rates. Applying the same generator-to-semigroup calculation to the finite tuple of trace sites identifies their joint law, including the joint update of all coinciding traces. The binary formula follows by applying the pathwise identity at every site of $A$, including the vacuous case $A=\varnothing$.

## Depends on

- [Poisson construction of finite interacting particle systems](poisson-construction-of-finite-interacting-particle-systems.md)
- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Superposition of independent Poisson processes](../../../point-processes/poisson-processes/add.md)
- [The finite transition semigroup](../the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [Finite-dimensional distributions of the constructed chain](ctmc-input-measure-real-ctmc-path-fdd.md)

## Sources

- J. M. Swart, [*A Course in Interacting Particle Systems*](https://arxiv.org/abs/1703.10007v1), §1.2 (copy maps), §2.3 (Poisson flows), and §6.2, Proposition 6.1 and equation (6.9) (reversed arrows and the coalescing-walk dual). Here the finite arrow construction gives the simultaneous identity for arbitrary finite $S$.
- T. M. Liggett, *Interacting Particle Systems*, Springer, 1985 (voter-model duality).
