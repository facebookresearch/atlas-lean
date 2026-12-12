# Lazy cellular automata

A one-dimensional synchronous automaton whose rules are partial, so that a square may stay undecided instead of taking a state.

**Definition.** A *lazy cellular automaton* with radius $r$ is a tuple $(S, \lambda, S_0, R)$, where $S$ is a finite set of states, $\lambda$ is an extra *lazy* or undecided state not in $S$, the initial condition is a map $S_0 : \mathbb{Z} \to S \cup \{\lambda\}$, and $R$ is a set of partial rules. A *partial rule* is a pair $\pi \to s$ with $s \in S$ and $\pi = (\pi_{-r}, \ldots, \pi_r) \in (S \cup \{*\})^{2r+1}$ a *pattern*, in which the wildcard $*$ matches anything. The pattern $\pi$ matches at position $x$ and time $t$ if for each $k$ either $\pi_k = *$ or the state at $x + k$ at time $t$ is $\pi_k$.

The automaton is synchronous: writing $S_t : \mathbb{Z} \to S \cup \{\lambda\}$ for the configuration at time $t$, the state at $x$ and time $t+1$ is determined by the rules that match at $x$ and time $t$. Unlike an ordinary cellular automaton, the rules need not cover every case and may conflict, so a square can remain $\lambda$. The automaton *halts* when every square is $\lambda$ at some finite time.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666, 2018, doi:[10.1137/16M1091964](https://doi.org/10.1137/16M1091964); read in arXiv:1508.00161v2 ([arXiv](https://arxiv.org/abs/1508.00161v2)), whose numbering is used and whose published numbering and text were not checked: Section 5.1, where lazy cellular automata and their partial rules are defined, and Corollary 1, where halting is "all states are λ at some finite time".
