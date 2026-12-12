# Lazy cellular automata

A one-dimensional synchronous automaton whose rules are partial, so a square may stay undecided, and whose rules may conflict, in which case the automaton breaks down.

**Definition.** A *lazy cellular automaton* with radius $r$ is a tuple $(S, \lambda, S_0, R)$, where $S$ is a set of states, $\lambda$ is an extra *lazy* or undecided state not in $S$, the initial condition is a map $S_0 : \mathbb{Z} \to S \cup \{\lambda\}$, and $R$ is a set of partial rules. A *partial rule* is a pair $\pi \to s$ with $s \in S$ and $\pi = (\pi_{-r}, \ldots, \pi_r) \in (S \cup \{*\})^{2r+1}$ a *pattern*, in which the wildcard $*$ matches anything. The pattern matches at position $x$ and time $t$ when for each $k$ either $\pi_k = *$ or the state at $x + k$ at time $t$ is $\pi_k$.

The automaton is synchronous. Write $R_{x,t}$ for the set of rules matching at $x$ and time $t$. If exactly one rule $\pi \to s$ matches, the state of $x$ at time $t+1$ is $s$; if none matches, it is $\lambda$. If two or more match, the automaton *malfunctions* at that time, and the states are undefined from then on. So a conflict is a malfunction, not laziness, and the rules need not cover every case.

An automaton *halts* when it never malfunctions and every square is lazy at some finite time.

## Remarks

The source's claims beyond the statement above. "The automaton is said to halt if it never malfunctions and all but finitely many squares are lazy at some time." (arXiv:1508.00161v2, Section 5.1). Taken literally that holds at time $0$ whenever only finitely many squares start non-lazy, which is the case in the source's own constructions; the reading above, that every square is lazy at some finite time, is the one its later results use.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666, 2018, doi:[10.1137/16M1091964](https://doi.org/10.1137/16M1091964); read in arXiv:1508.00161v2 ([arXiv](https://arxiv.org/abs/1508.00161v2)), whose numbering is used and whose published numbering and text were not checked: Section 5.1, where lazy cellular automata, their partial rules, malfunction and halting are defined.
