# Brown's collegium theorem for acyclic rules

Even the weak requirement that strict social preference never cycles forces concentration of power: an independent, Paretian, neutral and monotone rule with at least as many alternatives as voters has a nonempty collegium, whose members each hold a veto.

**Setting.** Let $N=\{1,\dots,n\}$ with $n\ge 2$ and let $X$ be finite with $|X|\ge 2$. A rule $F$ assigns to each profile $(\succ_i)_{i\in N}$ of linear orders on $X$ an asymmetric relation $P$ (strict social preference). It satisfies IIA and weak Pareto, is *neutral* (relabelling alternatives relabels $P$ accordingly) and *monotone* (if $x\,P\,y$ and the set of voters preferring $x$ to $y$ weakly grows, $x\,P\,y$ persists). $F$ is *acyclic* if $P$ has no cycle $x_1\,P\,x_2\,P\cdots P\,x_k\,P\,x_1$ at any profile. The decisive family $\mathcal D$ and the collegium are as in [Oligarchy and collegium of a decision rule](oligarchy-and-collegium.md); $(N,\mathcal D)$ is a simple game with Nakamura number $\nu$ as in [Nakamura number of a simple game](nakamura-number-of-simple-game.md).

**Theorem (Brown 1975).** For such a rule, acyclicity at every profile holds if and only if $|X|<\nu$. Consequently, if $F$ is acyclic and

$$
|X|\ \ge\ n,
$$

then the collegium $\bigcap_{S\in\mathcal D}S$ is nonempty, and every member of it has a veto.

## Expansion

- From IIA, neutrality and monotonicity, show the strict social preference is x P y iff the set of voters preferring x to y is decisive, and that the decisive family is a simple game.
- If the collegium were empty, each voter is excluded by some decisive coalition, so at most n decisive coalitions have empty intersection and the Nakamura number is at most n.
- Apply Nakamura's theorem: with |X| at least that number, some profile of linear orders yields a strict social cycle, contradicting acyclicity.
- Conclude the collegium is nonempty, so its members hold vetoes.

## Depends on

- [Oligarchy and collegium of a decision rule](oligarchy-and-collegium.md)
- [Nakamura number of a simple game](nakamura-number-of-simple-game.md)

## Proof depends on

- [Nakamura's theorem on the core of simple games](nakamura-number-core-theorem.md)
- [Nakamura number of a simple game](nakamura-number-of-simple-game.md)

## Sources

- [Brown (1975), Aggregation of preferences, Quarterly Journal of Economics 89, 456-469 (Cowles Foundation Paper 431)](https://www.researchgate.net/publication/24092413_Aggregation_of_Preferences)
