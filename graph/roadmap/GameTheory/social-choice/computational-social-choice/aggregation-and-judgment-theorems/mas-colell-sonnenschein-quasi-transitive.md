# Mas-Colell-Sonnenschein theorem on quasi-transitive rules

Weakening transitivity of social preference to transitivity of its strict part does not escape Arrow's problem: some voter gets a veto, and if the rule must also respond positively to individual changes, a dictator reappears once there are at least three voters.

**Setting.** Let $N=\{1,\dots,n\}$ and $X$ finite with $|X|\ge 3$. An aggregation rule $F$ maps each profile $R\in\mathcal R(X)^N$ of weak orders to a reflexive complete relation $F(R)$ whose strict part $P$ is transitive (*quasi-transitivity*). $F$ satisfies IIA and weak Pareto. It is *positively responsive* if for all $x\ne y$ and profiles $R,R'$ such that $R'_j=R_j$ on $\{x,y\}$ for $j\ne k$, while for voter $k$ either $y\,P_k\,x$ and $x\,R'_k\,y$, or $x\,I_k\,y$ and $x\,P'_k\,y$, the relation $x\,F(R)\,y$ implies $x\,P'\,y$. Vetoes and dictators are as in [Oligarchy and collegium of a decision rule](oligarchy-and-collegium.md).

**Theorem (Mas-Colell-Sonnenschein 1972).**

1. If $F$ is quasi-transitive and satisfies IIA and weak Pareto, then some voter has a veto.
2. If, in addition, $F$ is positively responsive and $n\ge 3$, then $F$ is dictatorial: there is $d$ with

    $$
    x\,P_d\,y\ \Longrightarrow\ x\,P\,y \quad\text{for all profiles and all } x,y\in X.
    $$

The bound $n\ge 3$ cannot be dropped: for $n=2$ the strong Pareto rule is quasi-transitive, IIA, Paretian, positively responsive and non-dictatorial.

## Expansion

- Show that quasi-transitivity, weak Pareto and IIA give a vetoer, via the oligarchy obtained from field expansion on decisive coalitions.
- Under positive responsiveness and for $n\ge3$, show that an oligarchy with two or more members is impossible: two members who rank x and y oppositely keep the pair socially indifferent by their vetoes, while a third voter who raises x would have to turn the indifference into a strict preference.
- Conclude for $n\ge3$ that the oligarchy is a single voter, who is then a dictator.
- Exhibit the two-voter strong Pareto rule to show the bound on n is sharp.

## Depends on

- [Oligarchy and collegium of a decision rule](oligarchy-and-collegium.md)

## Proof depends on

- [Oligarchy and collegium of a decision rule](oligarchy-and-collegium.md)
- [Gibbard's oligarchy theorem](gibbard-oligarchy-theorem.md)

## Sources

- [Mas-Colell and Sonnenschein (1972), General possibility theorems for group decisions, Review of Economic Studies 39, 185-192](https://doi.org/10.2307/2296870)
