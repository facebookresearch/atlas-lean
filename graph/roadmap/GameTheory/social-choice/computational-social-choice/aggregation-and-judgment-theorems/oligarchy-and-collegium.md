# Oligarchy and collegium of a decision rule

A coalition is decisive when its unanimous strict preference always prevails; the collegium is the set of voters common to all decisive coalitions, and an oligarchy is a decisive coalition each of whose members can veto any strict social preference.

**Setting.** Let $N$ be a nonempty set of voters, let $X$ be a set of alternatives with $|X|\ge2$, and let $\mathcal R(X)$ be the set of weak orders on $X$. An *aggregation rule* is a map $F$ assigning to each profile $R=(R_i)_{i\in N}\in\mathcal R(X)^N$ a reflexive complete binary relation $F(R)$ on $X$, with strict part $P$.

**Definition (decisive coalition, collegium).** A coalition $S\subseteq N$ is *decisive* for $F$ if for all profiles $R$ and all distinct $x,y\in X$,

$$
\bigl(x\,P_i\,y\ \text{for all } i\in S\bigr)\ \Longrightarrow\ x\,P\,y .
$$

When the family $\mathcal D$ of decisive coalitions is nonempty, the *collegium* of $F$ is $\bigcap_{S\in\mathcal D}S$, and $F$ is *collegial* if the collegium is nonempty.

**Definition (veto, oligarchy).** Voter $i$ has a *veto* if $x\,P_i\,y$ implies $x\,F(R)\,y$ (that is, not $y\,P\,x$) for all profiles $R$ and all $x,y$. A nonempty coalition $O\subseteq N$ is an *oligarchy* if $O$ is decisive and every member of $O$ has a veto; $F$ is *oligarchic* if an oligarchy exists. An oligarchy, when it exists, is unique and equals the collegium; an oligarchy of size one is a dictator.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Gibbard (2014), Intransitive social indifference and the Arrow dilemma, Review of Economic Design 18, 3-10](https://doi.org/10.1007/s10058-014-0158-1)
- [Mas-Colell and Sonnenschein (1972), General possibility theorems for group decisions, Review of Economic Studies 39, 185-192](https://doi.org/10.2307/2296870)
