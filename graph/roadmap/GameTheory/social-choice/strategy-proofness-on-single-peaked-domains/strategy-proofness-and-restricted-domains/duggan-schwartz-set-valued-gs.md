# Duggan-Schwartz theorem for correspondences

Allowing a voting rule to choose sets rather than single winners does not avoid manipulation: if no optimist and no pessimist can gain by lying and every alternative can win outright, then some voter's top choice is always among the winners.

**Setting.** Let $X$ be finite with $|X|\ge 3$ and $N=\{1,\dots,n\}$. A *social choice correspondence* $F$ assigns to every profile $\succ=(\succ_i)$ of linear orders on $X$ a nonempty set $F(\succ)\subseteq X$. For a voter $i$ and a set $S$, let $\max_i S$ and $\min_i S$ be the $\succ_i$-best and $\succ_i$-worst elements. $F$ is *manipulable by an optimist* if for some $\succ$, $i$ and $\succ'_i$,

$$
\max\nolimits_i F(\succ'_i,\succ_{-i})\ \succ_i\ \max\nolimits_i F(\succ),
$$

and *manipulable by a pessimist* if the same holds with $\min_i$ in place of $\max_i$. $F$ is *non-imposed* if for every $x\in X$ some profile has $F(\succ)=\{x\}$.

**Theorem (Duggan-Schwartz 2000).** If $F$ is non-imposed and manipulable neither by an optimist nor by a pessimist, then $F$ has a *weak dictator*: a voter $d$ whose top-ranked alternative belongs to $F(\succ)$ at every profile. For resolute rules this is the Gibbard-Satterthwaite theorem.

## Expansion

- Define the induced resolute rules picking the best and the worst chosen element for a fixed tie-breaking voter and show non-manipulability transfers to monotonicity properties.
- Show the family of coalitions that can force an alternative into the chosen set behaves like decisive coalitions in Arrow's argument.
- Use non-imposition and at least three alternatives to show some voter's top is always chosen.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Duggan and Schwartz (2000), Strategic manipulability without resoluteness or shared beliefs: Gibbard-Satterthwaite generalized, Social Choice and Welfare 17, 85-93](https://doi.org/10.1007/pl00007177)
