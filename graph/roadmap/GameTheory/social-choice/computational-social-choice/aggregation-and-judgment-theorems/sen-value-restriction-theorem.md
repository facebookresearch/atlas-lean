# Sen's value-restriction possibility theorem

Pairwise majority voting produces a transitive social ranking whenever every triple of alternatives is value-restricted and, on each triple, the number of voters who are not completely indifferent is odd.

**Setting.** Let $N$ be a finite set of voters, $X$ a set of alternatives with $|X|\ge 3$, and $R=(R_i)_{i\in N}$ a profile of weak orders. The *majority relation* $R_M$ is

$$
x\,R_M\,y \iff |\{i : x\,P_i\,y\}|\ \ge\ |\{i : y\,P_i\,x\}| .
$$

Concerned voters and value restriction are as in [Value-restricted preference profile](value-restricted-profile.md).

**Theorem (Sen 1966).** If the profile $R$ is value-restricted and, for every triple $T\subseteq X$, the number of voters concerned with $T$ is odd, then $R_M$ is transitive, hence a weak order on $X$.

Single-peakedness on each triple is a special case, so the theorem contains Black's median voter theorem for odd electorates.

## Depends on

- [Value-restricted preference profile](value-restricted-profile.md)

## Proof depends on

- [Value-restricted preference profile](value-restricted-profile.md)

## Sources

- [Sen (1966), A possibility theorem on majority decisions, Econometrica 34, 491-499](https://doi.org/10.2307/1909947)
