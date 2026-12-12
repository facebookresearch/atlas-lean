# Value-restricted preference profile

A profile is value-restricted when, on every triple of alternatives, all voters who care about the triple agree that some alternative is not best, or not medium, or not worst for them; this is Sen's domain condition for coherent majority voting.

**Setting.** Let $N$ be a finite set of voters and $X$ a set of alternatives with $|X|\ge 3$. A profile $R=(R_i)_{i\in N}$ assigns to each voter a weak order (complete and transitive relation) $R_i$ on $X$, with strict part $P_i$ and indifference $I_i$. For a triple $T=\{x,y,z\}\subseteq X$, voter $i$ is *concerned* with $T$ unless $x\,I_i\,y\,I_i\,z$.

**Definition (best, medium, worst).** For a concerned voter $i$ and $a\in T$ with $T=\{a,b,c\}$: $a$ is *best* for $i$ in $T$ if $a\,R_i\,b$ and $a\,R_i\,c$; $a$ is *worst* if $b\,R_i\,a$ and $c\,R_i\,a$; $a$ is *medium* if $b\,R_i\,a\,R_i\,c$ or $c\,R_i\,a\,R_i\,b$.

**Definition (value restriction).** The profile is *value-restricted on* $T$ if there exist $a\in T$ and a position $\pi\in\{\text{best},\text{medium},\text{worst}\}$ such that $a$ is not in position $\pi$ for any voter concerned with $T$. It is *value-restricted* if it is value-restricted on every triple $T\subseteq X$.

Single-peaked profiles (some alternative is never worst on each triple), single-caved profiles (some alternative never best) and group-separable profiles (some alternative never medium) are value-restricted.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Sen (1966), A possibility theorem on majority decisions, Econometrica 34, 491-499](https://doi.org/10.2307/1909947)
