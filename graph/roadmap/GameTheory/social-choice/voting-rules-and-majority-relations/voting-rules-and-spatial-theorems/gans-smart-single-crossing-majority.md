# Gans-Smart single-crossing majority theorem

When voters can be ordered so that preferences between any two ordered alternatives cross at most once, the majority relation coincides with the median voter's preference; hence it is transitive, and the median voter's favorite is the Condorcet winner if the median voter has a favorite.

**Setting.** Let $X$ be a set of alternatives with a linear order $<_X$, and let $n=2k+1\ge 1$ voters, indexed $1<2<\dots<n$, have strict preferences $\succ_i$ on $X$. The profile is single-crossing if for all $x<_X y$ and $i<j$,

$$
y\succ_i x\ \Longrightarrow\ y\succ_j x .
$$

Alternative $x$ beats $y$ by majority if more than $n/2$ voters prefer $x$ to $y$. Let $\mathrm{med}=k+1$ be the median voter.

**Theorem (Gans and Smart 1996).** For a single-crossing profile with an odd number of voters, for all distinct $x,y\in X$,

$$
x\ \text{beats}\ y\ \text{by majority}\iff x\succ_{\mathrm{med}} y .
$$

Thus the majority relation is a strict linear order, and an alternative is a Condorcet winner if and only if it is the median voter's most preferred alternative; such a winner exists exactly when the median voter has a most preferred alternative, as when $X$ is finite and nonempty.

**Proof.** For $x<_X y$ the voters preferring $y$ form an upper interval $\{j: j\ge t\}$ by single crossing, so they are a majority iff they include the median voter.

**Conventions.** With an even number of voters, $x$ beats $y$ iff both middle voters prefer $x$, and the weak majority relation can have ties.

## Depends on

None.

## Proof depends on

None.

## Sources

- Gans, J. S., Smart, M. (1996). [Majority voting with single-crossing preferences](https://doi.org/10.1016/0047-2727(95)01503-5). Journal of Public Economics 59, 219-237.
