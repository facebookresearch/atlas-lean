# Barbera-Peleg continuous preferences theorem

The Gibbard-Satterthwaite theorem extends to infinite spaces of alternatives: on a metric space with all continuous preferences admissible, every strategy-proof rule whose range contains at least three alternatives is dictatorial.

**Setting.** Let $(X,d)$ be a metric space and $\mathcal C$ the set of continuous weak orders on $X$ (upper and lower contour sets closed). For $N=\{1,\dots,n\}$, a voting scheme $f:\mathcal C^N\to X$ is strategy-proof if for all $i$, $R$ and $R'_i$,

$$
f(R)\ R_i\ f(R'_i,R_{-i}).
$$

**Theorem (Barberà-Peleg 1990).** If $f$ is strategy-proof and its range $f(\mathcal C^N)$ contains at least three alternatives, then $f$ is dictatorial: there is $d\in N$ such that for every profile $R$, $f(R)\,R_d\,y$ for all $y$ in the range of $f$.

## Expansion

- Show that strategy-proofness implies this form of monotonicity on the domain of continuous preferences: if $x$ is chosen and one voter changes to a preference in which every other alternative that was weakly below $x$ is strictly below it, then $x$ is still chosen. It is not enough that the weak lower contour set of $x$ does not shrink, since a new tie at $x$ can switch the winner.
- Use continuity to construct preferences that isolate any three points of the range, reducing to a finite Gibbard-Satterthwaite argument on those points.
- Glue the local dictators across overlapping triples of the range to a single global dictator.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Barberà and Peleg (1990), Strategy-proof voting schemes with continuous preferences, Social Choice and Welfare 7, 31-38](https://doi.org/10.1007/bf01832918)
