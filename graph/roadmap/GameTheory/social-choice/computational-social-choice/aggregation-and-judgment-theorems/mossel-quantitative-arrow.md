# Mossel's quantitative Arrow theorem

A pairwise voting rule that is far from every rule that always yields a transitive outcome produces an intransitive outcome with probability bounded below independently of the number of voters, when rankings are drawn uniformly at random.

**Setting.** Let $n\ge 1$ voters each hold a linear order on a set $A$ of $k\ge 3$ alternatives, drawn independently and uniformly (impartial culture); write $\sigma$ for the random profile. A *constitution* $F$ satisfying IIA assigns to each pair $a\ne b$ a Boolean function $f^{ab}:\{-1,1\}^n\to\{-1,1\}$ with $f^{ba}(-v)=-f^{ab}(v)$ when each input bit records support for its ordered pair; the outcome $F(\sigma)$ is a tournament on $A$. Let $\mathcal F_k(n)$ be the set of IIA constitutions whose outcome is transitive at every profile. They use a fixed ordering of blocks, a dictator or inverse dictator within each block of size at least three, and an arbitrary binary rule within a two-element block. The distance of $F$ from $\mathcal F_k(n)$ is

$$
d(F,\mathcal F_k(n))=\min_{G\in\mathcal F_k(n)}\Pr[F(\sigma)\ne G(\sigma)].
$$

**Theorem (Mossel 2012).** For every $k\ge 3$ and $\varepsilon>0$ there is $\delta=\delta(\varepsilon,k)>0$ such that for every $n\ge 1$ and every IIA constitution $F$ on $n$ voters and $k$ alternatives with $d(F,\mathcal F_k(n))\ge\varepsilon$,

$$
\Pr[F(\sigma)\ \text{is not transitive}]\ \ge\ \delta .
$$

## Expansion

- Write each pairwise rule as a Boolean function and split into low-influence and high-influence regimes.
- For low-influence rules at distance at least $\varepsilon$ from the transitive ones, apply invariance principles and Gaussian noise-stability bounds to show a non-transitive outcome on some triple with probability bounded below. The distance assumption is needed here: a rule with a fixed outcome order has no influences and no cycles.
- For rules with influential voters, reduce to finitely many influential coordinates and use the structure of transitive IIA constitutions.
- Combine the regimes and take a union over triples to get delta depending only on epsilon and k.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Mossel (2012), A quantitative Arrow theorem, Probability Theory and Related Fields 154, 49-88](https://doi.org/10.1007/s00440-011-0362-7)
