# The confining game with quantifier-free definable separation

Fix a nonempty simple undirected graph $G$ and a radius $r\in\mathbb N$.
Initially the arena is $A_0=V(G)$ and the marked set is $S_0=\varnothing$.
For $i=1,2,\ldots$ the rules are:

1. If $A_{i-1}$ has just one vertex, Flipper wins.
2. Otherwise Localizer chooses $c_i\in A_{i-1}$. The new arena $A_i$ consists
   of those $w\in A_{i-1}$ that are not $r$-separated from $c_i$ over $S_{i-1}$
   in the whole graph $G$.
3. Flipper chooses $s_i\in V(G)$ and sets $S_i=S_{i-1}\cup\{s_i\}$.

Separation tests may use paths outside the arena. A strategy wins within $k$
rounds if it forces the first step to declare a win by round $k$, whatever
Localizer plays.

## Depends on

- [Separation by flips over marked vertices](separation-over-marked-vertices.md)

## Proof depends on

None.

## Sources

- Gajarský et al., [*Flipper games for monadically stable graph classes*](https://arxiv.org/pdf/2301.13735v2), full version, §3.1, pp. 15–16.
- Gajarský et al., [*Flipper Games for Monadically Stable Graph Classes*](https://doi.org/10.4230/LIPIcs.ICALP.2023.128), ICALP 2023, §3.1, p. 128:10.
