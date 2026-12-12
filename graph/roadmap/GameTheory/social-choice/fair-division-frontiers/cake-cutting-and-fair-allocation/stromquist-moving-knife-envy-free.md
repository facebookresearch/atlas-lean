# Stromquist's three-player moving-knife envy-free division

Three players with continuous valuations of an interval cake can always split it into three intervals so that nobody prefers another's piece; Stromquist produces such a division with a referee's sword and three players' knives.

**Setting.** The cake is $[0,1]$. Players $1,2,3$ have Borel probability measures $\mu_1,\mu_2,\mu_3$ on $[0,1]$ with strictly positive densities with respect to Lebesgue measure. A connected division consists of cut points $0\le s\le t\le 1$ and an assignment of $[0,s]$, $[s,t]$, $[t,1]$ to the three players, one each; it is envy-free if each player values his interval at least as highly as each of the other two.

**Theorem (Stromquist 1980).** An envy-free connected division of $[0,1]$ among three players exists, and the following procedure produces one.

- A sword moves continuously from $0$ to $1$. At sword position $s$, each player $i$ holds a knife at the unique point $k_i(s)\in[s,1]$ with $\mu_i([s,k_i(s)])=\mu_i([k_i(s),1])$; let $t(s)$ be the median of $k_1(s),k_2(s),k_3(s)$.
- At the first $s$ at which some player $i$ has $\mu_i([0,s])\ge\max\{\mu_i([s,t(s)]),\mu_i([t(s),1])\}$, that player receives $[0,s]$ (ties broken arbitrarily).
- Of the two non-stoppers, give $[s,t(s)]$ to the one with the leftmost remaining knife and $[t(s),1]$ to the other. If their knives coincide, break that tie arbitrarily.

**Conventions.** Positive densities make the bisection points unique and continuous in $s$; the result extends to measures absolutely continuous with respect to Lebesgue measure by a compactness argument on the space of divisions.

## Expansion

- The stopping set is closed, since all values are continuous in $s$, and nonempty, since the condition holds at $s=1$; so a first stopping time exists.
- The stopper weakly prefers $[0,s]$ to both other pieces by the stopping rule.
- A non-stopper with knife at or left of $t(s)$ values $[s,t(s)]$ at least half of $[s,1]$, hence at least $[t(s),1]$; the other non-stopper symmetrically prefers $[t(s),1]$.
- Neither non-stopper strictly preferred the left piece before $s$, so by continuity each weakly prefers his assigned piece to $[0,s]$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Original paper: W. Stromquist, How to cut a cake fairly, The American Mathematical Monthly 87 (1980), 640–644.
- Related later work by the same author on connected envy-free division: W. Stromquist, Envy-Free Cake Divisions Cannot be Found by Finite Protocols, The Electronic Journal of Combinatorics 15 (2008): [doi:10.37236/735](https://doi.org/10.37236/735).
