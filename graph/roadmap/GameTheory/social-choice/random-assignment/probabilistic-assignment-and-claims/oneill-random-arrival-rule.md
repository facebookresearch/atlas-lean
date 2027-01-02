# O'Neill's random arrival rule

Paying claimants in full on a first-come first-served basis and averaging over all arrival orders gives a division rule that coincides with the Shapley value of the associated bankruptcy game.

**Setting.** A [claims problem](claims-problem-and-rule.md) $(c,E)$ on a finite set $N$, $n\ge 1$; write $c(S)=\sum_{j\in S}c_j$. For an ordering $\pi$ of $N$ let $B_i^{\pi}$ be the set of claimants before $i$. The random arrival rule is

$$
\mathrm{RA}_i(c,E)=\frac{1}{n!}\sum_{\pi}\min\Big\{c_i,\ \max\{E-c(B_i^{\pi}),0\}\Big\}.
$$

The bankruptcy game is $v(S)=\max\{E-c(N\setminus S),0\}$ for $S\subseteq N$.

**Theorem (O'Neill 1982).** $\mathrm{RA}$ is a division rule and $\mathrm{RA}(c,E)=\mathrm{Sh}(v)$, the Shapley value of $v$.

**Proof idea.** For an ordering with predecessor set $P$ of $i$ and successor set $Q=N\setminus(P\cup\{i\})$, the marginal contribution is

$$
v(P\cup\{i\})-v(P)=\max\{E-c(Q),0\}-\max\{E-c(Q)-c_i,0\}=\min\Big\{c_i,\max\{E-c(Q),0\}\Big\},
$$

which is $i$'s first-come payment when $Q$ arrives before $i$. Reversing orderings is a bijection, so averaging gives $\mathrm{Sh}_i(v)=\mathrm{RA}_i(c,E)$. In each ordering the payments are nonnegative, at most the claims, and sum to $E$ because $E\le c(N)$.

## Depends on

- [Claims problem and division rule](claims-problem-and-rule.md)

## Proof depends on

- [Claims problem and division rule](claims-problem-and-rule.md)

## Sources

- B. O'Neill, A problem of rights arbitration from the Talmud, Mathematical Social Sciences 2 (1982), 345–371: [doi:10.1016/0165-4896(82)90029-4](https://doi.org/10.1016/0165-4896(82)90029-4).
