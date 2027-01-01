# A LinWordEq partition halves a chosen unblocked-side sum

In the pair-compression part of a LinWordEq phase, fix the current solution carried from a solution over the phase's starting alphabet $\Gamma$. Let $n_X$ denote the number of occurrences of variable $X$ in the current equation, $b_X$ its input codeword's bit length, and $b_i$ the bit length of the symbol at input index $i$ (including markers). Sum over the unblocked **sides**, counting a variable or index twice when both its sides are unblocked. The four sums, in the strategy's order, are:

1. $\sum_{(X,s)} n_X b_X$ over unblocked variable sides $s$;
2. $\sum_{(i,s)} b_i$ over unblocked input-index sides $s$;
3. $\sum_{(X,s)} n_X$ over unblocked variable sides $s$;
4. $\sum_{(i,s)} 1$ over unblocked input-index sides $s$.

For **any one** of these sums that is nonzero, there is an ordered partition $(\Gamma_\ell,\Gamma_r)$ of $\Gamma$ such that, after one pair compression with guesses agreeing with the current solution, the chosen sum on the resulting equation and solution is at most half its previous value. This does not assert that a single partition halves all four sums. No sum increases: blocked sides remain blocked, and variable occurrence counts cannot increase. The strategy targets the sums in cyclic order.

The averaging argument assigns each old letter independently to either class with probability $1/2$. For three consecutive old letters $a,b,c$ at an unblocked boundary, $a \ne b$ and $b \ne c$ after block compression. The events that $ab$ or $bc$ is covered each have probability $1/4$ and are disjoint, because they require opposite classes for $b$. Either produces a new letter that blocks that side. The boundary cases with only two old letters before the end or a fresh letter are handled by popping at a variable or extending the dependency boundary at an index. Thus each unblocked side has probability at least $1/2$ of becoming blocked; with nonnegative weights this gives the claimed partition by averaging.

## Depends on

- [Blocked sides stay blocked during LinWordEq pair compression](linwordeq-blocked-sides-stay-blocked.md)

## Proof depends on

- [LinWordEq block compression separates equal old letters](linwordeq-block-compression-separates-old-letters.md)

## Sources

- Artur Jeż, "Word Equations in Nondeterministic Linear Space", ICALP 2017, LIPIcs 80, Article 95, https://doi.org/10.4230/LIPIcs.ICALP.2017.95, Section 3.2, sums (1)–(4) and Lemma 10 (pp. 95:8–95:9).
