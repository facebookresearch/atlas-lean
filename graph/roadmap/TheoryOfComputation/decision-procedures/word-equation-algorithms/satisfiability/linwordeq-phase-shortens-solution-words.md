# A full LinWordEq phase shortens a solution word

For a word $w$ over a finite alphabet $\Gamma$, first perform block compression for $\Gamma$, then perform pair compression for a finite sequence of ordered partitions $(\Gamma_\ell,\Gamma_r)$ of that **same** alphabet. Suppose that for every ordered pair of distinct letters $a,b \in \Gamma$ some partition puts $a$ on the left and $b$ on the right. If $w'$ is the resulting word, then

$$
|w'| \le \frac{2|w|+1}{3}.
$$

The coverage condition excludes $aa$, which no disjoint partition can cover; these pairs are handled by block compression. Fresh letters are never eligible for pair compression in the phase. On a branch whose guesses agree with a solution over $\Gamma$, the word operations describe the corresponding change to the solution word.

To count, partition the original word into the contiguous pieces that contributed the individual letters of $w'$. Two consecutive original letters cannot both survive untouched: if they were equal, block compression would have taken them; otherwise they would still be adjacent when their ordered pair was covered. If $s$ pieces are singletons and $t$ have length at least two, then $s \le t+1$, $|w| \ge s+2t$ and $|w'|=s+t$, giving the bound. The empty word is allowed.

## Depends on

- [LinWordEq compression transports solutions](linwordeq-compression-transports-solutions.md)

## Sources

- Artur Jeż, "Word Equations in Nondeterministic Linear Space", ICALP 2017, LIPIcs 80, Article 95, https://doi.org/10.4230/LIPIcs.ICALP.2017.95, Section 2, the phase convention and Lemma 2 (pp. 95:3–95:4).
