# Finite certificate for a repeating octal-game sequence

Fix a normal-play strip game
with octal digits for removing at most $k$ counters and retaining the number of strips permitted
by the chosen digit. Its nim-value $G(n)$ is the least excluded value of the legal followers
of a strip of length $n$, with disjoint strips combined by bitwise exclusive-or. For positive
integers $s,p$, it suffices to compare $G(n + p)$ and $G(n)$ on $s\le n<2s + p+k$: agreement
on that finite interval implies agreement for every $n\ge s$. No periodicity for games
without a successful finite check is asserted.

## Sources

- A. N. Siegel, [*Misère Games and Misère Quotients*](https://arxiv.org/pdf/math/0612616), arXiv v2 (21 December 2006), Lecture 2, Theorem 2.4 (Guy–Smith), pp. 10–11, for normal play.
