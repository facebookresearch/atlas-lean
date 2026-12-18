# Flip-flat graph classes

A vertex set in a graph is *distance-$s$ independent* if no path of length at most $s$ joins two distinct vertices of the set. A class $\mathcal C$ is *flip-flat* if for every $s\in\mathbb N$ there are a function $N_s:\mathbb N\to\mathbb N$ and a bound $t_s\in\mathbb N$ with the following property. For every $m\in\mathbb N$, every $G\in\mathcal C$, and every $X\subseteq V(G)$ with $|X|\ge N_s(m)$, there are a set $\mathcal F$ of at most $t_s$ atomic flips on $G$ and a subset $Y\subseteq X$ with $|Y|\ge m$ that is distance-$s$ independent in $G\oplus\mathcal F$.

The input size threshold can grow with $m$; the number of flips cannot. Distances are measured in the whole flipped graph, so a short path through vertices outside $Y$ also violates independence.

## Depends on

- [Atomic flips](atomic-flips.md)

## Sources

- Gajarský et al., “Flipper Games for Monadically Stable Graph Classes,” ICALP 2023, doi:10.4230/LIPIcs.ICALP.2023.128, §2, Definition 7, p. 128:9.
