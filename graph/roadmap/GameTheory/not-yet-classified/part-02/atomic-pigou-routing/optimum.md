# Socially optimal loads and attained minimum latency on two parallel routes

For $n$ labelled unit players with finite bottom latency $c\ge0$ and top latency equal to its
load, a profile of top load $k$ minimizes total latency iff $2k-1\le c$ when $k>0$ and
$c\le 2k+1$ when $k\lt n$. Put $m=\min(n,\lfloor(c+1)/2\rfloor)$. The least cost over labelled
profiles is $m^2+(n-m)c$. The inequalities include both minimizing loads in a tie.

## Sources

- Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.10 and Figure 8.12, p. 168 (two-unit optimization question). The integer-load characterization, truncation at population size, and attained general cost formula are proved here.
