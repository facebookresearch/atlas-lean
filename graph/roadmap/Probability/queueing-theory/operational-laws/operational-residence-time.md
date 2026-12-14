# Operational residence time

Let $o$ be an [observation interval](operational-quantities-of-an-observation-interval.md) of duration $T > 0$, with system arrival count $A$, system completion count $C$, accumulated time in the system $W \ge 0$, and, at each resource $k$, completion count $C_k$ and busy time $B_k \in [0, T]$. The *operational residence time* of $o$ is defined when $C > 0$, and is then $R = W / C$, the accumulated time in the system per system completion; it is undefined when $C = 0$. When jobs are in the system at the start or end of the interval, $R$ need not equal the mean of the full sojourn times of the jobs that completed in the interval.

## Sources

- E. D. Lazowska, J. Zahorjan, G. S. Graham and K. C. Sevcik, *Quantitative System Performance: Computer System Analysis Using Queueing Network Models*, Prentice-Hall, 1984, online edition <https://homes.cs.washington.edu/~lazowska/qsp/>, Chapter 3, Section 3.3 (the accumulated time in system and $R$).
