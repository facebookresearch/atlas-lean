# Service requirement per resource completion

Let $o$ be an [observation interval](operational-quantities-of-an-observation-interval.md) of duration $T > 0$, with system arrival count $A$, system completion count $C$, accumulated time in the system $W \ge 0$, and, at each resource $k$, completion count $C_k$ and busy time $B_k \in [0, T]$. The *average service requirement* of resource $k$ is defined when $C_k > 0$, and is then $S_k = B_k / C_k$, its busy time per completion; it is undefined when $C_k = 0$. The resource's own positive completion count is used also when there is a single resource; it need not equal the system completion count $C$.

## Sources

- E. D. Lazowska, J. Zahorjan, G. S. Graham and K. C. Sevcik, *Quantitative System Performance: Computer System Analysis Using Queueing Network Models*, Prentice-Hall, 1984, online edition <https://homes.cs.washington.edu/~lazowska/qsp/>, Chapter 3, Section 3.2 (basic quantities).
