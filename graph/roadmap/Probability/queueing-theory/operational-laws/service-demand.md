# Service demand at a resource

Let $o$ be an [observation interval](operational-quantities-of-an-observation-interval.md) of duration $T > 0$, with system arrival count $A$, system completion count $C$, accumulated time in the system $W \ge 0$, and, at each resource $k$, completion count $C_k$ and busy time $B_k \in [0, T]$. The *service demand* at resource $k$ is defined when $C > 0$, and is then $D_k = B_k / C$, its busy time per system completion; it is undefined when $C = 0$. It does not require $C_k > 0$. When also $C_k > 0$, [the service demand equals the visit count times the service requirement](service-demand-eq-visit-count-mul-servic.md): $D_k = V_k S_k$.

## Sources

- E. D. Lazowska, J. Zahorjan, G. S. Graham and K. C. Sevcik, *Quantitative System Performance: Computer System Analysis Using Queueing Network Models*, Prentice-Hall, 1984, online edition <https://homes.cs.washington.edu/~lazowska/qsp/>, Chapter 3, Section 3.4 (service demands).
