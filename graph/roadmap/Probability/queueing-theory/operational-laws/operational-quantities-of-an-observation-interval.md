# Operational quantities of an observation interval

Observe a system for an interval of length $T > 0$. Record the number $A$ of request arrivals and the number $C$ of request completions, both natural numbers, and the accumulated time $W \ge 0$ in the system during the interval: the area between the arrival and completion counting functions, in request-seconds. For each resource $k$, indexed by any set (for $K$ resources, $k = 1, \dots, K$), record its number $C_k$ of completions and the time $B_k$ it was observed busy, with $0 \le B_k \le T$.

## Remarks

The source's claims beyond the statement above. Section 3.2 defines "$\lambda$, the arrival rate: $\lambda \equiv A/T$", "$X$, the throughput: $X \equiv C/T$" and, for a single resource, "$U$, the utilization: $U \equiv B/T$" and "$S$, the average service requirement per request: $S \equiv B/C$". Section 3.3 defines "$N$, the average number of requests in the system: $N \equiv W/T$" and "$R$, the average system residence time per request: $R \equiv W/C$". Section 3.4 defines "$V_k$, the visit count of resource $k$: $V_k \equiv C_k/C$", "the average number of visits that a system-level request makes to that resource", and "$D_k$, the service demand at resource $k$: $D_k \equiv V_k S_k$". For the data above, [$D_k = V_k S_k = B_k/C$ when $C$ and $C_k$ are positive](service-demand-eq-visit-count-mul-servic.md).

## Sources

- E. D. Lazowska, J. Zahorjan, G. S. Graham and K. C. Sevcik, *Quantitative System Performance: Computer System Analysis Using Queueing Network Models*, Prentice-Hall, 1984, online edition <https://homes.cs.washington.edu/~lazowska/qsp/>, Chapter 3, Sections 3.2 (basic quantities), 3.3 (the accumulated time in system, $N$ and $R$) and 3.4 (visit counts and service demands).
