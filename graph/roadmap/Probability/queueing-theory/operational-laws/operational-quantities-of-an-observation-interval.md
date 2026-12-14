# Operational quantities of an observation interval

Observe a system for a duration $T>0$. Let $A$ and $C$ count system arrivals and completions. Let $W\ge0$ be the accumulated time in the system, in request-seconds: geometrically it is the area under occupancy, or the area between cumulative arrival and completion curves whose difference is occupancy. Index the resources by $k$; at each one, record its completion count $C_k$ and busy time $0\le B_k\le T$.

The arrival rate is $\lambda=A/T$, system throughput is $X=C/T$, resource throughput is $X_k=C_k/T$, average occupancy is $N=W/T$, and resource utilization is $U_k=B_k/T$. If $C_k>0$, the mean service time per completion at resource $k$ is $S_k=B_k/C_k$. For a resource observed on its own, writing $B,C$ for its busy time and its completions gives $U=B/T$ and, when $C>0$, $S=B/C$.

When the system completion count $C$ is positive, the visit count $V_k=C_k/C$ measures visits to $k$ per system completion, service demand is $D_k=B_k/C$, and operational residence time is $R=W/C$. If $C_k$ is also positive, [the service demand equals the visit count times the service requirement](service-demand-eq-visit-count-mul-servic.md): $D_k=V_kS_k$.

## Sources

- E. D. Lazowska, J. Zahorjan, G. S. Graham and K. C. Sevcik, *Quantitative System Performance: Computer System Analysis Using Queueing Network Models*, Prentice-Hall, 1984, online edition <https://homes.cs.washington.edu/~lazowska/qsp/>, Chapter 3, Sections 3.2 (basic quantities), 3.3 (the accumulated time in system, $N$ and $R$) and 3.4 (visit counts and service demands).
