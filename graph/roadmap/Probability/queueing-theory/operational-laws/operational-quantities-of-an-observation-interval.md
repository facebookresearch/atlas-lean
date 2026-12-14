# Operational quantities of an observation interval

An *observation interval* records the operational data of a system observed for a duration $T > 0$: the numbers $A, C \in \mathbb N$ of system arrivals and completions; the accumulated time in the system $W \ge 0$, in request-seconds, which geometrically is the area under occupancy, or the area between the cumulative arrival and completion curves whose difference is occupancy; and, for each resource $k$ of an index set $I$, its completion count $C_k \in \mathbb N$ and its busy time $B_k$ with $0 \le B_k \le T$. The index set can be any set; a system with $K$ resources may use $\{1, \dots, K\}$, and a resource observed on its own is the case of a single resource. These data are observed, not drawn from a stochastic queue model.

The quantities measured over an interval are its [arrival rate](arrival-rate.md) $\lambda$, [system throughput](system-throughput.md) $X$, [resource throughputs](resource-throughput.md) $X_k$, [utilizations](resource-utilization.md) $U_k$, [service requirements](service-requirement.md) $S_k$, [visit counts](visit-count.md) $V_k$, [service demands](service-demand.md) $D_k$, [average occupancy](average-occupancy.md) $N$ and [operational residence time](operational-residence-time.md) $R$.

## Sources

- E. D. Lazowska, J. Zahorjan, G. S. Graham and K. C. Sevcik, *Quantitative System Performance: Computer System Analysis Using Queueing Network Models*, Prentice-Hall, 1984, online edition <https://homes.cs.washington.edu/~lazowska/qsp/>, Chapter 3, Sections 3.2 (basic quantities), 3.3 (the accumulated time in system) and 3.4 (resources of a larger system).
