# The forced flow law

For a system with resources $k = 1, \dots, K$ observed over an interval with $C > 0$ system completions, the throughput of resource $k$ and the system throughput, as [operational quantities](operational-quantities-of-an-observation-interval.md), satisfy $X_k = V_k X$, since $C_k/T = (C_k/C)(C/T)$. The flows in all parts of a system are proportional to one another: if each job makes on average $6$ accesses to a disk that serves $12$ requests from such jobs per second, the system throughput is $2$ jobs per second.

## Depends on

- [Operational quantities of an observation interval](operational-quantities-of-an-observation-interval.md)
- [System throughput of an observation interval](system-throughput.md)
- [Resource throughput of an observation interval](resource-throughput.md)
- [Visit count of a resource](visit-count.md)

## Sources

- E. D. Lazowska, J. Zahorjan, G. S. Graham and K. C. Sevcik, *Quantitative System Performance: Computer System Analysis Using Queueing Network Models*, Prentice-Hall, 1984, online edition <https://homes.cs.washington.edu/~lazowska/qsp/>, Chapter 3, Section 3.4 (the forced flow law and its example).
