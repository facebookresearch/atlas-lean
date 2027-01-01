# A randomized reduction from bounded set cover to MDCP

In the setting of [the MDCP instance of a bounded set cover instance](mdcp-instance-of-a-set-cover-instance.md), fix $r$. The reduction takes an instance $(1^n, \mathcal{S})$ of the [$r$-bounded set cover problem](bounded-set-cover-hard-to-approximate.md) with $n$ a power of two and an integer $k$, draws a random subset $A$ of $V$ that contains each element independently with probability $1/2$, and outputs the MDCP instance $(1^{n^3}, A, \mathcal{B}_{\mathcal{S}}, k)$; it runs in time polynomial in $n$ and the size of $\mathcal{S}$. The set $A$ is critical with probability tending to $1$ as $n \to \infty$ through the powers of two. For every $n$ large enough in terms of $r$, whenever $A$ is critical and every set $W_S$ is nonempty, the output is an input of [MDCP](discrete-complexity-and-mdcp.md) that is a yes-instance if $\mathrm{cover}([n], \mathcal{S}) \le k$ and a no-instance if $\mathrm{cover}([n], \mathcal{S}) > 2k$.

## Depends on

- [The MDCP instance of a bounded set cover instance](mdcp-instance-of-a-set-cover-instance.md)
- [Discrete complexity and the problem MDCP](discrete-complexity-and-mdcp.md)
- [Bounded set cover is NP-hard to approximate within any constant factor](bounded-set-cover-hard-to-approximate.md)

## Proof depends on

- [Random sets are critical](random-sets-are-critical.md)
- [A small cover gives a construction with few operations](small-cover-gives-few-operations.md)
- [A construction with few operations gives a small cover](few-operations-give-small-cover.md)

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, *NP-hardness of circuit minimization for multi-output functions*, in 35th Computational Complexity Conference (CCC 2020), LIPIcs 169, Article 22, 22:1–22:36, doi:[10.4230/LIPIcs.CCC.2020.22](https://doi.org/10.4230/LIPIcs.CCC.2020.22): §3.2, pp. 22:15–22:16, for the reduction, the remark that the triple $(1^{n^3}, A, \mathcal{B}_{\mathcal{S}})$ is computed efficiently, the correctness of the reduction whenever $A$ is critical, and the 2-approximation of $\mathrm{cover}([n], \mathcal{S})$ by $D(A \mid \mathcal{B}_{\mathcal{S}})$ through Lemmas 10 and 11.
