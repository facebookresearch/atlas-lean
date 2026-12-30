# A random set rarely has small complexity given its other blocks

In the setting of [the MDCP instance of a bounded set cover instance](mdcp-instance-of-a-set-cover-instance.md), let $A$ be the random subset of $V$ that contains each element independently with probability $1/2$. There is a function $\delta$ of $n$ alone with $n\,\delta(n) \to 0$ as $n \to \infty$ through the powers of two such that, for every $i \in [n]$,

$$
\Pr\bigl[D(A \mid \mathcal{F} \cup \mathcal{A}_{-i}) \le n \log_2 n\bigr] \le \delta(n).
$$

## Depends on

- [The MDCP instance of a bounded set cover instance](mdcp-instance-of-a-set-cover-instance.md)
- [Discrete complexity and the problem MDCP](discrete-complexity-and-mdcp.md)

## Proof depends on

- [Few sets have small discrete complexity given the other blocks](few-sets-have-small-discrete-complexity.md): with $s = n \log_2 n$ and the sets $A_j$, $j \ne i$, fixed

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, *NP-hardness of circuit minimization for multi-output functions*, in 35th Computational Complexity Conference (CCC 2020), LIPIcs 169, Article 22, 22:1–22:36, doi:[10.4230/LIPIcs.CCC.2020.22](https://doi.org/10.4230/LIPIcs.CCC.2020.22): the proof of Lemma 9, §3.2, p. 22:15, for the bound for each fixed block $i$.
