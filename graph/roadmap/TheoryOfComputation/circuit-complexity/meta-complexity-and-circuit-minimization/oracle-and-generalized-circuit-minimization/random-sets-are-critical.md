# Random sets are critical

In the setting of [the MDCP instance of a bounded set cover instance](mdcp-instance-of-a-set-cover-instance.md), let $A$ be the random subset of $V$ that contains each element independently with probability $1/2$. Then the probability that $A$ is critical tends to $1$ as $n \to \infty$ through the powers of two.

## Expansion

Pages needed: the bound $2^{O(s (\log s + \log n))}$ on the number of constructions with $s$ operations from a family of at most $n + 3 \log_2 n$ generators; and, for each $i \in [n]$, the bound $o(1/n)$ on the probability that $D(A \mid \mathcal{F} \cup \mathcal{A}_{-i}) \le n \log_2 n$.

## Depends on

- [The MDCP instance of a bounded set cover instance](mdcp-instance-of-a-set-cover-instance.md)
- [Discrete complexity and the problem MDCP](discrete-complexity-and-mdcp.md)

## Proof depends on

- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): the union over the $n$ blocks.

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, *NP-hardness of circuit minimization for multi-output functions*, in 35th Computational Complexity Conference (CCC 2020), LIPIcs 169, Article 22, 22:1–22:36, doi:[10.4230/LIPIcs.CCC.2020.22](https://doi.org/10.4230/LIPIcs.CCC.2020.22): Lemma 9 and its proof, §3.2, p. 22:15.
