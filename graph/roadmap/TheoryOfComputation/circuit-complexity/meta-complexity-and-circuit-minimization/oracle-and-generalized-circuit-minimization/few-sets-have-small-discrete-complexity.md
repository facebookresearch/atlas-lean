# Few sets have small discrete complexity given the other blocks

In the setting of [the MDCP instance of a bounded set cover instance](mdcp-instance-of-a-set-cover-instance.md), fix $i \in [n]$ and the sets $A_j$ for $j \ne i$. There is an absolute constant $c > 0$ such that for every integer $s \ge 2$ at most $2^{c\,s(\log_2 s + \log_2 n)}$ sets $E \subseteq V$ satisfy $D(E \mid \mathcal{F} \cup \mathcal{A}_{-i}) \le s$.

## Expansion

A good expansion adds a page bounding the number of constructions with at most $s$ operations from a family of $g$ generators.

## Depends on

- [The MDCP instance of a bounded set cover instance](mdcp-instance-of-a-set-cover-instance.md)
- [Discrete complexity and the problem MDCP](discrete-complexity-and-mdcp.md)

## Proof depends on

None.

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, *NP-hardness of circuit minimization for multi-output functions*, in 35th Computational Complexity Conference (CCC 2020), LIPIcs 169, Article 22, 22:1–22:36, doi:[10.4230/LIPIcs.CCC.2020.22](https://doi.org/10.4230/LIPIcs.CCC.2020.22): §3.2, p. 22:15, for the setting. The bound, with its constant, and its proof are derived here; the proof of Lemma 9 there states a description length of $O(s(\log s + \log n))$ bits for such constructions without proof.
