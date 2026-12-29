# A construction with few operations gives a small cover

In the setting of [the MDCP instance of a bounded set cover instance](mdcp-instance-of-a-set-cover-instance.md), fix $r$. For every $n$ large enough in terms of $r$, if $A$ is critical and $D(A \mid \mathcal{B}_{\mathcal{S}}) = \ell$, then $[n]$ is the union of at most $2\ell$ sets of $\mathcal{S}$, that is, $\mathrm{cover}([n], \mathcal{S}) \le 2\ell$.

## Depends on

- [The MDCP instance of a bounded set cover instance](mdcp-instance-of-a-set-cover-instance.md)
- [Discrete complexity and the problem MDCP](discrete-complexity-and-mdcp.md)
- [Bounded set cover is NP-hard to approximate within any constant factor](bounded-set-cover-hard-to-approximate.md)

## Proof depends on

None.

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, *NP-hardness of circuit minimization for multi-output functions*, in 35th Computational Complexity Conference (CCC 2020), LIPIcs 169, Article 22, 22:1–22:36, doi:[10.4230/LIPIcs.CCC.2020.22](https://doi.org/10.4230/LIPIcs.CCC.2020.22): Lemma 11 and Claim 12, with their proofs, §3.2, p. 22:16, whose proof assumes $r < \log n$ for $n$ large enough.
