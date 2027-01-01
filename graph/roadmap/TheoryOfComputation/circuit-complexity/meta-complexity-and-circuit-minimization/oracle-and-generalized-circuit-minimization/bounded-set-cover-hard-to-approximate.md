# Bounded set cover is NP-hard to approximate within any constant factor

For a positive integer $r$, an instance of the $r$-bounded set cover problem is a positive integer $n$, written in unary, together with a family $\mathcal{S}$ of nonempty subsets of $[n] = \{1, \dots, n\}$, each with at most $r$ elements, whose union is $[n]$. Its value $\mathrm{cover}([n], \mathcal{S})$ is the least number of sets of $\mathcal{S}$ whose union is $[n]$.

For every constant $\alpha \ge 1$ there is a positive integer $r$ such that approximating the $r$-bounded set cover problem within the factor $\alpha$ is NP-hard in the following sense: for every language $L$ in [NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md) there is a polynomial-time algorithm that maps each input $x$ to an integer $k$ and an instance $(1^n, \mathcal{S})$ of the $r$-bounded set cover problem, with $\mathrm{cover}([n], \mathcal{S}) \le k$ when $x \in L$ and $\mathrm{cover}([n], \mathcal{S}) > \alpha k$ when $x \notin L$.

## Expansion

The proof is in Trevisan's STOC 2001 paper (not read; unverified); Ilango, Loff and Oliveira state the theorem without proof and credit it there.

## Depends on

- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

Dependencies not recorded.

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, *NP-hardness of circuit minimization for multi-output functions*, in 35th Computational Complexity Conference (CCC 2020), LIPIcs 169, Article 22, 22:1–22:36, doi:[10.4230/LIPIcs.CCC.2020.22](https://doi.org/10.4230/LIPIcs.CCC.2020.22): Definition 7 and Theorem 8, p. 22:14, where the problem is defined as an optimization problem and the theorem is credited to Trevisan, with the remark that a weaker version of Trevisan's result suffices; the discussion of the result, p. 22:8.
- L. Trevisan, *Non-approximability results for optimization problems on bounded degree instances*, in Proceedings of the 33rd Annual ACM Symposium on Theory of Computing (STOC 2001), 453–461, doi:[10.1145/380752.380839](https://doi.org/10.1145/380752.380839), as credited by Ilango, Loff and Oliveira, Theorem 8, p. 22:14 (not read; unverified).
