# Dimer configuration and partition function on a finite weighted graph

A dimer configuration on a finite graph is a perfect matching covering every vertex exactly once, and the dimer partition function sums the edge-weight products over all dimer configurations.

Let $G = (V, E)$ be a finite simple graph with $|V| = 2n$ even ($n \ge 1$), equipped with positive edge weights $\mathrm{wt} : E \to (0, \infty)$. A **dimer configuration** (or **perfect matching**) of $G$ is a subset $M \subseteq E$ such that every vertex $v \in V$ is incident to exactly one edge in $M$. Write $\mathcal{M}(G)$ for the set of all dimer configurations of $G$.

The **dimer partition function** of $(G, \mathrm{wt})$ is

$$
Z(G, \mathrm{wt}) := \sum_{M \in \mathcal{M}(G)} \prod_{e \in M} \mathrm{wt}(e).
$$

## Sources

- P. W. Kasteleyn, *The statistics of dimers on a lattice: I. The number of dimer arrangements on a quadratic lattice*, Physica 27 (1961), 1209–1225, [ScienceDirect](https://doi.org/10.1016/0031-8914(61)90063-5), Section 2.
- R. Kenyon, *Lectures on dimers*, in *Statistical Mechanics*, IAS/Park City Math. Ser. 16, Amer. Math. Soc. (2009), 191–230, [AMS](https://doi.org/10.1090/pcms/016/04), Section 2.
