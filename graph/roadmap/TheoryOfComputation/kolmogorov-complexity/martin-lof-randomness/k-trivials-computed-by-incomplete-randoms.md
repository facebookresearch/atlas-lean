# Covering theorem: K-trivial sets are computable from incomplete random sets

Every K-trivial set is computable from a Martin-Löf random sequence that does not compute the halting problem, solving the covering problem of algorithmic randomness.

**Theorem (Bienvenu, Day, Greenberg, Kučera, Miller, Nies and Turetsky, 2014).** Let $\mu$ be the uniform (fair-coin) measure on Cantor space $2^{\mathbb{N}}$, write $X \upharpoonright n$ for the first $n$ bits of $X \in 2^{\mathbb{N}}$, and call $X$ *Martin-Löf random* if $X \notin \bigcap_m [U_m]$ for every Martin-Löf test $(U_m)$, where $[U]$ is the set of sequences with a prefix in $U$. Call $A \subseteq \mathbb{N}$ *K-trivial* if $K(A \upharpoonright n) \le K(0^n) + b$ for some constant $b$ and all $n$, where $K$ is prefix-free complexity. For every K-trivial set $A$ there is a Martin-Löf random $Z \in 2^{\mathbb{N}}$ with $A \le_T Z$ and $\emptyset' \not\le_T Z$, where $\emptyset'$ denotes the halting set.

## Expansion

The proof combines two ingredients. First, Bienvenu, Greenberg, Kučera, Nies and Turetsky showed that every K-trivial set is computable from every Martin-Löf random sequence that is not Oberwolfach random (a strengthening of Martin-Löf randomness defined by tests associated with left-c.e. bounds). Second, Day and Miller proved that every Martin-Löf random sequence that is not density random (that is, at which some $\Pi^0_1$ class containing it fails to have density one) is not Oberwolfach random, and that there are incomplete Martin-Löf random sequences that are not density random, for example by a forcing construction with $\Pi^0_1$ classes of positive measure. Together these give an incomplete random computing every K-trivial set.

Key unstated prerequisites needed before this node is ready for formalization:

- K-triviality and its characterization by lowness for K
- Oberwolfach randomness and density randomness
- Lebesgue density of $\Pi^0_1$ classes at random points

## Depends on

- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Kolmogorov complexity](../k.md)
- [Halting set](../../degrees-and-hierarchies/turing-reducibility/halting-set.md)

## Proof depends on

- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Kolmogorov complexity](../k.md)
- [Halting set](../../degrees-and-hierarchies/turing-reducibility/halting-set.md)

## Sources

- L. Bienvenu, A. R. Day, N. Greenberg, A. Kučera, J. S. Miller, A. Nies and D. Turetsky, "Computing K-trivial sets by incomplete random sets", *Bulletin of Symbolic Logic* 20 (2014), 80–90, [https://doi.org/10.1017/bsl.2013.3](https://doi.org/10.1017/bsl.2013.3) (main theorem).
- A. R. Day and J. S. Miller, "Density, forcing, and the covering problem", *Mathematical Research Letters* 22 (2015), 719–727, [https://doi.org/10.4310/MRL.2015.v22.n3.a5](https://doi.org/10.4310/MRL.2015.v22.n3.a5) (existence of incomplete random sets that are not density random).
