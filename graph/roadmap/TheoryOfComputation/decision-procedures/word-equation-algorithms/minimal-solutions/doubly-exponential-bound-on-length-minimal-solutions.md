# Doubly exponential bound on length-minimal solutions

A word equation of size $n$ with $n_v$ occurrences of variables that has a nonerasing solution has a length-minimal solution of length at most $2^{q(n)\, n_v^{c\, n_v}}$ for a fixed polynomial $q$ and constant $c$.

There are a polynomial $q$ and a constant $c$ such that every word equation $U = V$ of size $n = |U| + |V|$ with $n_v$ occurrences of variables that has a nonerasing solution has a length-minimal solution $\sigma$ with

$$
N = |\sigma(U)| \le 2^{q(n) \cdot n_v^{c\, n_v}} ,
$$

where $0^0 = 1$, so that for an equation without variables the bound reads $2^{q(n)}$. Since $n_v \le n$, also $N \le 2^{2^{O(n \log n)}}$ for $n \ge 2$. Whether every satisfiable equation has a solution of singly exponential length is not settled by this bound.

## Proof

If $N \le 1$ there is nothing to prove. Otherwise, by [soundness and completeness of recompression](../recompression/recompression-is-sound-and-complete.md), guessing according to a length-minimal solution gives an accepting run of the recompression algorithm, with block compression in its basic form, whose stored equations have at most $C n$ symbols and which has at most $C (\log n + n_v^{c\, n_v})$ phases, for constants $C$ and $c$. By [improved block compression implements block compression](improved-block-compression-implements-block-compression.md), doing every block compression in its improved form, with the choices read off the solution the run follows, gives the same equations up to renaming letters, so an accepting run with improved block compression that has the same phases and equation sizes. By the [lower bound on the number of recompression phases](lower-bound-on-the-number-of-recompression-phases.md) with $K = C n$, this run has at least $\log_2 N / p(C n)$ phases for a fixed polynomial $p$. Hence

$$
\log_2 N \le p(C n) \cdot C (\log n + n_v^{c\, n_v}) \le 2 C n\, p(C n) \cdot n_v^{c\, n_v} ,
$$

since $\log n \le n$ and $n_v^{c\, n_v} \ge 1$.

## Depends on

- [Length-minimal solution of a word equation](length-minimal-solution.md)

## Proof depends on

- [Soundness and completeness of recompression](../recompression/recompression-is-sound-and-complete.md)
- [Improved block compression implements block compression](improved-block-compression-implements-block-compression.md)
- [Lower bound on the number of recompression phases](lower-bound-on-the-number-of-recompression-phases.md)

## Sources

- Artur Jeż, "Recompression: a simple and powerful technique for word equations", arXiv:1203.3705v3 (2014), https://arxiv.org/abs/1203.3705v3; published in Journal of the ACM 63(1), Article 4 (2016), https://doi.org/10.1145/2743014; conference version STACS 2013, LIPIcs 20, 233–244, https://doi.org/10.4230/LIPIcs.STACS.2013.233, Corollary 1 and its proof (Section 8, "Double exponential bound on minimal solutions", which attributes the bound to W. Plandowski, STOC 1999), with Lemma 40 (lower bound on the number of phases), Lemma 9 (upper bound on the number of phases and on the length of the stored equations) and Lemma 18 (improved block compression)
