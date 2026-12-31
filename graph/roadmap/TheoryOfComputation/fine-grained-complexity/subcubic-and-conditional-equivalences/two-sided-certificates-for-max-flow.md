# Two-sided certificates for Max-Flow

Consider a directed network given by a list of $m$ arcs with nonnegative, polynomially bounded integer capacities and distinct terminals $s,t$. Vertex labels fit in $O(\log(2+m))$ bits. The oracle returns the maximum net outflow from $s$ subject to the capacity constraints and conservation away from $s,t$.

Carmosino et al. (ITCS 2016, §§1 and 5) state that the exact value has nondeterministic certificates in $\widetilde O(m)$ time.

**Derived here:** For a polynomially bounded integer threshold $K$, both the test that the value is at least $K$ and its complement admit nondeterministic algorithms in $O(m\log^d(2+m))$ time for some constant $d\ge 0$.

## Depends on

- [Feasible flow on an arc network](../../../GraphTheory/matchings-and-flows/network-flows/flows-on-arc-networks/is-arc-feasible.md)
- [Nondeterministic certificates for oracle answers](certifying-oracle-answers.md)

## Proof depends on

- [Integral max-flow min-cut for arc networks](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/integral-flows-in-arc-networks/exists-nat-arc-max-flow-min-cut.md), for a natural maximum flow whose value $\mathrm{val}$ is the oracle answer, with $\mathrm{value}(f)\le\mathrm{val}\le\operatorname{cap}(S)$ for every feasible flow $f$ and every $s$-$t$ out-cut $S$, and $\mathrm{val}=\operatorname{cap}(S^*)$ for some $S^*$.
- [Incidence matrix times an arc vector is net inflow](../../../GraphTheory/matchings-and-flows/network-flows/flows-on-arc-networks/incidence-mul-vec.md), for conservation at $v$ as the vanishing of the signed sum of the records labelled $v$.
- [Source–sink cut](../../../GraphTheory/matchings-and-flows/network-flows/max-flow-min-cut-theorem/is-stcut.md), for the set $S$ defined by the cut certificate.
- [Correctness and comparison bound for heapsort with bottom-up construction](../../../ComputerScience/sorting-and-searching/heapsort/bottom-up-heap-sort-correct-comparisons.md), for sorting $2m+2$ records in lexicographic (label, payload) order, a total order, into a permutation of them with $O(m\log(2+m))$ comparisons.
- [Bottom-up heap construction takes linear time](../../../ComputerScience/data-structures/heaps-and-priority-queues/binary-heap/bottom-up-heap-construction-takes-linear-time.md) and [Sift-down performs at most one swap per remaining level](../../../ComputerScience/data-structures/heaps-and-priority-queues/binary-heap/sift-down-swaps-le.md), for at most $n$ swaps in heap construction and at most $\lfloor\log_2n\rfloor$ swaps per extraction plus one constant-cost root replacement, so that reads, writes and swaps of constant-size records also total $O(m\log(2+m))$ word operations.
- [The word-RAM model](../fine-grained-hypotheses/the-word-ram-model.md), for unit-cost reads, writes, additions and comparisons of words of $O(\log(2+m))$ bits.
- A sorted list keeps records with equal labels contiguous, and a permutation of a list has the same signed sum over each label, by filtering both lists by that label, mapping to the signed amounts, and summing (plain text; Mathlib, `List.Sorted`, `List.Perm.filter`, `List.Perm.map`, `List.Perm.sum_eq`); a sum of at most $2m+2$ integers of absolute value at most $m^c$ has absolute value at most $(2m+2)m^c$, so signed accumulators fit in $O(1)$ words; and guessing a number of fixed width $\lceil\log_2(m^c+1)\rceil$ bit by bit takes $O(\log(2+m))$ steps (plain text).

## Expansion

- Formalize the statement.

## Sources

- M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider, "Nondeterministic extensions of the strong exponential time hypothesis and consequences for non-reducibility", *Proceedings of the 7th ACM Conference on Innovations in Theoretical Computer Science (ITCS)*, pp. 261–270, 2016, Section 1 and Section 5, [https://doi.org/10.1145/2840728.2840746](https://doi.org/10.1145/2840728.2840746).
