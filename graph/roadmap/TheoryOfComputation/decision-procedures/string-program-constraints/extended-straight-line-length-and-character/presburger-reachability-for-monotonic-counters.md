# Existential Presburger descriptions of monotonic counter reachability

For a monotonic $k$-counter machine with $n$ states, its reachable configurations can be represented by a disjunction of existential Presburger formulas. Each disjunct has size polynomial in $k+\log n$ and uses $O(k)$ variables. Reachability here starts at the initial state with all counters zero. The description expresses which counter vectors are reachable at the control states; the size bound applies to each disjunct, not to the entire disjunction.

## Depends on

- [Monotonic counter machines](monotonic-counter-machines.md)
- [Existential Presburger arithmetic instance](../../../np-completeness/number-and-packing-problems/algebraic-and-number-theoretic-problems/existential-presburger-arithmetic/existential-presburger-arithmetic-instan.md) (linear inequalities and Boolean combinations).

## Proof depends on

None listed separately. The cited source states this representation with its bounds as Proposition 16.

## Sources

- A. W. Lin and P. Barceló, [POPL 2016](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1), §5.1.4 Proposition 16 (attributed there to Kopczyński and To, with a reference to the proof of Proposition 7.5.5 of Lin's thesis).
