# The masked oracle gives a wire lower bound with high probability

Let $S_1,\ldots,S_t$ cover $[n]$, with $n,t\ge1$, and let $\ell$ be the minimum number of these sets covering $[n]$. Take a truth-table length $m=2^k\ge(nt)^5$. Choose a uniform length-$m$ truth table $T$ and an independent uniform function $P:[m]\to[n]$, and let $O$ be their masked set-cover oracle. With probability $1-o(1)$ over $T,P$ as $nt$ grows, the minimum number of wires in an $O$-oracle circuit computing $T$ satisfies the strict inequality

$$
\mathrm{CC}^O(T)>\tfrac12\ell(\log_2 m+\log_2 t).
$$

## Expansion

Two proof prerequisites need separate pages: the upper bound on the probability that one fixed circuit within the wire budget computes the entire random table, and the upper bound on the number of circuits with that wire budget. The proof of Theorem 3.1 uses both in its union bound.

## Depends on

- [The masked truth-table oracle of a set system](set-cover-oracle.md)
- [Feasible set-cover instances](../../../../np-completeness/set-systems-and-location/set-cover/set-cover-feasible.md)
- [MOCSP: circuit minimization with an oracle truth table in the input](../mocsp-circuit-minimization-with-an-input-oracle.md)

## Proof depends on

- [The oracle with one truth-table position hidden](zeroed-column-oracle.md)
- [Countable subadditivity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Sources

- Rahul Ilango, [“Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]”](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, §1.4, pp. 34:7–8, and Theorem 3.1 and its proof, pp. 34:14–16.
- Mathlib, [finite union bound](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/OuterMeasure/Basic.lean#L78 "MeasureTheory.measure_biUnion_finset_le").
