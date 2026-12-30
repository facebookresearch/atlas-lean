# Minimum discrete complexity is NP-hard for randomized many-one reductions

The problem [MDCP](discrete-complexity-and-mdcp.md) is NP-hard under polynomial-time randomized many-one reductions: for every language $L$ in [NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md) there is a randomized algorithm, running in polynomial time, that maps each input $x$ to an instance of MDCP which, with probability at least $2/3$, is a yes-instance exactly when $x \in L$. The hardness holds already for the instances whose ground set is a hypercube $\{0, 1\}^m$, identified with $\{1, \dots, 2^m\}$, and whose family of generators contains the coordinate sets $\{w \in \{0, 1\}^m : w_j = 1\}$ for $j = 1, \dots, m$.

## Remarks

The source's claims beyond the statement above. Reducing MDCP deterministically to Partial-MCSP, the minimization of circuits that agree with a partial Boolean function given as a list of points with their values (Definition 2, p. 22:3), the source obtains that Partial-MCSP is NP-hard under randomized reductions (§3.3, p. 22:17). Combined with further ideas, the technique proves that [multi-output MCSP is NP-hard](../../minimum-circuit-size-problem/multi-output-mcsp-np-hard.md) (Theorem 4, p. 22:5).

## Depends on

- [Discrete complexity and the problem MDCP](discrete-complexity-and-mdcp.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

- [Bounded set cover is NP-hard to approximate within any constant factor](bounded-set-cover-hard-to-approximate.md)
- [Power-of-two padding preserves bounded set covers](power-of-two-padding-for-bounded-set-cover.md)
- [The MDCP instance of a bounded set cover instance](mdcp-instance-of-a-set-cover-instance.md)
- [A randomized reduction from bounded set cover to MDCP](bounded-set-cover-reduces-to-mdcp.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, *NP-hardness of circuit minimization for multi-output functions*, in 35th Computational Complexity Conference (CCC 2020), LIPIcs 169, Article 22, 22:1–22:36, doi:[10.4230/LIPIcs.CCC.2020.22](https://doi.org/10.4230/LIPIcs.CCC.2020.22): §3.2, p. 22:16, for the NP-hardness of MDCP under polynomial-time randomized reductions; §1.1, p. 22:4, for the hardness on hypercubes with the coordinate sets among the generators.
