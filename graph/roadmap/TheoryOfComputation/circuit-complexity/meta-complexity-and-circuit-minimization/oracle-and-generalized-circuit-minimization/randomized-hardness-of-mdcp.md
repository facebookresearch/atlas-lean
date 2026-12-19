# Randomized NP-hardness of the Minimum Discrete Complexity Problem

The Minimum Discrete Complexity Problem (MDCP) is NP-hard under polynomial-time randomized reductions: every language in $\mathrm{NP}$ reduces to deciding whether a target set can be constructed from the given sets in at most the specified number of operations. A randomized polynomial-time reduction maps each input to one MDCP instance whose answer is correct with bounded error. Hardness holds even when the ground set is a Boolean cube and the supplied family contains all its coordinate sets. Additional generators are allowed; this is not a hardness result for ordinary single-output MCSP.

## Proof sketch

Ilango, Loff and Oliveira start with the constant-factor gap for bounded Set Cover and sample a target on a larger universe, one block per element. A small cover gives a short union construction. For the converse, Lemma 11 uses criticality to recover a cover from the generators used in a short construction. Lemma 9 supplies criticality with probability tending to one. The two directions separate the yes- and no-instances of the cover gap.

## Depends on

- [The Minimum Discrete Complexity Problem](minimum-discrete-complexity-problem.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

- [Gap hardness for bounded Set Cover](bounded-set-cover-gap.md)
- [A random block target is critical with high probability](random-block-targets-are-critical.md)
- [A cover gives a short union construction](covers-give-short-union-constructions.md)
- [Recovering a cover from a construction of a critical target](recovering-a-cover-from-a-construction.md)
- [Encoding the instances of the block reduction](block-reduction-instance-encoding.md)

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, [“NP-Hardness of Circuit Minimization for Multi-Output Functions”](https://doi.org/10.4230/LIPIcs.CCC.2020.22), CCC 2020, §1.1.1, p. 22:4 (hypercube restriction); §3.2, p. 22:16, conclusion following Lemma 11.
