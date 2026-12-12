# Halting and positive symmetric equilibria on some tape ring

From a deterministic blank-tape machine $M$ in the halting reduction, Bouyer, Markey and Vester construct a succinct symmetric game network with LTL objectives, with initial configuration $\gamma_n$ for each ring size $n\geq3$. Each player observes the ordered triple consisting of its left neighbor, itself and its right neighbor. If $M$ halts, some size admits a positive symmetric **memoryless** Nash equilibrium from $\gamma_n$. If $M$ does not halt, no size admits even a positive Nash equilibrium. Thus deciding positive symmetric existence at **some** size is undecidable, with or without the memoryless restriction.

## Proof sketch

One player represents one tape cell. Two boundary markers enclose the simulated tape; the initial head and all blank symbols are prescribed. A cell can read a neighboring head, so the updates of a halting computation fit a single memoryless local policy on a sufficiently large ring. The LTL tests enforce correct local steps, preservation of the boundaries and eventual stabilization. In the converse direction, the authors read the halting computation from a play satisfying every cell’s objective.

## Depends on

- [Succinct symmetric game networks](succinct-network.md)
- [Symmetric pure Nash equilibrium from a configuration](symmetric-equilibrium.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- P. Bouyer, N. Markey and S. Vester, [“Nash equilibria in symmetric graph games with partial observation”](https://doi.org/10.1016/j.ic.2016.10.010), *Information and Computation* 254 (2017), 238–258, §5.1, Figs. 5–6, Lemmas 31–32 and the paragraph following Lemma 32.
- P. Bouyer, N. Markey and S. Vester, [“Nash Equilibria in Symmetric Games with Partial Observation”](https://doi.org/10.4204/EPTCS.146.7), *SR 2014*, EPTCS 146, 49–55, §3, tape-cell proof outline following Theorem 12.
