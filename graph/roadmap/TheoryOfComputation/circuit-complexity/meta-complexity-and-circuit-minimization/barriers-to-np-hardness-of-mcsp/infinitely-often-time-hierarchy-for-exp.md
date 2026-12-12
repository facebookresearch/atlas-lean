# The time hierarchy against infinitely-often polynomial time

An infinitely-often simulation decides a language correctly on **all** strings at each of infinitely many lengths. To separate $\mathrm{EXP}$ from a class with such polynomial-time simulations, the hierarchy argument needs more than $\mathrm P\ne\mathrm{EXP}$.

## Expansion

Supply the diagonalization for this step: identify one language in $\mathrm{EXP}$ for which each deterministic polynomial-time decider disagrees with the language on at least one input of every sufficiently large length. The cutoff may depend on the decider.

## Depends on

- [The class EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md)
- [The complexity class P](../../../complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

None.

## Sources

- J. M. Hitchcock and A. Pavan, [“On the NP-Completeness of the Minimum Circuit Size Problem”](https://doi.org/10.4230/LIPIcs.FSTTCS.2015.236), FSTTCS 2015, proof of Corollary 4.2, second case, p. 243, where the infinitely-often simulation is used to separate the classes.
