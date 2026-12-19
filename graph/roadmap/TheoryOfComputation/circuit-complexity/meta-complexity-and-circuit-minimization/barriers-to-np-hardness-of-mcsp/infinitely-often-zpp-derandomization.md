# The infinitely-often derandomization of ZPP

In the hard-circuit case of the EXP separation, the derandomization must apply when the lower bound holds at **infinitely many** input lengths, not necessarily at all sufficiently large lengths.

## Expansion

Give the infinitely-often form of Impagliazzo–Wigderson derandomization used by Hitchcock and Pavan: starting with a language in $\mathrm E$ requiring circuits larger than $2^{\rho m}$ at infinitely many lengths $m$ for a fixed $\rho>0$, obtain for each language in $\mathrm{ZPP}$ a deterministic polynomial-time decider that agrees with it on every string of length $n$ for infinitely many $n$.

## Depends on

- [The class E](../../../complexity-classes/time-and-space-complexity-classes/e.md)
- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)
- [ZPP](../../../complexity-classes/time-and-space-complexity-classes/zpp.md)
- [The complexity class P](../../../complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

None.

## Sources

- J. M. Hitchcock and A. Pavan, [“On the NP-Completeness of the Minimum Circuit Size Problem”](https://doi.org/10.4230/LIPIcs.FSTTCS.2015.236), FSTTCS 2015, proof of Corollary 4.2, second case, p. 243.
- R. Impagliazzo and A. Wigderson, [“P = BPP if E Requires Exponential Circuits: Derandomizing the XOR Lemma”](https://doi.org/10.1145/258533.258590), STOC 1997, pp. 220–229 (hardness-versus-randomness construction).
