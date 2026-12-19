# A lottery of two-level orbit reporters preserves every shifted testing distance at once

The input is a finite abelian group and the output alphabet is finite. In each column
of the stochastic reporter, no input probability exceeds $r>1$ times any other.
For each displacement, average the distance from the output law at $i$ to that at $i+d$
over uniform $i$, using the sum of absolute differences (twice total variation). A single
lottery over subsets reproduces this whole profile. Announce the chosen subset and a
phase from the group: a phase has relative weight $r$ when its translate by the input
lands in that subset, and weight one otherwise. The resulting reporter obeys the same
cap; for *every* starting input its distance to the displaced row is now the prescribed
average. The construction preserves exact distances, not just their largest weighted
sum, and makes no symmetry assumption on the original channel or its report alphabet.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference for finite laws. Exact realization of an entire displacement profile by translated capped reports is proved here.
