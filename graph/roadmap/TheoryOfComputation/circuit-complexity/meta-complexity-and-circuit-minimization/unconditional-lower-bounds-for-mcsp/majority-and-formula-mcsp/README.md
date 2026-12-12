# Majority and formula MCSP

How much can one learn from the exact minimum number of leaves in a Boolean formula? Ilango's Theorems 1.6 and 4.1 state that for every fixed depth $d\ge 2$, majority has a non-uniform $\mathrm{AC}^0$ truth-table reduction to $(\mathrm{AC}^0_d)\text{-}\mathrm{MCSP}$. Theorem 1.6 gives the consequence that this minimization language is outside $\mathrm{AC}^0[p]$ for every prime $p$. The majority test in §4 accepts a tie: a string of length $n$ is accepted when its weight is **at least** $n/2$.

## The problem

- [Minimum leaf size of a depth-bounded formula](formula-leaf-size.md)
- [The minimum formula size decision problem](formula-mcsp.md)
- [Non-uniform AC0 truth-table reductions](truth-table-reduction.md)

## The two cases

Ilango splits the reduction according to whether changing one entry of a truth table of length $m$ can change its minimum leaf size by more than $m^{1/4}$. The test uses two lengths, $q^{10}$ and $q^{50}$, for a power of two $q$ of order $n^2$. If the change stays within the bound at either length, Appendix A uses biased random truth tables to distinguish input weights. Its ingredients include [Hoeffding's inequality](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/hoeffding-bernoulli-sum-abs-tail.md), the [upper](../../../../../Probability/concentration-inequalities/mcdiarmid-s-inequality/measure-real-sub-integral-ge-le-of-bound.md) and [lower](../../../../../Probability/concentration-inequalities/mcdiarmid-s-inequality/measure-real-integral-sub-ge-le-of-bound.md) bounded-differences tails, and a counting lower bound for random Boolean functions (compare [Shannon's circuit bound](../../../shannon-s-circuit-size-lower-bound/shannon-hard-function.md)).

If there is a larger change at both lengths, §4.2 uses optimal AND-rooted formulas. Proposition 4.4 selects child sizes with a common first nonzero base-$p$ digit for the least prime $p>n$; [Bertrand's postulate](../../../../../NumberTheory/distribution-of-primes/prime-gaps-short-intervals/bonse-s-inequality/bonse-nth-succ-lt.md) bounds this prime. The reduction reads the weight from the **exact** leaf size, not a multiplicative approximation. Lemma 2.3 states the product bounds for factors that are not identically zero, including the constant-one case; Lemma 4.6 states the subconjunction identity also for the empty selection.

- [Complementation preserves minimum leaf size](complementation.md)
- [Turning on one truth-table entry](one-entry-change.md)
- [Leaf size of a conjunction on disjoint inputs](disjoint-conjunction.md)
- [Subconjunctions of a minimum AND-rooted formula](optimal-subconjunctions.md)
- [Reading Hamming weight from minimum leaf size](weight-from-leaf-size.md)

## The majority lower bound

- [Parity has a small DNF of majorities](parity-by-majorities.md)
- [Majority is not in AC0[p] for an odd prime](odd-prime-majority.md)

Ilango invokes the lower bounds of Razborov and Smolensky. For modulus two, see also [Razborov's majority lower bound](../../../razborov-majority-not-in-ac0-mod-two.md), stated there for majority with a strict threshold.

## Sources

- Rahul Ilango, [*Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]*](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, Theorem 1.6, §1.4, §2, §4 and Appendix A.
