# Undecidability with one bounded universal and two final witnesses

No algorithm decides the bounded-universal Diophantine truth predicate over $\mathbb N=\{0,1,\ldots\}$. Already with lower bound zero there is no algorithm that, on every input $U\in\mathbb Z[u]$ and $f\in\mathbb Z[u,x,y,z]$, decides whether

$$
\exists u\in\mathbb N\ \forall x\in\mathbb N\cap[0,U(u)]\ \exists y,z\in\mathbb N,\quad f(u,x,y,z)=0.
$$

The four variables occur under the mixed prefix $\exists\forall\exists^2$. This is not a statement about a purely existential equation in four unknowns.

## Depends on

- [Bounded-universal Diophantine inputs over the natural numbers](bounded-universal-diophantine-inputs.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Bounded polynomial positivity with a sign outside the range](bounded-positivity-with-a-sign-outside-the-range.md)
- [One outer variable and two final witnesses for bounded polynomial positivity](one-outer-variable-and-two-witnesses-for-bounded-positivity.md), for the encoding of the pair and of the test
- [Halting set](../../../TheoryOfComputation/degrees-and-hierarchies/turing-reducibility/halting-set.md)
- [The halting set is recognizable](../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/re-pred-halting-set.md)
- [The halting set is not Turing reducible to a decidable set](../../../TheoryOfComputation/degrees-and-hierarchies/turing-reducibility/not-turing-reducible-halting.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)

## Expansion

The encoding has pages, listed above. What remains is the interval form that the first of them uses, [two nonnegative parameters represent enumerable sets by intervals](two-parameter-interval-representation-of-enumerable-sets.md): its width condition $T_i-S_i\le G_i$ still has to be proved there. The interval representation named below, with nonnegative multipliers, does not state this condition.

## Related results

- [An interval representation of recursively enumerable sets](interval-representation-of-enumerable-sets.md): a second interval form of enumerable sets, with nonnegative multipliers.

## Sources

- Z.-W. Sun, [*Mixed quantifier prefixes over Diophantine equations with integer variables*](https://doi.org/10.1007/s11424-024-4159-z), J. Syst. Sci. Complex. 38 (2025), 2226–2251, read in the copy [arXiv:2103.08302v3](https://arxiv.org/pdf/2103.08302v3#page=5), §1, pp. 1 and 5, for the nonnegative domain and the bounded prefix with lower endpoint zero; p. 3 for the existence of a nonrecursive recursively enumerable set.
- W. Gasarch, [*Hilbert’s Tenth Problem: Refinements and Variants*](https://arxiv.org/pdf/2104.07220v1#page=15), arXiv:2104.07220v1, §7.1, Notation 7.1, pp. 15–16, for the two polynomial bounds, undecidability of the prefix and the count of four variables.
- Yu. V. Matiyasevich, *Arithmetical representations of enumerable sets with a small number of quantifiers*, Zap. Nauchn. Sem. LOMI 32 (1972), 77–84 (not read; unverified); [English translation](https://doi.org/10.1007/BF01084081), J. Soviet Math. 6 (1976), no. 4, 410–416 (not read; unverified).
