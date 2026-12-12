# Regular-ordered equations with length constraints are in NP with a PAD oracle

Satisfiability of a regular-ordered word equation with an existential Presburger length constraint is decidable. It is in NP relative to an oracle for existential Presburger arithmetic with divisibility, and in NEXP.

The input is a single regular-ordered word equation $L = R$ over an alphabet of constants, together with a length constraint $\theta$, encoded as a bitstring in a standard way. The constraint $\theta$ is an [existential Presburger formula](existential-presburger-arithmetic-with-divisibility.md) over the length variables $|x|$ of the variables $x$ of the equation, with integer coefficients in binary. Solutions map variables to possibly empty words. The question is whether some solution $\sigma$ of $L = R$ satisfies $\theta$ with each $|x|$ interpreted as $|\sigma(x)|$. Let $O$ be the oracle that decides the satisfiability of existential PAD formulas, encoded as bitstrings with coefficients in binary.

1. This problem is in [$\mathrm{NP}^O$](../../../complexity-classes/time-and-space-complexity-classes/npwith-oracle.md): a nondeterministic polynomial-time algorithm with oracle $O$ decides it.
2. The problem is in [NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md).

Lin and Majumdar call this class regular-oriented. Both statements are about a single equation.

## Remarks

The source's claims beyond the statement above. Lin and Majumdar (arXiv:2007.15478v6, Remark 5.7): “Note that the same example in Remark 5.3 shows that the reduction from a system of word equations — where each equation is regular-oriented — to a single word equation does not preserve regular-orientedness.” After Proposition 5.11: “This shows that Presburger with divisibility is crucial for this fragment. We leave as an open problem whether the same lower bound holds even when regular constraints are not imposed.” The open status of word equations with length constraints in general is quoted on [Word equations with length and regular constraints](../length-and-regular-constraints.md).

## Depends on

- [Word equations with length and regular constraints](../length-and-regular-constraints.md)
- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Existential Presburger arithmetic with divisibility](existential-presburger-arithmetic-with-divisibility.md)
- [NP relative to an oracle](../../../complexity-classes/time-and-space-complexity-classes/npwith-oracle.md)
- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Counter system of a quadratic word equation](counter-system-of-a-quadratic-word-equation.md)
- [Counter systems capture length abstractions of quadratic equations](counter-system-captures-length-abstraction.md)
- [Counter systems of regular-ordered equations are flat](counter-systems-of-regular-ordered-equations-are-flat.md)
- [Reachability in flat counter systems with 1-variable-reducing cycles](flat-counter-system-reachability-with-pad-oracle.md)
- [Existential Presburger arithmetic with divisibility is in NEXP](existential-pad-is-in-nexp.md)

## Expansion

The source's proof guesses one skeleton of the counter system $\mathcal C(E)$ of $E = (L = R)$ from $E$ to $\varepsilon = \varepsilon$: a path through the strongly connected components of its control structure, with each component expanded. The counter system may have exponentially many control states, but it is flat with 1-variable-reducing simple cycles of linear length and simple paths of quadratic length (Lemma 5.6), so the skeleton has polynomial size. The reachability theorem for flat counter systems, applied to the skeleton with $\theta$ as the condition on the initial counter values, then gives statement 1. The source states the NEXP bound in Theorem 5.4.

*Scope.* Section 2 of the source allows arbitrary Presburger length constraints. The reachability theorem that the proof applies takes an existential condition, so the statements are given for existential constraints.

## Sources

- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4:4), 2021, <https://doi.org/10.46298/lmcs-17(4:4)2021>; numbers from the accepted version arXiv:2007.15478v6: Section 2 (length constraints, single equations, PAD), Section 5.3 with Theorem 5.4 and the paragraph after the proof of Lemma 5.6, Remark 5.7 (systems of equations) and the paragraph after Proposition 5.11. Conference version: ATVA 2018, LNCS 11138, pp. 352–369, <https://doi.org/10.1007/978-3-030-01090-4_21>.
