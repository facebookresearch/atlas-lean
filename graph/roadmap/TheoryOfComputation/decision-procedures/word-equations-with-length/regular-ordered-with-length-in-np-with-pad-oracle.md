# Regular-ordered equations with length constraints are in NP with a PAD oracle

Satisfiability of a regular-ordered word equation with an existential Presburger length constraint is decidable. It takes nondeterministic polynomial time with an oracle for existential Presburger arithmetic with divisibility, and is in NEXP.

The input is a single regular-ordered word equation $L = R$ over an alphabet of constants, together with a length constraint $\theta$. The constraint $\theta$ is an [existential Presburger formula](existential-presburger-arithmetic-with-divisibility.md) over the length variables $|x|$ of the variables $x$ of the equation, with integer coefficients in binary. Solutions map variables to possibly empty words. The question is whether some solution $\sigma$ of $L = R$ satisfies $\theta$ with each $|x|$ interpreted as $|\sigma(x)|$.

1. This problem is decided by a nondeterministic polynomial-time algorithm with an oracle for the satisfiability of existential PAD formulas.
2. The problem is in [NEXP](../../complexity-classes/time-and-space-complexity-classes/nexp.md).

Lin and Majumdar call this class regular-oriented. Both statements are about a single equation; the usual reduction of a system of equations to one equation does not preserve regular-orderedness.

## Depends on

- [Word equations with length and regular constraints](length-and-regular-constraints.md)
- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)
- [Existential Presburger arithmetic with divisibility](existential-presburger-arithmetic-with-divisibility.md)
- [The complexity class NP](../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [The complexity class NEXP](../../complexity-classes/time-and-space-complexity-classes/nexp.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Counter system of a quadratic word equation](counter-system-of-a-quadratic-word-equation.md)
- [Counter systems capture length abstractions of quadratic equations](counter-system-captures-length-abstraction.md)
- [Counter systems of regular-ordered equations are flat](counter-systems-of-regular-ordered-equations-are-flat.md)
- [Reachability in flat counter systems with 1-variable-reducing cycles](flat-counter-system-reachability-with-pad-oracle.md)
- [Existential Presburger arithmetic with divisibility is in NEXP](existential-pad-is-in-nexp.md)

## Expansion

By the length-abstraction theorem the instance is satisfiable exactly when some run of the counter system $\mathcal C(E)$ of $E = (L = R)$ goes from $(E, \mathbf v)$ to the control state $\varepsilon = \varepsilon$ for a vector $\mathbf v$ satisfying $\theta$. The counter system may have exponentially many control states, but it is flat with 1-variable-reducing simple cycles of linear length and simple paths of quadratic length. The algorithm guesses one skeleton of $\mathcal C(E)$ from $E$ to $\varepsilon = \varepsilon$: a path through the strongly connected components with each component expanded. The skeleton has polynomial size, and each of its transitions is a step of Levi's method that is checked in polynomial time. The reachability theorem for flat counter systems, applied to the skeleton with the condition $\theta(\bar x)$, gives statement 1. As there, an accepting run asks one polynomial-size query and accepts exactly when it is satisfiable, which gives statement 2.

*Scope.* Section 2 of the source allows arbitrary Presburger length constraints. Its reachability theorem and the query above need an existential side condition, so the statements are given for existential constraints. For arbitrarily quantified constraints the NEXP bound cannot hold. A constraint conjoined with the trivial equation $a = a$ can be any Presburger sentence, and deciding Presburger arithmetic has a double-exponential worst-case lower bound ([Fischer–Rabin](../presburger-arithmetic-and-real-addition/fischer-rabin-lower-bound-for-presburger-arithmetic.md)). This comparison is made here, not in the source. The source states, as of 2021, that the decidability of word equations with length constraints in general is open, and leaves open whether divisibility is necessary for regular-ordered equations without regular constraints.

## Sources

- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4:4), 2021, <https://doi.org/10.46298/lmcs-17(4:4)2021>; numbers from the accepted version arXiv:2007.15478v6: Section 1 (the open general problem), Section 2 (length constraints, single equations, PAD), Section 5.3 with Theorem 5.4 and the paragraph after the proof of Lemma 5.6, Remark 5.7 (systems of equations) and the paragraph after Proposition 5.11. Conference version: ATVA 2018, LNCS 11138, pp. 352–369, <https://doi.org/10.1007/978-3-030-01090-4_21>.
