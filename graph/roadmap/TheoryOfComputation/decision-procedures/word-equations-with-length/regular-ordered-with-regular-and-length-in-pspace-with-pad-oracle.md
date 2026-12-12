# Regular-ordered equations with regular and length constraints are in PSPACE with a PAD oracle

Satisfiability of a regular-ordered word equation with an existential Presburger length constraint and regular constraints given by explicit automata is decidable. It takes polynomial space with an oracle for existential Presburger arithmetic with divisibility, and is in NEXP.

The input is a single regular-ordered word equation $L = R$ over an alphabet $A$ of constants, with two further parts:

- a length constraint $\theta$, an [existential Presburger formula](existential-presburger-arithmetic-with-divisibility.md) over the length variables $|x|$ with integer coefficients in binary;
- a set $S$ of regular constraints $x \in \mathcal L(\mathcal A)$, each given by an explicitly listed nondeterministic finite automaton $\mathcal A$ over $A$.

Solutions map variables to possibly empty words. The question is whether some solution $\sigma$ of $L = R$ satisfies $\theta$, with each $|x|$ interpreted as $|\sigma(x)|$, and every regular constraint in $S$.

1. This problem is decided by a polynomial-space algorithm with an oracle for the satisfiability of existential PAD formulas.
2. The problem is in [NEXP](../../complexity-classes/time-and-space-complexity-classes/nexp.md).

## Depends on

- [Word equations with length and regular constraints](length-and-regular-constraints.md)
- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)
- [Existential Presburger arithmetic with divisibility](existential-presburger-arithmetic-with-divisibility.md)
- [Polynomial space for decision problems](../../complexity-classes/time-and-space-complexity-classes/pspace.md)
- [The complexity class NEXP](../../complexity-classes/time-and-space-complexity-classes/nexp.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Counter system of a quadratic word equation](counter-system-of-a-quadratic-word-equation.md)
- [Counter systems of regular-ordered equations are flat](counter-systems-of-regular-ordered-equations-are-flat.md)
- [Reachability in flat counter systems with 1-variable-reducing cycles](flat-counter-system-reachability-with-pad-oracle.md)
- [Existential Presburger arithmetic with divisibility is in NEXP](existential-pad-is-in-nexp.md)
- [Nielsen transformations decide quadratic word equations](nielsen-transformations-solve-quadratic-equations.md)

## Expansion

This node still needs to be broken down; the steps below are those of the source, and each needs its own page.

*Annotated counter system (Section 4).* The automata have $r$ states in total. Each word $w$ has a Boolean $r \times r$ transition matrix $\phi(w)$, and $w \mapsto \phi(w)$ is a monoid morphism. The rewriting of Levi's method is annotated with an assignment $f$ of realizable matrices to the variables, as in Section 3.2 of the source. The counter system $\mathcal C(E, S)$ has as control states the pairs $(E', f')$ reachable from some $(E, f)$ with $f$ consistent with $S$, and it has the transitions of $\mathcal C(E)$; the source prints $(E_1, f_2)$ for the source state of the transition of a step $(E_1, f_1) \Rightarrow (E_2, f_2)$. The length abstraction of $(E, S)$ is the union over consistent assignments $f$ of two sets intersected: the initial counter values from which $(\varepsilon = \varepsilon, \varnothing)$ is reachable, and the realizable lengths $\{\mathbf v : \mathbf v(x) \in \mathrm{LEN}(\phi^{-1}(f(x))) \text{ for all } x\}$ (Theorem 4.3). These semilinear sets of realizable lengths can be enumerated as linear sets in polynomial space (Lemma 4.4), which the source derives from the proof of a result of Kopczyński and To on Parikh images.

*Flatness and acceleration (Section 5).* The counter system $\mathcal C(E, S)$ is again flat with 1-variable-reducing cycles, of exponential length, while its skeletons have the polynomial length of those of $\mathcal C(E)$ (Lemma 5.9). The cycle formulas, with coefficients in binary, are computed in polynomial space (Lemma 5.10). The abbreviated residual-path formula in the proof of Lemma 5.10 drops the guards of the individual steps, so it must be corrected as on the page on [accelerating a 1-variable-reducing cycle](accelerating-a-one-variable-reducing-cycle.md). The algorithm guesses a consistent $f$ and a skeleton. It enumerates one linear set $\eta$ for the realizable lengths of each fiber $\phi^{-1}(f(x))$, their conjunction over the variables, and asks the polynomial-size query $\theta \wedge \eta \wedge \exists \bar x'\, \psi$ (Theorem 5.8). For the NEXP bound, an accepting run asks a single query and accepts exactly when it is satisfiable. A nondeterministic exponential-time machine guesses $f$, $\eta$, the skeleton and the cycle coefficients, all computable in polynomial space and so in exponential time, and runs the NEXP procedure for existential PAD on the query.

*Scope.* As for equations without regular constraints, the length constraint is taken existential. The source's example of a regular-oriented equation with regular constraints whose length abstraction needs divisibility (Proposition 5.11) states the equation $xy = yz$ but proves the claim for $xz = zy$.

A good expansion adds pages for the annotated counter system $\mathcal C(E, S)$ and Theorem 4.3, for Lemma 4.4 from the result of Kopczyński and To, and for Lemmas 5.9 and 5.10 with the corrected cycle formulas. It then links them here.

## Sources

- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4:4), 2021, <https://doi.org/10.46298/lmcs-17(4:4)2021>; numbers from the accepted version arXiv:2007.15478v6: Section 3.2 (transition matrices of regular constraints), Section 4 with Theorem 4.3 and Lemma 4.4, Section 5.3 with Theorem 5.8, Lemmas 5.9 and 5.10, and Proposition 5.11.
- E. Kopczyński and A. W. To, "Parikh images of grammars: complexity and applications", 25th Annual IEEE Symposium on Logic in Computer Science (LICS 2010), cited by the source for Lemma 4.4; not read here.
