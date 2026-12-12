# Regular-ordered equations with regular and length constraints are in PSPACE with a PAD oracle

Satisfiability of a regular-ordered word equation with an existential Presburger length constraint and regular constraints given by explicit automata is decidable. It takes polynomial space with an oracle for existential Presburger arithmetic with divisibility, and is in NEXP.

The input is a single regular-ordered word equation $L = R$ over an alphabet $A$ of constants, with two further parts:

- a length constraint $\theta$, an [existential Presburger formula](existential-presburger-arithmetic-with-divisibility.md) over the length variables $|x|$ with integer coefficients in binary;
- a set $S$ of regular constraints $x \in \mathcal L(\mathcal A)$, each given by an explicitly listed nondeterministic finite automaton $\mathcal A$ over $A$.

Solutions map variables to possibly empty words. The question is whether some solution $\sigma$ of $L = R$ satisfies $\theta$, with each $|x|$ interpreted as $|\sigma(x)|$, and every regular constraint in $S$.

1. This problem is decided by a polynomial-space algorithm with an oracle for the satisfiability of existential PAD formulas.
2. The problem is in [NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md).

## Depends on

- [Word equations with length and regular constraints](../length-and-regular-constraints.md)
- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Existential Presburger arithmetic with divisibility](existential-presburger-arithmetic-with-divisibility.md)
- [Polynomial space for decision problems](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)
- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Counter system of a quadratic word equation](counter-system-of-a-quadratic-word-equation.md)
- [Counter systems of regular-ordered equations are flat](counter-systems-of-regular-ordered-equations-are-flat.md)
- [Reachability in flat counter systems with 1-variable-reducing cycles](flat-counter-system-reachability-with-pad-oracle.md)
- [Existential Presburger arithmetic with divisibility is in NEXP](existential-pad-is-in-nexp.md)

## Expansion

This node still needs to be broken down; the steps below are those of the source, and each needs its own page.

*Annotated counter system (Section 4).* The automata have $r$ states in total. Each word $w$ has a Boolean $r \times r$ transition matrix $\phi(w)$, and $w \mapsto \phi(w)$ is a monoid morphism. The rewriting of Levi's method is annotated with an assignment $f$ of realizable matrices to the variables, as in Section 3.2 of the source, whose Proposition 3.2 characterizes solvability with regular constraints by this annotated rewriting. The counter system $\mathcal C(E, S)$ has as control states the pairs $(E', f')$ reachable from some $(E, f)$ with $f$ consistent with $S$. For each step $(E_1, f_1) \Rightarrow (E_2, f_2)$ it has a transition with the formula of the step $E_1 \Rightarrow E_2$ in $\mathcal C(E)$. Section 4 prints the source state of this transition as $(E_1, f_2)$; the step starts at $(E_1, f_1)$. The length abstraction of $(E, S)$ is the union over consistent assignments $f$ of two sets intersected: the initial counter values from which $(\varepsilon = \varepsilon, \varnothing)$ is reachable, and the realizable lengths $\{\mathbf v : \mathbf v(x) \in \mathrm{LEN}(\phi^{-1}(f(x))) \text{ for all } x\}$ (Theorem 4.3). These semilinear sets of realizable lengths can be enumerated as linear sets in polynomial space (Lemma 4.4), which the source derives from the proof of a result of Kopczyński and To on Parikh images.

*Flatness and acceleration (Section 5).* The counter system $\mathcal C(E, S)$ is again flat with 1-variable-reducing cycles, of exponential length, while its skeletons have the polynomial length of those of $\mathcal C(E)$ (Lemma 5.9). The cycle formulas, with coefficients in binary, are computed in polynomial space (Lemma 5.10). The formulas printed in the proof of Lemma 5.10 are $M \mid (y - y') \wedge y' \le y \wedge \bigwedge_{x \ne y} x' = x$ for the cycle and $y' = y - M'$ together with $x' = x$ for $x \ne y$ for the residual path; they contain no guard $z > 0$ for the steps $\mathrm{SUB}_{y,z}$. With these guards, the residual-path formula also requires $z > 0$ for every counter $z$ that the path subtracts. The cycle formula becomes $\bar x' = \bar x \vee \bigl(\bigwedge_z z > 0 \wedge y' < y \wedge M \mid (y - y') \wedge \bigwedge_{x \ne y} x' = x\bigr)$, with $z$ ranging over the counters that the cycle subtracts. The proof of Lemma 5.1 prints the same cycle formula. The algorithm guesses a consistent $f$ and a skeleton. It enumerates one linear set $\eta$ for the realizable lengths of each fiber $\phi^{-1}(f(x))$, their conjunction over the variables, and asks the query $\theta \wedge \eta \wedge \exists \bar x'\, \psi$ (Theorem 5.8). The source states the NEXP bound in Theorem 5.8 and gives no separate argument for it.

*Scope.* As for equations without regular constraints, the length constraint is taken existential. The proof of Proposition 5.11 names the equation $xy = yz$ with the regular constraints $x, y \in \#(a+b)^*$. The length abstraction it computes, $l_x = l_y > 0$ with $l_x \mid l_z$, and the solutions it considers in the converse direction are those of $xz = zy$ with these constraints.

A good expansion adds pages for the annotated counter system $\mathcal C(E, S)$ with Proposition 3.2 and Theorem 4.3, for Lemma 4.4 from the result of Kopczyński and To, for Lemmas 5.9 and 5.10 with the guarded formulas, and for polynomial space relative to an oracle. It then links them here.

## Sources

- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4:4), 2021, <https://doi.org/10.46298/lmcs-17(4:4)2021>; numbers from the accepted version arXiv:2007.15478v6: Section 3.2 (transition matrices of regular constraints) with Proposition 3.2, Section 4 with Theorem 4.3 and Lemma 4.4, the proof of Lemma 5.1, and Section 5.3 with Theorem 5.8, Lemmas 5.9 and 5.10, and Proposition 5.11.
- E. Kopczyński and A. W. To, "Parikh images of grammars: complexity and applications", 25th Annual IEEE Symposium on Logic in Computer Science (LICS 2010), cited by the source for Lemma 4.4; not read here.
