# de Nivelle–de Rijke: ordered resolution decides the guarded fragment

Ordered resolution with a depth-respecting ordering and selection of guard literals terminates on the clausal normal forms of equality-free guarded sentences, which gives a resolution decision procedure for the guarded fragment; a separate resolution strategy decides the loosely guarded fragment.

**Theorem (de Nivelle and de Rijke, 2003).** Consider the guarded fragment $\mathrm{GF}$ without equality: sentences over a finite relational vocabulary without constants, function symbols or the equality symbol, in which every quantifier is relativized by a relational atom (the guard) containing all variables free in its scope. De Nivelle and de Rijke give a satisfiability-preserving structural transformation of every such sentence $\varphi$ into a finite set $N_\varphi$ of guarded clauses, and a resolution calculus consisting of ordered resolution and ordered factoring with respect to an ordering that compares the term depth of ground literals first and is lifted to literals with variables by keeping only the comparisons that hold for all their ground instances, a selection function selecting a negative guard literal in every non-ground guarded clause without functional terms (a ground clause need not have one), and the standard redundancy criteria (deletion of tautologies and subsumed clauses). The calculus is refutationally complete, and every saturation of $N_\varphi$ under it is finite up to variable renaming. Hence it decides satisfiability of equality-free $\mathrm{GF}$. For the loosely guarded fragment without equality, in which a conjunction of atoms may act as guard provided every two quantified or free variables of the scope co-occur in one of its atoms, they give a separate resolution decision procedure with its own ordering and selection restrictions and a separate completeness proof.

## Expansion

Guarded clauses are characterized syntactically: every non-ground clause contains a negative guard literal covering all its variables, functional terms (introduced by Skolemization) are shallow and contain exactly the clause's variables, and ground clauses have bounded depth. One shows that ordered resolution and factoring with the chosen ordering and selection map guarded clauses to guarded clauses (after condensing), and that depth and number of variables of derived clauses stay bounded, so only finitely many clauses up to renaming arise. Refutational completeness is the general completeness of ordered resolution with selection under liftable orderings and standard redundancy. (If the clauses contain no constant, one fresh constant is added, so that ground instances exist; this does not change satisfiability.)

Logical equality is not covered by this calculus: treated as an uninterpreted relation, equality would make sentences such as $\exists x\, \neg (x = x)$ satisfiable. Guarded sentences with equality are decided instead by superposition (Ganzinger and de Nivelle), which is a different calculus.

Key unstated prerequisites needed before this node is ready for formalization:

- Structural (definitional) clause normal forms of guarded sentences and the class of guarded clauses
- Liftable orderings, selection functions and redundancy in ordered resolution
- Closure of guarded clause sets under the restricted inferences and the resulting finiteness bound

## Depends on

- [Guarded fragment of first-order logic](../undecidable-fragments-of-first-order-logic/guarded-and-fluted-fragments/guarded-fragment.md)

## Proof depends on

- [Refutational completeness of ordered resolution with selection](refutational-completeness-of-ordered-resolution.md)
- [Skolemization preserves satisfiability](skolemization-preserves-satisfiability.md)

## Sources

- H. de Nivelle and M. de Rijke, "Deciding the guarded fragments by resolution", Journal of Symbolic Computation 35(1) (2003), 21–58, [doi:10.1016/S0747-7171(02)00092-5](https://doi.org/10.1016/S0747-7171%2802%2900092-5) (decision procedures for the guarded and the loosely guarded fragment without equality).
