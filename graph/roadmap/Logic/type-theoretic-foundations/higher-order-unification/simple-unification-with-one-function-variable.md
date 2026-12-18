# Simple second-order unification with one second-order variable is undecidable

Second-order unification stays undecidable for systems with a single second-order variable occurring at most five times, when all arguments of variables are ground terms and first-order variables may occur.

**Theorem (Levy and Veanes).** There are an integer $n$ and a finite signature with at least one constant over which [second-order unification](second-order-unification-problems.md) is undecidable for systems of equations in which

1. the arguments of all variables are ground terms,
2. these arguments have depth less than $n$,
3. all variables have arity less than $n$,
4. the second-order variable has at most five occurrences, and
5. there is a single second-order variable; first-order variables may occur.

This is case (a) of Corollary 16 of the source. A system in which all arguments of second-order variables are ground terms is called *simple* (Section 2.1); the undecidability of simple second-order unification is Schubert's result, credited in condition 1, and Levy and Veanes's proof adds the other conditions (Section 7, item 10). They remark, without giving the proof, that the corollary remains true over a signature consisting of a single constant and a single function symbol of arity greater than one, by encoding techniques of Farmer. Over unary function symbols only, second-order unification is decidable (Section 7, item 3).

The conditions on arguments separate this fragment from the result of [Ganzinger, Jacquemard and Veanes](second-order-unification-with-one-function.md), where the variable occurs at most twice. Its arguments need not be ground; the reduction uses an argument containing individual variables. Case (b) of Corollary 16, with two second-order variables and no first-order variables, is [second-order unification with two second-order variables](restricted-second-order-unification-is.md).

## Depends on

- [Second-order unification problems](second-order-unification-problems.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- Levy and Veanes, Theorem 14 and Corollary 15: a machine-acceptance encoding followed by a fixed universal-machine instance. Section 4 supplies the prescribed variable and occurrence transformations. A bare undecidable machine predicate does not give this bounded equation family.
- [Some multi-stack machine has an undecidable halting set](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)

## Expansion

Both cases of Corollary 16 come from the fixed system $S_u(X, F, G)$ of Corollary 15, obtained from a universal Turing machine as described on the page for [two second-order variables](restricted-second-order-unification-is.md), and from the transformations of Section 4 of the source.

Levy and Veanes also translate any system of second-order equations into an equisolvable system of interpolation equations with at most one second-order variable, of the same second-order arity, with at most one more occurrence of second-order variables, and simple if the given system is, at the cost of additional first-order variables (Theorem 9 of the source). With Farmer's theorem that second-order unification is undecidable even when all second-order variables are unary, which they cite and do not reprove (Theorem 10 of the source), this gives undecidability with a single unary second-order variable (Corollary 11). They add that this can be sharpened to signatures whose only function symbols are a constant and a binary function symbol. Cerna and Parsert, citing a survey by Levy, note that the number of second-order variables therefore plays only a minor role for decidability.

## Sources

- J. Levy and M. Veanes, "On the undecidability of second-order unification", *Information and Computation* 159(1–2):125–150, 2000, doi:[10.1006/inco.2000.2877](https://doi.org/10.1006/inco.2000.2877); read in the authors' copy at <https://www.iiia.csic.es/~levy/papers/sou.pdf>, whose numbering is used here: Section 2.1 (simple systems), Theorem 9 and Corollary 11 of Section 5 with Farmer's theorem stated as Theorem 10, Section 6 with Corollaries 15 and 16 and the remark after Corollary 16, and Section 7, items 3, 9 and 10.
- D. M. Cerna and J. Parsert, "One is all you need: Associative Second-order Unification without First-order Variables", *Logical Methods in Computer Science* 22(2), paper 3, 2026, doi:10.46298/lmcs-22(2:3)2026; [journal PDF](https://lmcs.episciences.org/17994/pdf): Section 1 (the remark, citing Levy's survey "On the limits of second-order unification", UNIF 2014, on the role of the number of second-order variables).
