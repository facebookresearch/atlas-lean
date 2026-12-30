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
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- Levy and Veanes, Theorem 14 and Corollary 15: a machine-acceptance encoding followed by a fixed universal-machine instance. Section 4 supplies the prescribed variable and occurrence transformations. A bare undecidable machine predicate does not give this bounded equation family.
- [Some multi-stack machine has an undecidable halting set](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)
- [One-variable interpolation packing preserves solvability](interpolation-packing-preserves-solvability.md)

## Expansion

Both cases of Corollary 16 use the fixed two-equation system $S_u(X,F,G)$ of Corollary 15. The proof chain starts with the acceptance equivalence of Theorem 14 and then specializes to a fixed universal Turing machine. For case (b), substituting a ground input term for $X$ removes the first-order variable; see [the two-variable case](restricted-second-order-unification-is.md). For case (a), the derivation from the fixed family, including the role of the Section 4 results cited after Corollary 15, must account for the interpolation normalization and verify the uniform ground-argument depth and arity bounds and the five-occurrence limit. The [packing theorem](interpolation-packing-preserves-solvability.md) applies once the system is in interpolation form: it preserves maximal second-order arity and simplicity and adds at most one second-order occurrence. The normalization in Lemma 8, which Levy and Veanes state without proof, is a separate step of the full Theorem 9 reduction. The packing theorem does not by itself bound the argument depth of the normalized fixed family.

Corollary 11 combines the full Theorem 9 reduction with Farmer’s undecidability theorem for systems whose second-order variables are all unary, cited but not reproved as Theorem 10. The further restriction to a signature consisting of one constant and one binary function symbol is stated using Farmer’s encoding techniques, without the encoding proof. Cerna and Parsert, citing Levy’s survey in Section 1, point to the one-variable reduction as evidence that the number of distinct second-order variables alone tells little about decidability.

## Sources

- J. Levy and M. Veanes, "On the undecidability of second-order unification", *Information and Computation* 159(1–2):125–150, 2000, doi:[10.1006/inco.2000.2877](https://doi.org/10.1006/inco.2000.2877); read in the authors' copy at <https://www.iiia.csic.es/~levy/papers/sou.pdf>, whose numbering is used here: Section 2.1 (simple systems), Theorem 9 and Corollary 11 of Section 5 with Farmer's theorem stated as Theorem 10, Section 6 with Corollaries 15 and 16 and the remark after Corollary 16, and Section 7, items 3, 9 and 10.
- D. M. Cerna and J. Parsert, "One is all you need: Associative Second-order Unification without First-order Variables", *Logical Methods in Computer Science* 22(2), paper 3, 2026, doi:10.46298/lmcs-22(2:3)2026; [journal PDF](https://lmcs.episciences.org/17994/pdf): Section 1 (the remark, citing Levy's survey "On the limits of second-order unification", UNIF 2014, on the role of the number of second-order variables).
