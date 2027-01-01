# Second-order unification with one function variable occurring at most twice is undecidable

Second-order unification remains undecidable for problems in which a single function variable occurs, at most twice, when first-order (individual) variables may also occur.

**Theorem (Ganzinger, Jacquemard and Veanes).** [Second-order unification](second-order-unification-problems.md), with syntactic equality, is undecidable for problems in which exactly one function variable occurs, and it occurs at most twice: no algorithm decides whether such a problem has a unifier.

Their proof establishes this for single equations over one fixed finite signature: the symbols of a fixed ground rewrite system, a further function symbol, a binary symbol and a constant. In these equations the function variable occurs exactly twice and exactly eight individual variables occur. The theorem as its authors state it gives no bound on the number of individual variables. Cerna and Parsert list the result as "one second-order variable with at least eight first-order variables".

The individual variables cannot be dropped. The authors remark, citing Levy and Veanes, that with only one function variable, occurring at most twice, and no individual variables, second-order unification reduces to ground reachability and is decidable. With one function variable occurring arbitrarily often and no individual variables, associative second-order unification is undecidable (Cerna and Parsert). Some symbol of arity at least two is needed for any undecidable fragment, since second-order unification over unary function symbols only is decidable (Farmer).

This fragment differs from [simple second-order unification with one second-order variable](simple-unification-with-one-function-variable.md) (Levy and Veanes, Corollary 16(a)). There the second-order variable may occur up to five times but all arguments of variables are ground; here it occurs at most twice. An argument contains individual variables in the proof’s constructed equations, not as a requirement on every input.

## Depends on

- [Second-order unification problems](second-order-unification-problems.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Rigid reachability is undecidable](rigid-reachability-is-undecidable.md)
- [One second-order equation for a rigid reachability constraint](second-order-equation-encoding-a-rigid-constraint.md)
- [The packed constraint is solvable exactly when the paired reductions exist](packed-constraint-solvability.md)

## Expansion

The hardness premise is Lemma 1 of Ganzinger, Jacquemard and Veanes: an effective construction of two fixed tree automata and two ground rule systems for which the existence of the paired reductions, with both terms accepted by their respective automata, is undecidable in the input configuration term. Section 3 cites the construction and sketches the shifted pairing; the construction and its undecidability proof are not covered by the linked lemmas. [Lemma 4](packed-constraint-solvability.md) identifies that decision problem with solvability of the [packed constraints](labelled-ground-rule-family-for-rigid-reachability.md), giving the hardness step of [Theorem 1](rigid-reachability-is-undecidable.md). The [equation encoding](second-order-equation-encoding-a-rigid-constraint.md) of Lemma 5 computably maps each of these constraints to one second-order equation with two occurrences of the sole function variable. A decision procedure for those equations would therefore decide the constraint family, yielding Theorem 2.

Levy and Veanes describe Lemma 5 as an analogue of their Lemma 2, not a direct application (Section 4, after Corollary 7, and Section 7, item 11). Their lemma requires the instantiated target and rule sides to be ground over the original signature. The rules in the packed constraints are already ground, but the candidate substitutions for the encoded equation are not restricted a priori to the original signature, which lacks the fresh list symbols, so the condition on the instantiated target is not given in advance. Levy and Veanes also record, at the end of Section 6, the consequence that unifiability of a single equation of the syntactic form in their Lemma 2 is undecidable; this is a consequence of the specialized reduction, not the assertion of their Lemma 2.

## Sources

- H. Ganzinger, F. Jacquemard and M. Veanes, "Rigid reachability", in *Advances in Computing Science (ASIAN 98)*, Lecture Notes in Computer Science 1538, Springer, 1998, pp. 4–21, doi:10.1007/3-540-49366-2_2; read in the authors' copy at <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/98ASIAN.pdf>, whose numbering is used here: Section 1 (the second-order consequence), Section 2 (second-order languages, substitutions and unifiers), Section 3 (Lemma 1, Theorem 1) and Section 4 (the language with eight first-order variables, equation (6), Lemma 5, Theorem 2 and the remark after it). A journal version, "Rigid reachability, the non-symmetric form of rigid E-unification", *International Journal of Foundations of Computer Science* 11:3–27, 2000, doi:10.1142/S012905410000003X, was not read here.
- J. Levy and M. Veanes, "On the undecidability of second-order unification", *Information and Computation* 159(1–2):125–150, 2000, doi:[10.1006/inco.2000.2877](https://doi.org/10.1006/inco.2000.2877); read in the authors' copy at <https://www.iiia.csic.es/~levy/papers/sou.pdf>, whose numbering is used here: the paragraph after Corollary 7 in Section 4, the end of Section 6, and items 3 and 11 of Section 7.
- D. M. Cerna and J. Parsert, "One is all you need: Associative Second-order Unification without First-order Variables", *Logical Methods in Computer Science* 22(2), paper 3, 2026, doi:10.46298/lmcs-22(2:3)2026; [journal PDF](https://lmcs.episciences.org/17994/pdf): Section 1, the list of undecidable fragments of second-order unification, and Theorem 4.12.
