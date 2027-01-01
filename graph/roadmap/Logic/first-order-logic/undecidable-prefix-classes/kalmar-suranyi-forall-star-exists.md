# The Kalmár–Surányi class with prefix ∀*∃ is undecidable

**Theorem (Kalmár and Surányi).** Satisfiability over nonempty structures is undecidable for the
[prefix-vocabulary class](prefix-vocabulary-classes.md) $[\forall^*\exists, (0, 1), (0)]$.
Its sentences have the form

$$
\forall x_1\cdots\forall x_n\,\exists y\,\varphi, \qquad n\geq 0,
$$

where $n$ is an integer (the universal block is empty when $n=0$) and $\varphi$ is a
quantifier-free Boolean combination of atoms $R(u,v)$ with $u,v$ among $x_1,\ldots,x_n,y$.
The variables in an atom may coincide. The only predicate symbol is the binary symbol $R$;
there is no equality, constant or function symbol.

Use variables $v_0,v_1,\ldots$ and number all prenex sentences in this vocabulary, with unrestricted
prefix, by a bijection with the natural numbers computable in both directions. No
[multi-stack machine](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
halts on every natural number and accepts the code of each sentence in the class exactly
when that sentence is satisfiable. Answers outside the class are unrestricted. The machine
model and numbering are conventions of this page.

## Depends on

- [Prefix-vocabulary classes](prefix-vocabulary-classes.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The prefix class ∀∃∀ with one binary relation is undecidable](the-prefix-class-forall-exists-forall-is.md)
- [Prefix decomposition and coded satisfiability](prefix-vocabulary-class-characterization.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The missing prerequisite is a computable reduction of satisfiability from
[Kahr's class](the-prefix-class-forall-exists-forall-is.md) $[\forall\exists\forall,(\omega,1),(0)]$,
which allows arbitrarily many unary predicates, to the class above. It must take each
[structural code](prefix-vocabulary-class-characterization.md) of a Kahr sentence to the code,
in the numbering above, of a sentence satisfiable exactly when the input is.

An expansion should cover the single-predicate class of conjunctions of a $\forall\exists$
sentence and a universal sentence (Theorem 3.1.23) and the corresponding prenex class
(Corollary 3.1.24).

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:10.1007/978-3-642-59207-2, read in the authors' copy on 24 December 2026: Definition 1.3.1, p. 8; Table 1.1, case (3), p. 10; Theorem 3.0.1, p. 85; Section 3.1, p. 87; Theorem 3.1.23 and its proof, pp. 112–115, and Corollary 3.1.24, p. 113.
