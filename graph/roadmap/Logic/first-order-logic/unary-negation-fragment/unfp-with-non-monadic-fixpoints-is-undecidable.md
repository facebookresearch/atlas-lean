# Satisfiability for UNFP with non-monadic fixpoints is undecidable

Unary negation fixpoint logic allows least fixpoints of unary predicates only; allowing least fixpoint operators of higher arity makes both satisfiability and finite satisfiability undecidable.

**Theorem (ten Cate and Segoufin).** Let $\mathcal L$ be the extension of [unary negation fixpoint logic](unary-negation-fragment-and-fixpoint-logic.md) UNFP with non-monadic least fixpoint operators $[\mathrm{LFP}_{X, \bar x}\, \varphi](\bar y)$, in which $X$ is a relation variable of arity $|\bar x|$ that occurs only positively in $\varphi$ and $\varphi$ has no free first-order variable outside $\bar x$, as defined on the linked page. A sentence of $\mathcal L$ over a relational vocabulary $\sigma$, a formula over $\sigma$ with no free first-order variable and no free relation variable, is *satisfiable* when some $\sigma$-structure is a model of it, and *finitely satisfiable* when some finite $\sigma$-structure is a model of it. Then the set of satisfiable sentences of $\mathcal L$ is not decidable, and the set of finitely satisfiable sentences of $\mathcal L$ is not decidable.

The page assumes that the first-order variables are $x_0, x_1, \dots$, that the relation symbols of every vocabulary and the relation variables of the fixpoint operators are taken from fixed sets containing infinitely many symbols of each arity, and that sentences are coded by natural numbers through a coding computable in both directions: the code of a sentence is computable from the sentence, and from a number one can compute whether it codes a sentence and, if it does, the sentence. A set of sentences is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states: "**Theorem 7.2.** The extension of UNFP with non-monadic fixed point operators is undecidable for satisfiability on arbitrary structures and on finite structures." (p. 44). It defines UNFP with unary fixpoint predicates only, by the construction $[\mathrm{LFP}_{X,x}\, \phi(X, \overline{X}, x)](y)$ "where $X$ occurs only positively in $\phi$. An analogous greatest fixed point operator is definable by dualization. Note that no first-order parameters (i.e., free variables in the body of $\phi$ other than $x$) are permitted." (p. 4), and gives no separate definition of the extension with non-monadic fixed point operators; the page takes it from the linked page. The source works over relational vocabularies: "We consider relational structures. A relational schema is a finite set of relation symbols fixing an arity to each relation." (p. 3).

The source fixes no set of variables, supply of symbols or coding of sentences; the page adds the variables $x_0, x_1, \dots$, the supplies of symbols and the coding above.

The source's claims beyond the statement above. For UNFP itself: "the satisfiability problem is 2ExpTime-complete, both for UNFO and for UNFP, both on arbitrary and finite structures." (p. 2). Of the restriction to monadic fixpoints: "Indeed, this question naturally arises since it is known that the guarded fragment of first-order logic is decidable even when extended with (guarded) fixed point operators of arbitrary arity. However, adding non-monadic fixpoint operators to our setting make the logic undecidable." (p. 44).

## Depends on

- [Unary negation fragment and unary negation fixpoint logic](unary-negation-fragment-and-fixpoint-logic.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Containment of constant-free Datalog queries is undecidable on finite and on arbitrary structures](containment-of-constant-free-datalog-queries-is-undecidable.md)
- [Constant-free Datalog queries are definable by negation-free formulas with non-monadic fixpoints](datalog-queries-as-negation-free-fixpoint-formulas.md)
- [Containment of Datalog queries as unsatisfiability of a sentence with non-monadic fixpoints](datalog-containment-as-unsatisfiability.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Sources

- B. ten Cate and L. Segoufin, "Unary negation", *Logical Methods in Computer Science* 9(3), paper 25, 2013, pp. 1–46, doi:[10.2168/LMCS-9(3:25)2013](https://doi.org/10.2168/LMCS-9(3:25)2013); read in [arXiv:1309.2069v2](https://arxiv.org/abs/1309.2069v2), whose header carries the journal's volume, page range and publication date and whose page numbers are used: Section 1, p. 2 (complexity of UNFO and UNFP), Section 2, pp. 3–4 (relational structures and UNFP), and Section 7.3, Theorem 7.2 and its proof, p. 44.
