# Satisfiability and validity of ε-logic over finite models are Σ⁰₁- and Π⁰₁-complete

In ε-logic, first-order logic read over models with a probability measure in which ∀x means "for a set of x of measure at least 1 − ε", satisfiability in finite models and validity over finite models are as hard as in ordinary first-order logic for rational ε strictly between 0 and 1.

**ε-logic.** Fix $\epsilon\in[0,1]$ and a countable first-order language $\mathcal L$, possibly with equality. Formulas have the usual first-order syntax and are evaluated in pairs $(\mathcal M,\mathcal D)$ of an $\mathcal L$-structure and a probability measure on its domain by [$\epsilon$E-truth](epsilon-truth.md): atomic formulas, $\wedge$, $\vee$ and $\exists$ are interpreted classically, $\forall x\,\phi(x)$ holds when the set of $a$ satisfying $\phi(a)$ has measure at least $1-\epsilon$, and negation is pushed inward. The pairs subject to the measurability conditions of the source are the [$\epsilon$-models](epsilon-model.md); [finite $\epsilon$-satisfiability](finite-epsilon-satisfiability.md), [finite $\epsilon$-validity](finite-epsilon-validity.md) and [countable $\epsilon$-validity](countable-epsilon-validity.md) quantify over the $\epsilon$-models with finite and with countable domains. For $\epsilon=0$ the universal quantifier means "for almost all $x$".

**Theorem (Yang).**

1. Let $\mathcal L$ have infinitely many unary and at least three binary predicate symbols. For every rational $\epsilon\in(0,1)$, finite $\epsilon$-satisfiability of $\mathcal L$-sentences is $\Sigma^0_1$-complete (Theorem 3.4.4 and Corollary 3.4.9).
2. Let $\mathcal L$ have infinitely many unary and at least one binary predicate symbol. For every rational $\epsilon\in(0,1)$, finite $\epsilon$-validity is $\Pi^0_1$-complete (Theorem 3.5.9).
3. In any language with at least one binary relation symbol, finite $0$-validity is $\Pi^0_1$-complete (Corollary 3.5.3), and countable $0$-validity is $\Sigma^0_1$-complete (Corollary 3.5.4).
4. Under the assumptions of part 2, countable $\epsilon$-validity is $\Sigma^0_1$-hard for rational $\epsilon\in(0,1)$ (Corollary 3.5.10).

So Trakhtenbrot's theorem carries over to $\epsilon$-logic for $\epsilon>0$; by contrast, finite $0$-satisfiability is decidable, and all these problems are decidable for monadic relational languages. Without the restriction to finite models, Kuyper and Terwijn showed that general $\epsilon$-satisfiability is $\Sigma^1_1$-complete for rational $\epsilon\in(0,1)$.

## Depends on

- [ε-truth in a structure with a probability measure](epsilon-truth.md)
- [ε-models](epsilon-model.md)
- [Finite ε-satisfiability](finite-epsilon-satisfiability.md)
- [Finite ε-validity](finite-epsilon-validity.md)
- [Countable ε-validity](countable-epsilon-validity.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [The arithmetical class $\Sigma_n$](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [The arithmetical class $\Pi_n$](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [Validity in 0-logic over finite models is finite classical validity](finite-zero-validity-is-finite-classical-validity.md)
- [Validity in 0-logic over countable models is classical validity](countable-zero-validity-is-classical-validity.md)
- [Re logical Validity Codes](../../model-theory/undecidable-theories/re-logical-validity-codes.md)
- [Halting is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Every recognizable predicate many-one reduces to the halting set](../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)
- [Validity of first-order sentences is undecidable](../../../TheoryOfComputation/undecidable-problems/church-s-theorem/validity-of-first-order-sentences-is-undecidable.md)
- [Satisfiability of relational calculus queries is undecidable](../../../ComputerScience/databases/query-language-expressiveness/satisfiability-of-relational-calculus-queries-is-undecidable.md)
- [Finite εE-invalidity is finite εF-satisfiability of the negation](finite-epsilon-validity-satisfiability-duality.md)

## Expansion


The sources settle Theorem 3.5.1, stated on [validity in 0-logic over finite models](finite-zero-validity-is-finite-classical-validity.md) and [validity in 0-logic over countable models](countable-zero-validity-is-classical-validity.md). Part 3 follows from these two pages together with two classical results in their many-one forms, which a good expansion adds as pages first: Trakhtenbrot's theorem, that finite validity of sentences in a language with a binary relation symbol is $\Pi^0_1$-complete (the source cites Libkin, *Elements of Finite Model Theory*, p. 166), and the $\Sigma^0_1$-completeness of validity in such a language (the source cites Turing). [Satisfiability of relational calculus queries is undecidable](../../../ComputerScience/databases/query-language-expressiveness/satisfiability-of-relational-calculus-queries-is-undecidable.md) states the first in its database form and as undecidability only; [three-variable logic with one binary relation](../undecidable-fragments-of-first-order-logic/calculus-of-relations/three-variable-logic-with-one-binary-relation.md), itself still to expand, states the undecidability of finite validity over one binary relation symbol. Of the second, [Re logical Validity Codes](../../model-theory/undecidable-theories/re-logical-validity-codes.md) states the membership half for a finite language, and [validity of first-order sentences is undecidable](../../../TheoryOfComputation/undecidable-problems/church-s-theorem/validity-of-first-order-sentences-is-undecidable.md) states undecidability for the language of arithmetic; a good expansion adds the $\Sigma^0_1$-hardness of validity for a language with a binary relation symbol. Corollaries 3.5.3 and 3.5.4 then become pages.

Parts 1, 2 and 4 are not settled by the copy read. In the hardness proof of Theorem 3.4.4, the successor shorthand $t'\succ t$ is used in antecedents, where its universal quantifiers become existential ones that an element of measure $0$ can witness, so the transition clauses can be made vacuous; the frame clause 6(b)iv leaves the cell the head moves to unconstrained; and the encoding uses five binary relation symbols, two constants and true equality, while the theorem claims three binary symbols and the reduction it applies (Lemma 3.4.3) is stated for languages without function symbols or equality. The membership half of parts 1 and 2 (Theorem 3.4.6) rests on Lemma 3.4.8, whose claim that the measure of a finite $\epsilon$-model can be made rational and positive at every point without changing which sentences hold fails at $\epsilon = 1/2$ for a model with two points of measure $1/2$ and one of measure $0$. The hardness halves of parts 2 and 4 rest on Kuyper's inter-reduction for validity (Proposition 3.5.5), which the source extends to finite and countable models in one paragraph, and part 2 applies it with Corollary 3.5.3 to languages without equality. Leads: the published version of the source; R. Kuyper, "Computational hardness of validity in probability logic", *Logical Foundations of Computer Science*, LNCS 7734, pp. 252–265, 2013; R. Kuyper and S. A. Terwijn, "Model theory of measure spaces and probability logic", *The Review of Symbolic Logic* 6, pp. 367–393, 2013.

By [finite εE/εF duality](finite-epsilon-validity-satisfiability-duality.md), the $\Pi^0_1$ upper bound in part 2 follows if finite $\epsilon$F-satisfiability is recognizable: apply the recognizer to the syntactic negation of the input sentence.

## Sources

- G. Yang, "Computability of validity and satisfiability in probability logics over finite and countable models", *Journal of Applied Non-Classical Logics* 25(4), pp. 324–372, 2015, doi:[10.1080/11663081.2016.1139967](https://doi.org/10.1080/11663081.2016.1139967); read in arXiv:1410.3059v2 ([arXiv](https://arxiv.org/abs/1410.3059v2)), titled "Computabilities of validity and satisfiability in probability logics over finite and countable models", whose numbering is used: Definitions 2.1.1 to 2.1.6 (ε-truth, ε-logic, ε-models, ε-validity and ε-satisfiability) and Definitions 2.3.1 and 2.3.5 (finite and countable models, satisfiability and validity), Theorem 3.4.4, Corollary 3.4.9, Corollaries 3.5.3 and 3.5.4, Theorem 3.5.9 and Corollary 3.5.10, and the summary tables of the introduction.
