# Satisfiability over products of ω with difference frames is in Σ¹₁

Whether a bimodal formula is $\{\langle\omega, <\rangle\} \times \mathcal C_{\mathrm{diff}}$-satisfiable, that is, true at some point of some model whose frame is the [product](../products-of-linear-orders-and-difference-frames.md) of the natural numbers $\langle\omega, <\rangle$ with a difference frame $\langle W, \neq\rangle$, is a decision problem in the [analytical class $\Sigma^1_1$](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md).

The page assumes that the propositional variables are $P_0, P_1, \dots$, and that bimodal formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula. The decision problem is the predicate on $\mathbb N$ that holds at $m$ exactly when $m$ codes a formula that is $\{\langle\omega, <\rangle\} \times \mathcal C_{\mathrm{diff}}$-satisfiable.

## Remarks

The source's claims beyond the statement above. Hampson and Kurucz give the upper bound of Theorem 3.1 in one sentence of its proof. They assert, without an argument, that a $\Sigma^1_1$ definition over $\omega$ captures whether a bimodal formula $\phi$ is $\langle\omega, <\rangle \times \mathcal C_{\mathrm{diff}}$-satisfiable, its first-order part using the order $<$ and one binary predicate symbol $\mathsf P^+$ per propositional variable $\mathsf P$ of $\phi$ (p. 12). The source fixes neither the propositional variables nor a coding of formulas; the page adds the assumption on the variables and the coding.

## Depends on

- [Products of linear orders and difference frames](../products-of-linear-orders-and-difference-frames.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Countability of a first-order language](../../../../model-theory/categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/card-le-aleph0-iff.md)
- [Downward Löwenheim–Skolem](../../../../model-theory/categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/exists-elementary-substructure-card-le-o.md)
- [Computability of pairing](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/computable-pair.md)
- [Computability of the first projection](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/computable-unpair-fst.md)
- [Computability of the second projection](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/computable-unpair-snd.md)

## Expansion

The first step concerns a model with possibly uncountable $W$ and a point $(n,w)$ satisfying the input formula. Find a countable subset $D \subseteq W$ (possibly finite) containing $w$ such that the formula still holds at $(n,w)$ in the model restricted to $\omega \times D$. A lead for the first step is the closure of a set of points under witnesses for the $\Diamond_1$-subformulas, which Hampson and Kurucz use for finite linear orders in the proof of their Claim 3.10 (p. 13).

For nonempty $W \subseteq \omega$, the second step is to show that a formula holds at a point of $\omega \times W$ exactly when there exists a binary oracle satisfying a condition arithmetical in $W$, the valuation and the oracle, uniformly in the point and the formula code.

## Sources

- C. Hampson and A. Kurucz, "Undecidable propositional bimodal logics and one-variable first-order linear temporal logics with counting", *ACM Transactions on Computational Logic* 16(3):1–36, 2015, doi:10.1145/2757285; read as arXiv:1407.1386v3, <https://arxiv.org/abs/1407.1386v3>, whose page numbers are used: Section 2.1, pp. 4–6, bimodal formulas, product frames, difference frames and $\mathcal C$-satisfiability; Section 3, p. 12, the upper bound in the proof of Theorem 3.1; p. 13, the proof of Claim 3.10.
