# The elementary theory of Young's lattice is undecidable

The first-order theory of Young's lattice, as an ordered set, is undecidable; with the constant [1]+[1] added, already its Σ₄ part is undecidable.

Let $\mathcal P$ be the set of all integer partitions, including the empty partition, ordered by containment of their Young diagrams as on the page for [Young's lattice](young-s-lattice.md); this is Wires's notation (Section 2 of the source).

**Theorem (Wires).** The elementary (first-order) theory of [Young's lattice](young-s-lattice.md) $\mathbf Y = \langle \mathcal P, \le \rangle$ in the language of the order relation is undecidable (Theorem 3.16 of the source).

The proof goes through a sharper result: with $\mathbf Y^\ast = \langle \mathcal P, \le, [1] + [1] \rangle$, Young's lattice with a constant for the partition $(1, 1)$, the set of $\Sigma_4$ sentences true in $\mathbf Y^\ast$ is undecidable (Theorem 3.15).

Theorem 3.16 also states that this theory is "inherently non-finitely axiomatizable", a property the source derives from results of Tarski, Mostowski and Robinson on interpretations of arithmetic without defining it; that clause is left out of the statement above. Here a $\Sigma_n$ sentence is one equivalent to a prenex sentence with $n$ alternating blocks of quantifiers beginning with an existential block. The constant is needed to break the symmetry of conjugation, since $[2]^\partial = [1] + [1]$. The same paper shows that $\mathbf Y^\ast$ has the maximal definability property: its definable relations are exactly the arithmetically definable ones under a suitable coding of partitions by natural numbers (Theorem 4.4). It conjectures that the $\Sigma_1$ theory of $\mathbf Y$ is NP-complete (Conjecture 5.1) and that the $\Sigma_1$ theory with constants for all partitions is undecidable (Conjecture 5.3).

## Depends on

- [Young's lattice](young-s-lattice.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)
- [Prenex form](../../../Logic/first-order-logic/automated-deduction/is-prenex.md)
- [Deciding membership in a set of sentences](../../../Logic/model-theory/undecidable-theories/decides-sentence-set.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Composing a code with a constant code ignores the input](../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/eval-comp-const.md)
- [The halting set is recognizable](../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/re-pred-halting-set.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Prenex transformation preserves equivalence](../../../Logic/first-order-logic/automated-deduction/prenex-transformation-preserves-equivalence.md)
- [Mapping reductions are computed by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Halting is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

Write $[a]=(a)$ for a single row of positive length $a$, and take $\mathbb N=\{0,1,\ldots\}$. An expansion should include the following results:

1. **Arithmetic on rows.** Give two ternary $\Pi_3$ formulas in the language of $\mathbf Y^\ast$ (quantifier blocks $\forall\exists\forall$ followed by a quantifier-free matrix). On triples $([a],[b],[d])$ of nonempty rows they should define $a+b=d$ and $ab=d$, respectively.
2. **Diophantine equations.** Given such formulas, for each $k\ge 0$ and each fixed polynomial $P\in\mathbb Z[X,T_1,\ldots,T_k]$, give a computable map from $n\in\mathbb N$ to a prenex $\Sigma_4$ sentence $\sigma_n$ satisfying

    $$
    \mathbf Y^\ast\models\sigma_n \quad\Longleftrightarrow\quad \exists (t_1,\ldots,t_k)\in\mathbb N^k,\quad P(n,t_1,\ldots,t_k)=0.
    $$

3. **Removing the constant.** Give a computable translation of each sentence $\varphi$ in the language with the constant for $(1,1)$ to a sentence $\varphi^\circ$ in the order language such that $\mathbf Y^\ast\models\varphi$ if and only if $\mathbf Y\models\varphi^\circ$.

## Sources

- Alexander Wires, "Complexity in Young's lattice", *Annals of Pure and Applied Logic* 173(4), 2022, article 103075, doi:[10.1016/j.apal.2021.103075](https://doi.org/10.1016/j.apal.2021.103075); read as arXiv:1907.13360v1, <https://arxiv.org/abs/1907.13360v1>, whose numbering is used: Section 2 (prenex classes $\Sigma_n$), Theorem 3.15 and Theorem 3.16 in Section 3 ("Arithmetic"), Theorem 4.4 in Section 4, and Conjectures 5.1 and 5.3 in Section 5.
