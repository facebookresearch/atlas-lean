# Satisfiability of first-order LTL over action traces is undecidable

The first-order extension of LTL used for runtime monitoring, in which quantifiers range over the arguments of actions observed at the current position, has an undecidable satisfiability problem.

**Theorem (Bauer, Küster and Vegliach).** Fix a sorted signature $\Gamma$ with finitely many sorts, constants and function symbols, *interpreted operators* $r$ (relations with a fixed computable interpretation) and *uninterpreted operators* $p$ (whose extensions are given by the trace). A first-order structure $\mathcal A$ interprets each sort by a nonempty finite or countable set and the constants, functions and interpreted operators by computable functions and relations; an *action* is a pair $(p, \mathbf d)$ of an uninterpreted operator and a tuple of domain values, and a trace $w = w_0 w_1 \cdots$ is a finite or infinite sequence of finite sets of actions. Formulas of $\mathrm{LTL}^{\mathrm{FO}}$ are

$$
\varphi ::= p(t_1, \ldots, t_n) \mid r(t_1, \ldots, t_n) \mid \neg\varphi \mid \varphi \wedge \varphi \mid \mathsf X\varphi \mid \varphi\,\mathsf U\,\varphi \mid \forall(x_1, \ldots, x_n) : p.\,\varphi,
$$

where $p(t_1, \ldots, t_n)$ holds at position $i$ if $(p, \mathbf d) \in w_i$ for the values $\mathbf d$ of the terms, $\mathsf X$ and $\mathsf U$ are as in LTL on $w$, and $\forall(x_1, \ldots, x_n) : p.\,\varphi$ holds at $i$ if $\varphi$ holds for every action $(p, d_1, \ldots, d_n) \in w_i$ with $x_j$ bound to $d_j$. Following the source, a *first-order temporal structure* $(\mathbf A, w)$ consists of a trace $w$ and a sequence $\mathbf A = \mathcal A_0 \mathcal A_1 \cdots$ of such structures, one for each position, with a common domain and common interpretations of the sorts, constants and function symbols; the interpreted operators may change from position to position, and $r(t_1, \ldots, t_n)$ is evaluated at position $i$ in $\mathcal A_i$. A sentence $\psi$ is satisfiable if $(\mathbf A, w) \models \psi$, at position $0$, for some first-order temporal structure with nonempty trace $w$. Satisfiability of $\mathrm{LTL}^{\mathrm{FO}}$ is undecidable (Theorem 2 of the source).

The source nevertheless gives a sound monitoring procedure for $\mathrm{LTL}^{\mathrm{FO}}$ based on spawning automata, and shows that the prefix problem for $\mathrm{LTL}^{\mathrm{FO}}$, whether every extension of a given finite trace satisfies (or violates) a sentence, is undecidable as well (Theorem 5).

## Depends on

- [Formulas of linear temporal logic](../linear-temporal-logic/formula.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Satisfiability of relational calculus queries is undecidable](../../../ComputerScience/databases/query-language-expressiveness/satisfiability-of-relational-calculus-queries-is-undecidable.md)
- [Finite satisfiability of first-order logic reduces to satisfiability of first-order LTL](first-order-finite-satisfiability-reduces-to-ltl-fo.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- A. Bauer, J.-C. Küster and G. Vegliach, "From Propositional to First-Order Monitoring", in *Runtime Verification (RV 2013)*, Lecture Notes in Computer Science 8174, Springer, 2013, pp. 59–75, <https://doi.org/10.1007/978-3-642-40787-1_4>; numbers from arXiv:1303.3645v1, <https://arxiv.org/abs/1303.3645v1>: Section 3 (syntax and semantics of $\mathrm{LTL}^{\mathrm{FO}}$), Section 4 (Lemma 1, Theorems 2 and 5) and the abstract. Theorem 2 follows from Lemma 1 and Trakhtenbrot's theorem, for which the source cites L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, §9 (its reference [16]).
