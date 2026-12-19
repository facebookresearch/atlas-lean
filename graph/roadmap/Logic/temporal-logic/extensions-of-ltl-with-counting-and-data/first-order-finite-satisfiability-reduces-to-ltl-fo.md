# Finite satisfiability of first-order logic reduces to satisfiability of first-order LTL

Every first-order sentence can be turned into a sentence of the first-order extension of LTL over action traces that is satisfiable exactly when the original sentence has a finite model.

**Setting (Bauer, Küster and Vegliach).** Fix a sorted signature $\Gamma$ with finitely many sorts, constants and function symbols, *interpreted operators* $r$ (relations with a fixed computable interpretation) and *uninterpreted operators* $p$ (whose extensions are given by the trace). A first-order structure $\mathcal A$ interprets each sort by a nonempty finite or countable set and the constants, functions and interpreted operators by computable functions and relations; an *action* is a pair $(p, \mathbf d)$ of an uninterpreted operator and a tuple of domain values, and a trace $w = w_0 w_1 \cdots$ is a finite or infinite sequence of finite sets of actions. Formulas of $\mathrm{LTL}^{\mathrm{FO}}$ are

$$
\varphi ::= p(t_1, \ldots, t_n) \mid r(t_1, \ldots, t_n) \mid \neg\varphi \mid \varphi \wedge \varphi \mid \mathsf X\varphi \mid \varphi\,\mathsf U\,\varphi \mid \forall(x_1, \ldots, x_n) : p.\,\varphi,
$$

where $p(t_1, \ldots, t_n)$ holds at position $i$ if $(p, \mathbf d) \in w_i$ for the values $\mathbf d$ of the terms, $\mathsf X$ and $\mathsf U$ are as in LTL on $w$, and $\forall(x_1, \ldots, x_n) : p.\,\varphi$ holds at $i$ if $\varphi$ holds for every action $(p, d_1, \ldots, d_n) \in w_i$ with $x_j$ bound to $d_j$. Following the source, a *first-order temporal structure* $(\mathbf A, w)$ consists of a trace $w$ and a sequence $\mathbf A = \mathcal A_0 \mathcal A_1 \cdots$ of such structures, one for each position, with a common domain and common interpretations of the sorts, constants and function symbols; the interpreted operators may change from position to position, and $r(t_1, \ldots, t_n)$ is evaluated at position $i$ in $\mathcal A_i$. A sentence $\psi$ is satisfiable if $(\mathbf A, w) \models \psi$, at position $0$, for some first-order temporal structure with nonempty trace $w$.

**Lemma (Bauer, Küster and Vegliach).** For every first-order sentence $\varphi$ one can construct a sentence $\psi$ of $\mathrm{LTL}^{\mathrm{FO}}$ such that $\varphi$ has a finite model if and only if $\psi$ is satisfiable.

## Depends on

- [Formulas of linear temporal logic](../linear-temporal-logic/formula.md)

## Proof depends on

None.

## Proof sketch

A fresh unary uninterpreted operator $d$ marks the finite domain: every quantifier of $\varphi$ is relativized to $d$, and conjuncts state that the constants and the values of the functions on $d$ lie in $d$, that every tuple of a predicate consists of elements of $d$, and that $d$ is nonempty. A model of $\psi$ gives a finite model of $\varphi$ on the elements of $d$ at position $0$; conversely, a finite model gives a trace with a single position whose actions list the tuples of each predicate and the elements of $d$.

## Sources

- A. Bauer, J.-C. Küster and G. Vegliach, "From Propositional to First-Order Monitoring", in *Runtime Verification (RV 2013)*, Lecture Notes in Computer Science 8174, Springer, 2013, pp. 59–75, <https://doi.org/10.1007/978-3-642-40787-1_4>; numbers from arXiv:1303.3645v1, <https://arxiv.org/abs/1303.3645v1>: Section 3 (syntax and semantics of $\mathrm{LTL}^{\mathrm{FO}}$), Section 4 (Lemma 1) and the proof of Lemma 1 in the appendix.
