# Two-variable guarded fragment

Fix a relational signature of unary and binary predicate symbols, with equality and without constants or function symbols. The **two-variable guarded fragment** $\mathrm{GF}^2$ is the least class of formulas generated as follows. Only the variable names $x,y$ occur, free or bound; either name may be reused in a nested scope.

- Every atomic formula is in $\mathrm{GF}^2$.
- The class is closed under the Boolean connectives $\neg,\lor,\land,\to$.
- Let $\varphi$ be in $\mathrm{GF}^2$, let $G$ be an atom containing every free variable of $\varphi$, and choose $u\in\{x,y\}$ occurring in $G$. Then both of the following are in $\mathrm{GF}^2$:

    $$
    \forall u\,(G\to\varphi), \qquad \exists u\,(G\land\varphi).
    $$

The guard condition concerns the free variables of $\varphi$ **before** binding $u$. In each new formula the quantifier binds $u$ in both $G$ and $\varphi$. An equality atom can serve as a guard. This is the singleton-quantifier presentation of the [guarded fragment](guarded-fragment.md) with two variable names, without counting quantifiers.

## Depends on

- [Guarded fragment of first-order logic](guarded-fragment.md)
- [Two-variable logic and its counting extension](../two-variable-logic-and-its-extensions/two-variable-logic-and-its-counting-extension.md), for the two-variable language without its counting extension.

## Proof depends on

None. This is a definition.

## Extensions used in related theorems

An extension may designate some binary symbols as **special** and prescribe a class of interpretations for each, for example transitive relations or equivalence relations. A sentence is satisfiable in that extension if it has a model in which every special symbol has its prescribed interpretation. Finite satisfiability requires such a model with a finite domain.

This semantic requirement does not by itself limit where the symbols may occur in a formula. In a variant **with special guards**, the distinguished symbols may occur only in guard positions. For instances of these conventions, see the pages on [two transitive relations](gf2-with-two-transitive-relations-is.md) and [three linear orders](gf2-with-three-linear-orders-as-guards-is-undecidable.md). The latter prescribes linear orders as the interpretations of its three distinguished symbols.

## Sources

- E. Kieroński and L. Tendera, “Finite satisfiability of the two-variable guarded fragment with transitive guards and related variants,” *ACM Transactions on Computational Logic* 19(2), Article 8, 2018, [doi:10.1145/3174805](https://doi.org/10.1145/3174805). See [the authors’ version](https://arxiv.org/abs/1611.03267v3), §2, p. 5, for the singleton-quantifier formation rules, §2.1 for special structures, satisfiability and special guards, and §1, Table I and its discussion for linear-order variants.
