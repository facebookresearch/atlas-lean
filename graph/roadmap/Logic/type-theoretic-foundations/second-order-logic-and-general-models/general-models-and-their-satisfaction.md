# General models of second-order logic and their satisfaction

Let $L$ be a vocabulary. A *general model* is a pair $(\mathfrak M, \mathcal G)$ of an $L$-structure $\mathfrak M$ with domain $M$ and a set $\mathcal G$ of subsets, relations of any arity and functions of any arity on $M$; for monadic second-order logic, $\mathcal G$ consists of unary relations only. Satisfaction $(\mathfrak M, \mathcal G) \models_s \varphi$ of a [second-order formula](second-order-formulas.md) under an assignment $s$ is defined by induction on $\varphi$ exactly as in the [full semantics](full-semantics-of-second-order-logic.md), except that the second-order quantifiers range over $\mathcal G$:

- $(\mathfrak M, \mathcal G) \models_s \exists X\,\varphi$ if and only if $(\mathfrak M, \mathcal G) \models_{s(P/X)} \varphi$ for some $P \in \mathcal G$ of the arity of $X$;
- $(\mathfrak M, \mathcal G) \models_s \exists F\,\varphi$ if and only if $(\mathfrak M, \mathcal G) \models_{s(f/F)} \varphi$ for some $f \in \mathcal G$ of the arity of $F$;

and dually for the universal quantifiers.

## Depends on

- [Formulas of second-order logic](second-order-formulas.md)
- [Full semantics of second-order logic](full-semantics-of-second-order-logic.md)

## Remarks

If $\mathcal G^\ast$ is the set of all relations and functions on $M$, satisfaction in the general model $(\mathfrak M, \mathcal G^\ast)$ coincides with satisfaction in $\mathfrak M$ under the full semantics; such general models are called *full* and are identified with $\mathfrak M$. At the other extreme, $\mathcal G = \emptyset$ gives back first-order logic (Väänänen, §9.1, the paragraph after Definition 12).

## Sources

- J. Väänänen, *Second-order and Higher-order Logic*, Stanford Encyclopedia of Philosophy, substantive revision 31 August 2024, <https://plato.stanford.edu/entries/logic-higher-order/>, §9.1 "General models and Henkin models": Definition 12 (general model) and the satisfaction clauses after it.
