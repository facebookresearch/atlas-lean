# The four-variable square-closure query

Let $v$, $h$, and $\bar v$ be distinct role names. The bar in $\bar v$ is part of its name; it does not denote relational complement. For four distinct variable symbols $x,y,x',y'$, define the Boolean conjunctive query

$$
Q=\exists x\,\exists y\,\exists x'\,\exists y'\;\bigl(v(x,y)\land h(x,x')\land h(y,y')\land\bar v(x',y')\bigr).
$$

The quantified variables may be assigned the same domain element.

## Depends on

- [Conjunctive Query](description-logics-with-cardinality-constraints/conjunctive-query.md)

## Proof depends on

None.

## Sources

- Franz Baader, Bartosz Bednarczyk and Sebastian Rudolph, "Satisfiability and query answering in description logics with global and local cardinality constraints", ECAI 2020, IOS Press, 2020, doi:10.3233/FAIA200146; arXiv:2002.06072v1, Section 6, equation (5), p. 23.
