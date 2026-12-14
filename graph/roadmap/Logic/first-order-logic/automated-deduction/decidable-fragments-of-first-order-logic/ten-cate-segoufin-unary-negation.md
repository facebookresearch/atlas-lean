# ten Cate–Segoufin unary negation fragment

The unary negation fragment of first-order logic, which allows negation only of formulas with at most one free variable, has the finite model property and a 2EXPTIME-complete satisfiability problem, and its fixed-point extension remains decidable.

**Theorem (ten Cate and Segoufin, 2013).** The unary negation fragment $\mathrm{UNFO}$ consists of the first-order formulas over a relational vocabulary built from relational atoms and equalities by $\wedge$, $\vee$, existential quantification and negation applied only to formulas with at most one free variable. Satisfiability and finite satisfiability of $\mathrm{UNFO}$ coincide, so $\mathrm{UNFO}$ has the finite model property, and both are $\mathrm{2EXPTIME}$-complete; for bounded arity they remain $\mathrm{2EXPTIME}$-complete. The extension $\mathrm{UNFP}$ of $\mathrm{UNFO}$ with least and greatest monadic fixed points of positive formulas has decidable satisfiability, also $\mathrm{2EXPTIME}$-complete.

## Expansion

The proof introduces UN-bisimulation, under which $\mathrm{UNFO}$ formulas are invariant, showing that satisfiable formulas have tree-like models of bounded tree-width, and reduces satisfiability to emptiness of alternating tree automata on tree decompositions. The finite model property is obtained via a finite-model construction based on Rosati's finite controllability of conjunctive queries and an extension of Otto's construction of finite covers.

Key unstated prerequisites needed before this node is ready for formalization:

- UN-bisimulation and the tree-like model property of unary negation formulas
- Finite covers and finite controllability of conjunctive queries

## Depends on

None.

## Proof depends on

- [Tree-width at most $k$](../../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)

## Sources

- B. ten Cate and L. Segoufin, "Unary negation", Logical Methods in Computer Science 9(3) (2013), Paper 25, [doi:10.2168/LMCS-9(3:25)2013](https://doi.org/10.2168/LMCS-9%283:25%292013) (main theorems).
