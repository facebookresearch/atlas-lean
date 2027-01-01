# ten Cate–Segoufin unary negation fragment

The unary negation fragment of first-order logic, which allows negation only of formulas with at most one free variable, has the finite model property and a 2EXPTIME-complete satisfiability problem, and its fixed-point extension remains decidable.

**Theorem (ten Cate and Segoufin, 2013).** The unary negation fragment $\mathrm{UNFO}$ consists of the first-order formulas over a relational vocabulary built from relational atoms and equalities by $\wedge$, $\vee$, existential quantification and negation applied only to formulas with at most one free variable. Satisfiability and finite satisfiability of $\mathrm{UNFO}$ coincide, so $\mathrm{UNFO}$ has the finite model property, and both are $\mathrm{2EXPTIME}$-complete; for bounded arity they remain $\mathrm{2EXPTIME}$-complete. The extension $\mathrm{UNFP}$ of $\mathrm{UNFO}$ with least and greatest monadic fixed points $[\mathrm{LFP}_{X, x}\, \varphi]\,(y)$ and $[\mathrm{GFP}_{X, x}\, \varphi]\,(y)$, where the set variable $X$ occurs only positively in $\varphi$ and $x$ is the only free first-order variable of $\varphi$, has decidable satisfiability, also $\mathrm{2EXPTIME}$-complete.

## Expansion

The proof introduces UN-bisimulations. These are relations $Z$ between the elements of two structures $M$ and $N$ such that, for every pair $(a, b) \in Z$ and every finite set $X$ of elements of $M$, some homomorphism from the substructure on $X$ to $N$ has its graph contained in $Z$ and maps $a$ to $b$ if $a \in X$, and likewise with the two structures exchanged. A nonempty UN-bisimulation preserves the truth of $\mathrm{UNFP}$ sentences, and it preserves $\mathrm{UNFP}$ formulas with one free first-order variable at each pair of related elements. Formulas with several free variables need not be preserved: over the empty vocabulary all pairs between a two-element structure and a one-element structure form a UN-bisimulation, and it relates two distinct elements to the same element, although $x = y$ is a $\mathrm{UNFO}$ formula. An unravelling argument then gives satisfiable formulas tree-like models of bounded tree-width, which may be infinite, and satisfiability reduces to emptiness of alternating tree automata on tree decompositions. The finite model property is obtained via a finite-model construction based on Rosati's finite controllability of conjunctive queries and an extension of Otto's construction of finite covers.

Key unstated prerequisites needed before this node is ready for formalization:

- UN-bisimulation and the tree-like model property of unary negation formulas, with tree decompositions of possibly infinite structures; the finite analogue is [tree-width at most $k$](../../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)
- Finite covers and finite controllability of conjunctive queries

## Depends on

None.

## Proof depends on

None.

## Sources

- B. ten Cate and L. Segoufin, "Unary negation", Logical Methods in Computer Science 9(3) (2013), Paper 25, [doi:10.2168/LMCS-9(3:25)2013](https://doi.org/10.2168/LMCS-9%283:25%292013) (main theorems; Definition 3.1 and Proposition 3.1 for UN-bisimulations, Theorems 3.3 and 3.4 for the finite and the tree-like model property).
