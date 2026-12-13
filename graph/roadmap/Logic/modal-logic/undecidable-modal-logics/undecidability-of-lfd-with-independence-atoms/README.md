# Undecidability of the logic of functional dependence with independence atoms

Adding the independence atoms $I_X y$ to the logic of functional dependence LFD gives a logic LFDI whose validity problem is undecidable, by a reduction from satisfiability for the three-variable fragment of many-sorted first-order logic. The reduction replaces each quantifier $\exists u$ over the variables $x$, $y$, $z$ by the existential dependence modality that keeps the other two variables fixed, and adds the formula $\mathsf{A}(I_x y \wedge I_{\{x, y\}} z)$, which forces the values of $x$, $y$, $z$ to form a full Cartesian product of their ranges.

- [The three-variable fragment of many-sorted first-order logic](three-variable-many-sorted-first-order-logic.md)
- [Translation of three-variable many-sorted formulas into LFD](translation-of-three-variable-formulas-into-lfd.md)
- [Global independence atoms force the values of three variables to form a full Cartesian product](independence-atoms-force-a-cartesian-product.md)
- [A three-variable many-sorted formula is satisfiable if and only if its translation is satisfiable with global independence](three-variable-satisfiability-reduces-to-lfdi.md)
- [Validity in the logic of functional dependence with independence atoms is undecidable](lfdi-validity-is-undecidable.md)

The same source proves that LFD itself is decidable (Theorem 4.11), and states that LFD becomes undecidable when it is extended with the Commutation axiom $\mathbb{E}_X\mathbb{E}_Y\varphi \to \mathbb{E}_Y\mathbb{E}_X\varphi$ (Fact 5.14) or with the Stepwise axiom $\mathbb{E}_{X \cap Y}\varphi \to \mathbb{E}_X\mathbb{E}_Y\varphi$ (Fact 5.16), where $\mathbb{E}_X$ is the dual of $\mathbb{D}_X$.

## Sources

A. Baltag and J. van Benthem, "A simple logic of functional dependence", *Journal of Philosophical Logic* 50(5):939–1005, 2021, [doi:10.1007/s10992-020-09588-z](https://doi.org/10.1007/s10992-020-09588-z); read in the publisher's open-access copy, with its page numbers: Section 6.3, pp. 981–982 (Definitions 6.7 and 6.8, and Theorem 6.10 with its proof), Section 5.3, pp. 974–976 (Facts 5.14–5.16), Section 4.3, p. 969 (Theorem 4.11), and Section 3.1, pp. 952–954 (Definitions 3.1 and 3.2, and the abbreviations).
