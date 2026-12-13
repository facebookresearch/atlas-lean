# A three-variable many-sorted formula is satisfiable if and only if its translation is satisfiable with global independence

Let $(V, \mathit{Pred}, \mathit{ar})$ be a vocabulary of the [logic of functional dependence](../logic-of-functional-dependence.md), let $x$, $y$, $z$ be distinct variables in $V$, let $\varphi$ be a [three-variable formula](three-variable-many-sorted-first-order-logic.md) over $(\mathit{Pred}, \mathit{ar})$, and let $\tau$ be the [translation into LFD](translation-of-three-variable-formulas-into-lfd.md). Write $\mathsf{A}\psi$ for $\mathbb{D}_\varnothing\psi$, the universal modality, and $I_x y$ and $I_{\{x, y\}} z$ for the independence atoms $I_{\{x\}}\{y\}$ and $I_{\{x, y\}}\{z\}$. Then $\varphi$ is satisfiable in a standard model if and only if the LFDI formula

$$
\tau(\varphi) \wedge \mathsf{A}(I_x y \wedge I_{\{x, y\}} z)
$$

is true at some admissible assignment of some dependence model.

## Remarks

The source states: "Now it is immediate that any three-variable first-order formula $\varphi$ is satisfiable iff the matching LFDI formula $\tau(\varphi) \wedge \mathsf{A}(I_x y \wedge I_{\{x,y\}} z)$ is satisfiable." (p. 982), in a proof that "uses the undecidability of the three-variable fragment of many-sorted first-order logic." (p. 982); of the analogous reduction for the Stepwise axiom it writes: "It follows that satisfiability of first-order formulas in the many-sorted three-variable fragment reduces to satisfiability of LFD formulas in the preceding Cartesian models." (p. 976). The page adds the many-sorted reading of the satisfiability of a "three-variable first-order formula" in the first quotation.

## Depends on

- [The three-variable fragment of many-sorted first-order logic](three-variable-many-sorted-first-order-logic.md)
- [Translation of three-variable many-sorted formulas into LFD](translation-of-three-variable-formulas-into-lfd.md)
- [Logic of functional dependence](../logic-of-functional-dependence.md)

## Proof depends on

- [Global independence atoms force the values of three variables to form a full Cartesian product](independence-atoms-force-a-cartesian-product.md)
- [Realize modal empty](../realize-modal-empty.md)

## Sources

- A. Baltag and J. van Benthem, "A simple logic of functional dependence", *Journal of Philosophical Logic* 50(5):939–1005, 2021, [doi:10.1007/s10992-020-09588-z](https://doi.org/10.1007/s10992-020-09588-z); read in the publisher's open-access copy, with its page numbers: Section 5.3, p. 976 (the proof of Fact 5.16), and Section 6.3, p. 982 (the proof of Theorem 6.10).
