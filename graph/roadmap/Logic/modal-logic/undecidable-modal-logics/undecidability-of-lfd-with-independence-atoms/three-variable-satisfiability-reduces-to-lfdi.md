# A three-variable many-sorted formula is satisfiable if and only if its translation is satisfiable with global independence

Let $(V, \mathit{Pred}, \mathit{ar})$ be a vocabulary of the [logic of functional dependence](../logic-of-functional-dependence.md), let $x$, $y$, $z$ be distinct variables in $V$, let $\varphi$ be a [three-variable formula](three-variable-many-sorted-first-order-logic.md) over $(\mathit{Pred}, \mathit{ar})$, and let $\tau$ be the [translation into LFD](translation-of-three-variable-formulas-into-lfd.md). Write $\mathsf{A}\psi$ for $\mathbb{D}_\varnothing\psi$, the universal modality, and $I_x y$ and $I_{\{x, y\}} z$ for the independence atoms $I_{\{x\}}\{y\}$ and $I_{\{x, y\}}\{z\}$. Then $\varphi$ is satisfiable in a standard model if and only if the LFDI formula

$$
\tau(\varphi) \wedge \mathsf{A}(I_x y \wedge I_{\{x, y\}} z)
$$

is true at some admissible assignment of some dependence model.

## Remarks

The source's claims beyond the statement above. The source calls the equivalence immediate once the Cartesian product is forced, and states it for three-variable first-order formulas without saying in which sense they are satisfiable (Section 6.3, p. 982); its proof starts from the undecidability of the many-sorted three-variable fragment (p. 982), and it states the analogous reduction for the Stepwise axiom, from the many-sorted fragment to the Cartesian dependence models of Fact 5.15 (Section 5.3, p. 976). The page reads the satisfiability of $\varphi$ in the many-sorted sense.

## Depends on

- [The three-variable fragment of many-sorted first-order logic](three-variable-many-sorted-first-order-logic.md)
- [Translation of three-variable many-sorted formulas into LFD](translation-of-three-variable-formulas-into-lfd.md)
- [Logic of functional dependence](../logic-of-functional-dependence.md)

## Proof depends on

- [Global independence atoms force the values of three variables to form a full Cartesian product](independence-atoms-force-a-cartesian-product.md)
- [Realize modal empty](../realize-modal-empty.md)

## Sources

- A. Baltag and J. van Benthem, "A simple logic of functional dependence", *Journal of Philosophical Logic* 50(5):939–1005, 2021, [doi:10.1007/s10992-020-09588-z](https://doi.org/10.1007/s10992-020-09588-z); read in the publisher's open-access copy, with its page numbers: Section 5.3, p. 976 (the proof of Fact 5.16), and Section 6.3, p. 982 (the proof of Theorem 6.10).
