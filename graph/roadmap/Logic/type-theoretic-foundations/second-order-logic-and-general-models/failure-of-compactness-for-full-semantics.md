# Failure of compactness for full second-order semantics

The compactness theorem fails for second-order logic under the [full semantics](full-semantics-of-second-order-logic.md): there is a set of second-order sentences every finite subset of which has a model while the whole set has none.

The survey draws this from the categorical description of the natural numbers. For a unary relation $U$, a unary function $G$ and an individual $z$, let $\theta_{\mathrm{PA}}(U, G, z)$ say that $z \in U$, that $G$ maps $U$ into $U$ injectively on $U$ and never onto $z$, and that every set containing $z$ and closed under $G$ on $U$ contains $U$ (the induction clause, with a second-order quantifier over sets). A structure satisfies $\theta_{\mathrm{PA}}$ exactly when its $U$-part, with $G$ and $z$, is isomorphic to the natural numbers with their successor and zero. If compactness held, the sentences saying that some element of $U$ differs from each of $z, G(z), G(G(z)), \ldots$ could be added to $\theta_{\mathrm{PA}}$ consistently, giving a model whose $U$-part has a nonstandard element and so is not isomorphic to the natural numbers.

## Depends on

- [Formulas of second-order logic](second-order-formulas.md)
- [Full semantics of second-order logic](full-semantics-of-second-order-logic.md)

## Remarks

First-order logic is compact: [Compactness theorem for first-order logic](../../model-theory/compactness-theorem-for-first-order-logic.md). Under general models second-order logic regains compactness, as the node [Henkin semantics for second-order logic](../henkin-semantics-for-second-order-logic.md) states for Henkin models.

## Sources

- J. Väänänen, *Second-order and Higher-order Logic*, Stanford Encyclopedia of Philosophy, substantive revision 31 August 2024, <https://plato.stanford.edu/entries/logic-higher-order/>, §5.1 "Putting distance between second- and first-order logic": the sentence $\theta_{\mathrm{PA}}(U, G, z)$ (7), its categoricity for the natural numbers, and the conclusion that the compactness theorem does not hold for second-order logic.
