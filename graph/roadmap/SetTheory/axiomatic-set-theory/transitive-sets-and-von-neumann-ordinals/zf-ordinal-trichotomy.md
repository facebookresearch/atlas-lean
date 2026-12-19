# In ZF, von Neumann ordinals are linearly ordered and every nonempty definable class has a least ordinal

Use the first-order language of set theory with equality and membership, and Zermelo-Fraenkel set theory (ZF) without Foundation. ZF without Foundation proves trichotomy for von Neumann ordinals: for all von Neumann ordinals $\alpha$ and $\beta$,

$$\alpha \in \beta \lor \alpha = \beta \lor \beta \in \alpha.$$

Writing $\alpha \le \beta$ for $\alpha \in \beta \lor \alpha = \beta$, ZF without Foundation also proves for every formula $\varphi(x)$ (with possible parameters, and quantifiers $\alpha, \beta$ restricted to von Neumann ordinals) that

$$\exists \alpha\,\varphi(\alpha) \to \exists \alpha\,\bigl(\varphi(\alpha) \land \forall \beta\,(\varphi(\beta) \to \alpha \le \beta)\bigr).$$

The statement is about derivability in ZF without Foundation, not about ambient sets.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)

## Proof depends on

- [In ZF, transfinite induction and minimal elements for von Neumann ordinals](zf-ordinals-transfinite-induction.md), applied twice for trichotomy (Button, §10.6, proof of Theorem 10.17, p. 141) and together with trichotomy for the least-element principle (Button, §10.6, Corollary 10.18, p. 142).
- In ZF without Foundation: every member of a von Neumann ordinal is a von Neumann ordinal (Button, §10.6, Lemma 10.14, p. 140), and transitivity of von Neumann ordinals (Button, §10.5, Definition 10.13, p. 139).

## Remarks

- For Mathlib's type of ordinals at a fixed universe level, linearity of the order is the `LinearOrder Ordinal` instance in `Mathlib.SetTheory.Ordinal.Basic`. That is a statement about ambient types in classical foundations, not a ZF derivation, so it is not this page's declaration.

## Sources

- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §10.6, Theorem 10.17 (Trichotomy), p. 141, and Corollary 10.18, p. 142, <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>.
