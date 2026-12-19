# In ZF, transfinite induction and minimal elements for von Neumann ordinals

Use the first-order language of set theory with equality and membership, and Zermelo-Fraenkel set theory (ZF) without Foundation. A *von Neumann ordinal* is a transitive set well-ordered by $\in$. For every formula $\varphi(x)$ (with possible parameters), ZF without Foundation proves the sentence

$$\exists \alpha\,\varphi(\alpha) \to \exists \alpha\,\bigl(\varphi(\alpha) \land (\forall \beta \in \alpha)\,\neg\varphi(\beta)\bigr),$$

where the displayed quantifiers $\alpha, \beta$ are restricted to von Neumann ordinals. Equivalently, ZF without Foundation proves the transfinite induction schema

$$\forall \alpha\,\bigl((\forall \beta \in \alpha)\,\varphi(\beta) \to \varphi(\alpha)\bigr) \to \forall \alpha\,\varphi(\alpha).$$

The statement is about derivability in ZF without Foundation, not about ambient sets.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)

## Proof depends on

- In ZF without Foundation: every member of a von Neumann ordinal is a von Neumann ordinal (Button, §10.6, Lemma 10.14, p. 140), and by definition $\in$ well-orders each von Neumann ordinal (Button, §10.5, Definition 10.13, p. 139).

## Remarks

- For Mathlib's type of ordinals at a fixed universe level, well-foundedness of $<$ is `Ordinal.lt_wf` ([The strict order on ordinals is well-founded](../../ordinals/ordinals-as-order-types/ordinals-well-founded.md)). That is a statement about ambient types in classical foundations, not a ZF derivation, so it is not this page's declaration.

## Sources

- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §10.6, Theorem 10.16 (Transfinite Induction) and the following remark, pp. 140-141, proved from Definition 10.13 (p. 139) and Lemma 10.14 (p. 140), <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>.
