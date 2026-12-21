# Faithfully flat descent of finiteness

Let $R\to T$ be a map of commutative rings with identity such that $T$ is faithfully flat as an $R$-module. For an $R$-module $M$, finite generation of $T\otimes_R M$ over $T$ implies finite generation of $M$ over $R$. The generators after extension need not be pure tensors.

## Idea

A finite set of tensors involves only finitely many elements of the original module. After extending scalars those elements span, so the quotient by their span becomes zero. Faithful flatness detects the zero quotient, showing that they already spanned before the extension.

## Statements

- [Detecting finite generation of a module after extending scalars](module-generators.md)
- [Detecting finite generation of an ideal from its extension](generators-of-an-extended-ideal.md) — applies descent to finite generation of an ideal after extension.
- [Detecting finite type of an algebra after extending scalars](algebra-generators.md) — asks instead for finitely many algebra generators.
- [Detecting finite presentation of an algebra after extending scalars](algebra-generators-and-relations.md) — descends finite presentation, including finitely many relations as well as generators.

## Background

- [Finitely generated module](../../finitely-generated-module.md)
- [Finitely generated algebra](../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md)
- [Finite type descends along faithfully flat, finitely presented algebras](../../flatness-and-faithfully-flat-descent/of-faithfully-flat-of-finite-presentatio-2.md)
- [Finite presentation descends along faithfully flat, finitely presented algebras](../../flatness-and-faithfully-flat-descent/of-faithfully-flat-of-finite-presentatio.md)

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Corollary 11.10, p. 46, for modules.
- The Stacks Project, [Lemma 10.126.1 (Tag 00QP)](https://stacks.math.columbia.edu/tag/00QP), statement revision `28e4268348600918c4e23be5a18b89123df0562a` and The Stacks Project, [Lemma 10.126.2 (Tag 00QQ)](https://stacks.math.columbia.edu/tag/00QQ), statement revision `28e4268348600918c4e23be5a18b89123df0562a`, for the descent directions for algebras.
