# Faithfully flat descent of finiteness

A change of scalars $R\to T$ is faithfully flat when tensoring with $T$ is exact and detects zero modules. If a scalar extension admits a finite description, can the original module or algebra already be described finitely? The first pair of results concerns linear or ideal generators. The second concerns algebra generators and their polynomial relations. All four test finiteness after tensoring; they do not require $T$ itself to be finitely presented over $R$.

## Modules and ideals

- [Detecting finite generation of a module after extending scalars](module-generators.md)
- [Detecting finite generation of an ideal from its extension](generators-of-an-extended-ideal.md)

## Algebras

- [Detecting finite type of an algebra after extending scalars](algebra-generators.md)
- [Detecting finite presentation of an algebra after extending scalars](algebra-generators-and-relations.md)

## Related results

- [Finitely generated module](../../finitely-generated-module.md)
- [Finitely generated algebra](../../../algebras-and-differentials/finitely-generated-algebra.md)
- [An ideal is the contraction of its faithfully flat extension](https://github.com/facebookresearch/atlas-lean/blob/daf86fa32d38215cbf0b4c9e13e3a06bffb654d2/graph/roadmap/RingTheory/modules/flat-modules-and-exact-tensor-products/faithfully-flat-detection-and-descent/contracting-an-extended-ideal.md)

The following two results instead concern a tower $R\to A\to B$ with $B$ already of finite type or finite presentation over $R$. Their assumptions include finite presentation of $B$ over $A$.

- [Finite type descends along faithfully flat, finitely presented algebras](../../../not-yet-classified/of-faithfully-flat-of-finite-presentatio-2.md)
- [Finite presentation descends along faithfully flat, finitely presented algebras](../../../not-yet-classified/of-faithfully-flat-of-finite-presentatio.md)

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Corollary 11.10, p. 46, for modules.
- The Stacks Project, [Lemma 10.126.1 (Tag 00QP)](https://stacks.math.columbia.edu/tag/00QP), statement revision `28e4268348600918c4e23be5a18b89123df0562a` and The Stacks Project, [Lemma 10.126.2 (Tag 00QQ)](https://stacks.math.columbia.edu/tag/00QQ), statement revision `28e4268348600918c4e23be5a18b89123df0562a`, for the descent directions for algebras.
