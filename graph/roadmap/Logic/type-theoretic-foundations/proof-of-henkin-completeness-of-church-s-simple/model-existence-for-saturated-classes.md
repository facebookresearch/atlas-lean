# Model existence for saturated abstract consistency classes

Every sufficiently pure member of a saturated abstract consistency class with the extensionality properties has a model with functional and Boolean extensionality.

**Statement.** Let $\Sigma$ be a [higher-order signature](../church-s-simple-type-theory/higher-order-signatures-and-sentences.md), $\Gamma$ a [saturated abstract consistency class](saturated-abstract-consistency-classes.md) in $\mathfrak{Acc}_{\beta\mathfrak{fb}}$, and $\Phi \in \Gamma$ a [sufficiently $\Sigma$-pure](sufficiently-pure-sets-of-sentences.md) set of sentences. Then some $\Sigma$-model in the class $\mathfrak M_{\beta\mathfrak{fb}}$ of [extensional higher-order models](../church-s-simple-type-theory/extensional-higher-order-models.md) satisfies every sentence of $\Phi$, and each of its domains has cardinality at most $\aleph_s$, the common cardinality of the sets $\Sigma_\alpha$.

## Depends on

- [Extensional higher-order models](../church-s-simple-type-theory/extensional-higher-order-models.md)
- [Saturated abstract consistency classes](saturated-abstract-consistency-classes.md)
- [Sufficiently pure sets of sentences](sufficiently-pure-sets-of-sentences.md)

## Proof depends on

None.

## Expansion

The proof needs these, none of which is a page yet: the replacement of an abstract consistency class by a compact one with the same properties (Lemma 6.18, p. 1069); Hintikka properties and Hintikka sets (Definitions 6.19 and 6.20, p. 1070); the abstract extension lemma, which extends a sufficiently pure member of a compact class to a Hintikka set, saturated if the class is saturated (Lemma 6.32, p. 1075; compactness alone does not give saturation, as the class with the empty set as its only member shows); and model existence for saturated Hintikka sets (Theorem 6.33, p. 1077), which builds a model on the β-normal term evaluation (Definition 3.35 and Lemma 3.36) and passes to its quotient by Leibniz equality (Theorem 3.62).

## Sources

- C. Benzmüller, C. E. Brown and M. Kohlhase, "Higher-order semantics and extensionality", *Journal of Symbolic Logic* 69(4) (2004), 1027–1088, <https://doi.org/10.2178/jsl/1102022211>, read in the copy on the third author's page, <https://kwarc.info/people/mkohlhase/papers/jslbbk04.pdf>: Theorem 6.34 with its proof (p. 1078, case βfb), and the results its proof cites: Lemma 6.18 (p. 1069), Definitions 6.19 and 6.20 (p. 1070), Lemma 6.32 (p. 1075) and Theorem 6.33 (p. 1077).
