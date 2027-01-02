# Henkin's theorem for the extensional calculus

Every sufficiently pure set of sentences that is consistent in the extensional natural deduction calculus is satisfied by a Henkin model.

**Statement.** Let $\Sigma$ be a [higher-order signature](../church-s-simple-type-theory/higher-order-signatures-and-sentences.md) and $\Phi$ a [sufficiently $\Sigma$-pure](sufficiently-pure-sets-of-sentences.md) set of sentences that is [consistent](consistent-sets-form-a-saturated-class.md): there is no finite $\Phi_0 \subseteq \Phi$ for which $\Phi_0 \Vdash F_o$ is derivable in [the calculus $\mathfrak{NK}_{\beta\mathfrak{fb}}$](../church-s-simple-type-theory/the-extensional-natural-deduction-calculus.md). Then some [Σ-Henkin model](../church-s-simple-type-theory/henkin-models-of-higher-order-logic.md) satisfies every sentence of $\Phi$.

## Depends on

- [Higher-order signatures and sentences](../church-s-simple-type-theory/higher-order-signatures-and-sentences.md)
- [Sufficiently pure sets of sentences](sufficiently-pure-sets-of-sentences.md)
- [The extensional natural deduction calculus](../church-s-simple-type-theory/the-extensional-natural-deduction-calculus.md)
- [Henkin models of higher-order logic](../church-s-simple-type-theory/henkin-models-of-higher-order-logic.md)

## Proof depends on

- [Sufficiently $\Sigma$-pure consistent sets form a saturated abstract consistency class](consistent-sets-form-a-saturated-class.md)
- [Model existence for Henkin models](model-existence-for-henkin-models.md)

## Sources

- C. Benzmüller, C. E. Brown and M. Kohlhase, "Higher-order semantics and extensionality", *Journal of Symbolic Logic* 69(4) (2004), 1027–1088, <https://doi.org/10.2178/jsl/1102022211>, read in the copy on the third author's page, <https://kwarc.info/people/mkohlhase/papers/jslbbk04.pdf>: Theorem 7.6 with its proof (p. 1084, case βfb, which gives a model in $\mathfrak M_{\beta\mathfrak{fb}}$ from Lemma 7.5 and Theorem 6.34), with Theorem 6.35 (p. 1079), which gives a Henkin model in place of that model.
