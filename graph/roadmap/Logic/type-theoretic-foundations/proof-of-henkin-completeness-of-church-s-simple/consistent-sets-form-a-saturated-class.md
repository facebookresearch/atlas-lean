# Sufficiently $\Sigma$-pure consistent sets form a saturated abstract consistency class

The sufficiently $\Sigma$-pure sets of sentences with no finite subset from which the extensional natural deduction calculus derives falsehood form a saturated abstract consistency class with the extensionality properties.

**Statement.** Let $\Sigma$ be a [higher-order signature](../church-s-simple-type-theory/higher-order-signatures-and-sentences.md). A set $\Phi$ of sentences is *$\mathfrak{NK}_{\beta\mathfrak{fb}}$-inconsistent* if $\Phi_0 \Vdash F_o$ is derivable in [the calculus $\mathfrak{NK}_{\beta\mathfrak{fb}}$](../church-s-simple-type-theory/the-extensional-natural-deduction-calculus.md) for some finite $\Phi_0 \subseteq \Phi$, and *$\mathfrak{NK}_{\beta\mathfrak{fb}}$-consistent* otherwise. Thus every subset of a consistent set is consistent. For a sufficiently $\Sigma$-pure $\Phi$ this agrees with the derivability of $\Phi \Vdash F_o$ itself, because the parameters of a derivation can be renamed to parameters that $\Phi$ leaves unused. The class of [sufficiently $\Sigma$-pure](sufficiently-pure-sets-of-sentences.md) $\mathfrak{NK}_{\beta\mathfrak{fb}}$-consistent sets of $\Sigma$-sentences is a [saturated abstract consistency class](saturated-abstract-consistency-classes.md) in $\mathfrak{Acc}_{\beta\mathfrak{fb}}$.

## Depends on

- [The extensional natural deduction calculus](../church-s-simple-type-theory/the-extensional-natural-deduction-calculus.md)
- [Saturated abstract consistency classes](saturated-abstract-consistency-classes.md)
- [Sufficiently pure sets of sentences](sufficiently-pure-sets-of-sentences.md)

## Proof depends on

None.

## Sources

- C. Benzmüller, C. E. Brown and M. Kohlhase, "Higher-order semantics and extensionality", *Journal of Symbolic Logic* 69(4) (2004), 1027–1088, <https://doi.org/10.2178/jsl/1102022211>, read in the copy on the third author's page, <https://kwarc.info/people/mkohlhase/papers/jslbbk04.pdf>: Definition 7.4 and Lemma 7.5 with its proof (p. 1083, case βfb; each property is checked in contrapositive form from the rules of the calculus).
