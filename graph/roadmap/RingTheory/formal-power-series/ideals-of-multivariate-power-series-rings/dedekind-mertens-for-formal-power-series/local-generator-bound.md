# The local generator count for series content

Let $g$ be a nonzero power series in one variable over a commutative Noetherian ring $R$. For a finitely generated ideal $I$ of a ring $S$, write $\mu_S(I)$ for the smallest size of a generating set of $I$. The local generator count used for $g$ is

$$k(g)=\max_{\mathfrak m\,\mathrm{maximal}}\mu_{R_{\mathfrak m}}\big(c(g)R_{\mathfrak m}\big).$$

Localize the content ideal in the coefficient ring, minimize the number of generators over each $R_{\mathfrak m}$, and then take the maximum as $\mathfrak m$ ranges over the maximal ideals of $R$.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [The coefficient content of a formal power series](coefficient-content.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md), applied to an ideal as an $R$-module.
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [An ideal is the intersection of its contracted localizations at maximal ideals](../../../ideals-and-constructions/localization-of-ideals-and-submodules/eq-i-inf-comap-map-localization-maximal.md), for the extended ideal at a maximal ideal of the base.

## Proof depends on

None; this is a definition.

## Expansion

Package the local generator counts as integers bounded by a finite global generating list, as in the statement of Theorem 2.6. Keep this count distinct from the pseudodegree.

## Sources

- N. Epstein and J. Shapiro, [*A Dedekind–Mertens theorem for power series rings*](https://arxiv.org/pdf/1402.1100v2), arXiv:1402.1100v2 (8 October 2014), §2, notation preceding Lemma 2.5, p. 4, and the exponent specified in Theorem 2.6, p. 5. Published in *Proceedings of the American Mathematical Society* 144 (2016), 917–924.
