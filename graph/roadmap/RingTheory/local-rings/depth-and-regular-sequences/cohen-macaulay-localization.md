# Localizations of a Cohen–Macaulay local ring are Cohen–Macaulay

Let $R$ be a [Cohen–Macaulay local ring](cohen-macaulay-local-ring.md) and $\mathfrak p$ a prime
ideal of $R$. Then the local ring $R_{\mathfrak p}$ is Cohen–Macaulay. More generally, for a
[Cohen–Macaulay module](cohen-macaulay-module.md) $M$ over a Noetherian local ring $R$, every
localization $M_{\mathfrak p}$ is a Cohen–Macaulay module over $R_{\mathfrak p}$ (when
nonzero).

## Expansion

The statement dependencies link prime ideals and module localization. Ring
localization is the case $M = R$ with $S = R \setminus \mathfrak p$.

Establish the maximal-prime-chain reduction and induction, and the extension
of chains in the support of a localized module, used in the proof of Stacks
Lemma 10.103.11. Resolve the proof dependencies of the linked depth estimate
and depth-at-most-dimension result. Stacks Lemma 10.104.5 uses the module
localization result as its special case. These proof dependencies remain open.

## Depends on

- [Cohen–Macaulay local ring](cohen-macaulay-local-ring.md)
- [Cohen–Macaulay module over a Noetherian local ring](cohen-macaulay-module.md)
- [Prime ideal](../../commutative-rings/prime-ideals-and-radicals/prime-ideal.md)
- [Localization of a module](../../../Algebra/modules/module-localization.md)

## Proof depends on

- [Depth under localization](depth-under-localization.md)
- Maximal prime chains and induction along a maximal prime chain: Stacks, proof of Lemma 10.103.11.
- Extension of prime chains in module support under localization: Stacks, proof of Lemma 10.103.11.
- [The depth of a nonzero finitely generated module over a Noetherian local ring is at most its dimension](depth-at-most-dimension.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.103 (Cohen-Macaulay modules), Lemma 10.103.11, <https://stacks.math.columbia.edu/tag/00N2>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.104 (Cohen-Macaulay rings), Lemma 10.104.5, <https://stacks.math.columbia.edu/tag/00N7>.
