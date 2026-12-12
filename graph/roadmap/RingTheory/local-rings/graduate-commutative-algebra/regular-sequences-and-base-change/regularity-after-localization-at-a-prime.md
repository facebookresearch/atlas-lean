# A weakly regular sequence becomes regular at a prime under a nonvanishing hypothesis

Let $R$ be a commutative ring with identity, $\mathfrak p$ a prime ideal and $M$ an $R$-module. Let $S$ realize the localization of $R$ at $\mathfrak p$ and $u:M\to N$ realize the localization of $M$ there, with $N$ an $S$-module with compatible $R$-action. Assume that $N$ is nonzero and finitely generated over $S$. If a finite list is weakly regular on $M$ and every entry lies in $\mathfrak p$, its images in $S$ form a regular sequence on $N$. No finite-generation hypothesis is imposed on $M$ over $R$.

## Related results

- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [When weak regularity already gives a nonzero final quotient](regularity-in-the-jacobson-radical-of-the-annihilator.md)

## Sources

- The Stacks Project, *Commutative Algebra*, [Lemma 10.72.4 (Tag 0AUJ)](https://stacks.math.columbia.edu/tag/0AUJ), revision 58aa52616ac4dd2abbe09658e4f090f126371076, the localization argument in the proof, for a regular sequence in an ideal $I$, a finite nonzero module $M$ over a Noetherian ring, and a prime chosen in the support of $M/IM$. The declaration starts with weak regularity and requires finiteness and nonvanishing only of the localized module.
- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (23.4), p. 139, for the nonvanishing condition in the local setting.
- Mathlib: [RingTheory.Sequence.IsWeaklyRegular.isRegular_of_isLocalizedModule_of_mem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Regular/Flat.lean#L65 "RingTheory.Sequence.IsWeaklyRegular.isRegular_of_isLocalizedModule_of_mem").
