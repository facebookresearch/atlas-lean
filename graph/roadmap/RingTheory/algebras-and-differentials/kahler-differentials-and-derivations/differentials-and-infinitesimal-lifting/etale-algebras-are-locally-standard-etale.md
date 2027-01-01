# Étale algebras are locally standard étale

Let $R$ be a commutative ring with identity, $S$ a commutative $R$-algebra and $\mathfrak q$ a prime ideal of $S$. Suppose that $S$ is étale over $R$ at $\mathfrak q$: there is $h\in S\setminus\mathfrak q$ such that $S_h=S[1/h]$ is [étale](../../etale-unramified-and-quasi-finite-algebras/etale-algebra.md) over $R$. Then there is $g\in S\setminus\mathfrak q$ such that $S_g$ admits a [standard étale presentation](etale-presentation-data/a-chosen-standard-etale-presentation.md) over $R$.

In particular every étale $R$-algebra is covered by finitely many principal localizations $S_{g_1},\ldots,S_{g_m}$, with $g_1,\ldots,g_m$ generating the unit ideal, each of which admits a standard étale presentation.

## Depends on

- [Étale algebra over a commutative ring](../../etale-unramified-and-quasi-finite-algebras/etale-algebra.md)
- [A chosen standard étale presentation of an algebra](etale-presentation-data/a-chosen-standard-etale-presentation.md)

## Proof depends on

- [Primitive element theorem for finite separable field extensions](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/primitive-element-theorem.md), for a generator of the residue field extension
- [Principal localization preserves standard étaleness over the original base](etale-presentation-data/principal-localization-of-a-standard-etale-algebra.md)

## Expansion

First compare the statement with the cited proposition. A good expansion has pages for the steps of a proof:

- the reduction to the case that $S$ itself is étale over $R$: apply that case to $S_h$ and the prime $\mathfrak q S_h$, write the element it gives as $f/h^k$ with $f\in S\setminus\mathfrak q$, and use $(S_h)_{f/h^k}=S_{hf}$;
- the structure of quasi-finite algebras (Zariski's main theorem), which reduces to a localization of a finite algebra;
- with $\mathfrak p$ the prime of $R$ under $\mathfrak q$, the residue field of $\mathfrak q$ is a finite separable extension of that of $\mathfrak p$, so it has a primitive element; its minimal polynomial over the residue field of $\mathfrak p$ is monic and separable;
- lifting the coefficients of this polynomial and the primitive element, and shrinking to a principal localization, which gives the standard étale presentation.

If Mathlib states this theorem, the expansion compares that declaration with the statement before it links it.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.144 (Local structure of étale ring maps), Proposition 10.144.4, <https://stacks.math.columbia.edu/tag/0G1A>.
