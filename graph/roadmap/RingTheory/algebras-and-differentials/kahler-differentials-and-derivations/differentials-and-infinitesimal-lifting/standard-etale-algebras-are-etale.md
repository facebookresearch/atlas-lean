# Standard étale algebras are étale

Let $R$ be a commutative ring with identity and $S$ a commutative $R$-algebra that admits a [standard étale presentation](etale-presentation-data/a-chosen-standard-etale-presentation.md), so that $S\cong R[X][Y]/(f(X),Yg(X)-1)$ for a standard étale pair $(f,g)$: $f$ monic and $f'$ invertible after imposing $f=0$ and inverting $g$. Then $S$ is [étale](../../etale-unramified-and-quasi-finite-algebras/etale-algebra.md) over $R$.

## Depends on

- [A chosen standard étale presentation of an algebra](etale-presentation-data/a-chosen-standard-etale-presentation.md)
- [Étale algebra over a commutative ring](../../etale-unramified-and-quasi-finite-algebras/etale-algebra.md)

## Proof depends on

- [Maps out of a standard étale presentation](etale-presentation-data/maps-from-a-standard-etale-pair.md)
- [Unique correction of a standard étale root across a square-zero ideal](etale-presentation-data/square-zero-root-correction.md)

## Expansion

First compare the statement with the cited lemma. The finite presentation is the presentation by two variables and two relations; formal étaleness follows from the two pages under Proof depends on, which describe the maps out of $S$ and their unique lifts along square-zero ideals.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.144 (Local structure of étale ring maps), Definition 10.144.1 and Lemma 10.144.2, <https://stacks.math.columbia.edu/tag/0G1A>.
