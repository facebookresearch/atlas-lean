# Quasi-finite algebras over Henselian local rings

Let $R$ be a commutative [Henselian local ring](henselian-local-ring.md) with [maximal ideal](../../commutative-rings/prime-ideals-and-radicals/maximal-ideal.md) $\mathfrak m$ and [residue field](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md) $k=R/\mathfrak m$. For every quasi-finite $R$-algebra $S$ there exist $R$-algebras $A$ and $B$ and an $R$-algebra isomorphism

$$
S\cong A\times B
$$

such that $A$ is [finitely generated](../../modules/finitely-generated-module.md) as an $R$-module and $B\otimes_R k=0$.

## Depends on

- [Henselian local ring](henselian-local-ring.md)
- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Maximal ideal of a commutative ring](../../commutative-rings/prime-ideals-and-radicals/maximal-ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)

## Proof depends on

- [The finite algebra criterion for a Henselian local ring](finite-algebra-criterion.md)
- [Étale neighborhoods splitting quasi-finite algebras](../../algebras-and-differentials/etale-unramified-and-quasi-finite-algebras/exists-etale-is-idempotent-elem-finite-a.md)
- [Sections of étale algebras over Henselian local rings](../henselian-rings-and-hensel-s-lemma/exists-alg-hom-lift-of-etale.md)

## Expansion

- Define a finite-type ring map $R \to S$ to be quasi-finite if $S_{\mathfrak q}/\mathfrak p S_{\mathfrak q}$ is finite over $\kappa(\mathfrak p)$ for every prime $\mathfrak q$ of $S$, where $\mathfrak p$ is the prime of $R$ under $\mathfrak q$ (Stacks, Definition 10.122.3 with Lemma 10.122.2, Tag 00PL).

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.153.3, Tag 04GG](https://stacks.math.columbia.edu/tag/04GG), condition (13) and proof of $8\Rightarrow11$ and $11\Rightarrow13$; Lemma 10.145.3.
