# Quasi-finite algebras over Henselian local rings

Let $R$ be a commutative Henselian local ring with maximal ideal $\mathfrak m$ and residue field $k=R/\mathfrak m$. For every quasi-finite $R$-algebra $S$, including $S=0$, there exist $R$-algebras $A$ and $B$ and an $R$-algebra isomorphism

$$
S\cong A\times B
$$

such that $A$ is finite over $R$ and $B\otimes_R k=0$, where $0$ denotes the zero ring. Either factor is allowed to be the zero ring.

## Depends on

- [Henselian local ring](henselian-local-ring.md)
- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [The finite algebra criterion for a Henselian local ring](finite-algebra-criterion.md)
- [Étale neighborhoods splitting quasi-finite algebras](../../algebras-and-differentials/etale-unramified-and-quasi-finite-algebras/exists-etale-is-idempotent-elem-finite-a.md)

## Proof depends on

- [Sections of étale algebras over Henselian local rings](../henselian-rings-and-hensel-s-lemma/exists-alg-hom-lift-of-etale.md), Stacks Lemma 10.153.3, condition (8).
- [Étale neighborhoods splitting quasi-finite algebras](../../algebras-and-differentials/etale-unramified-and-quasi-finite-algebras/exists-etale-is-idempotent-elem-finite-a.md), Stacks Lemma 10.145.3.
- The base-change decomposition in Stacks Lemma 10.153.3, implication $8\Rightarrow11$.
- The quasi-finiteness step in Stacks Lemma 10.153.3, implication $11\Rightarrow13$.

## Expansion

Record the source-stated definitions of quasi-finite algebras, finite algebras, and the tensor-product and product constructions used in the statement. No separate definition pages for these constructions are identified by these dependencies.

Complete the route $1\Rightarrow8\Rightarrow11\Rightarrow13$ in Stacks Lemma 10.153.3, retaining the use of Lemma 10.145.3 through the existing étale-neighborhood page. Record the base change of its decomposition along the retraction and the quasi-finiteness step giving $B\otimes_R k=0$. The use of the cited lemma and the base change remain proof obligations.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.153.3, Tag 04GG](https://stacks.math.columbia.edu/tag/04GG), condition (13) and proof of $8\Rightarrow11$ and $11\Rightarrow13$; Lemma 10.145.3.
