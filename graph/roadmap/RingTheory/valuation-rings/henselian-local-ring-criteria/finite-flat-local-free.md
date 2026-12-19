# Finite flat modules over local rings are finite free

Let $R$ be a commutative [local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md) and let $M$ be a [finitely generated](../../modules/finitely-generated-module.md) flat $R$-module. Then there is an integer $r\geq0$ and an $R$-module isomorphism $M\cong R^r$.

## Depends on

- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)

## Proof depends on

- [Nakayama's lemma for maps onto a finite module](../../local-rings/nakayama-surjectivity-criterion.md)

## Expansion

- Define an $R$-module $M$ to be flat if, for every exact sequence $N_1 \to N_2 \to N_3$ of $R$-modules, the sequence $M \otimes_R N_1 \to M \otimes_R N_2 \to M \otimes_R N_3$ is exact (Stacks, Definition 10.39.1, Tag 00HB).
- Prove that an $R$-module $M$ is flat if and only if every relation $\sum_{i=1}^n f_ix_i=0$ with $f_i\in R$ and $x_i\in M$ is trivial, that is, there are $y_1,\ldots,y_m\in M$ and $a_{ij}\in R$ with $x_i=\sum_{j}a_{ij}y_j$ for every $i$ and $\sum_i f_ia_{ij}=0$ for every $j$ (Stacks, Lemma 10.39.11, Tag 00HK, cited in the proof of Lemma 10.78.5).

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Section 10.78, Lemma 10.78.5, statement and proof.
