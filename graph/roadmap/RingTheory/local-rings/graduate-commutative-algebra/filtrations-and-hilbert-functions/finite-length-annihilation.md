# A maximal-ideal power kills a finite-length module

Let $(R,\mathfrak m)$ be a commutative local ring. If an $R$-module $M$ has finite length, then there is a nonnegative integer $n$ for which $\mathfrak m^n M=0$. No Noetherian hypothesis on $R$ is needed.

## Depends on

- [Local ring](../../local-rings-and-residue-fields/local-ring.md), for the unique maximal ideal $\mathfrak m$.
- [Length of a module](module-length.md), measured by chains of submodules.

## Proof depends on

- [Length of a module](module-length.md): if $a_1\cdots a_r x\ne0$ for $a_j\in\mathfrak m$, successive partial products generate a strictly descending chain of cyclic submodules inside $Rx$. Equality at a step would give $(1-ba_j)y=0$ for the preceding product $y$ and some $b\in R$; the coefficient is a unit because its residue is $1$. Nonzero powers of every order would therefore give chains of unbounded length.

## Sources

- The Stacks Project, *Commutative Algebra*, [Lemma 10.52.4 (Tag 00IW)](https://stacks.math.columbia.edu/tag/00IW), statement and proof.
