# Simple roots and coprime factorizations as tests for Henselianity

Let $R$ be a commutative local ring with maximal ideal $\mathfrak m$ and residue field $k$. Write $\bar f$ for coefficientwise reduction of $f\in R[T]$. The following conditions are equivalent:

1. $R$ is Henselian.
2. For every $f\in R[T]$, not necessarily monic, each $u\in k$ with $\bar f(u)=0$ and $\bar f'(u)\ne 0$ is the residue of a root of $f$ in $R$.
3. For every monic $f\in R[T]$ and each expression $\bar f=g_0h_0$ in $k[T]$ with $g_0$ and $h_0$ relatively prime, there are $g,h\in R[T]$ with $f=gh$, $\bar g=g_0$, and $\bar h=h_0$.

Relative primality here means that $g_0$ and $h_0$ generate the unit ideal of $k[T]$.

## Depends on

- [Henselian local ring](henselian-local-ring.md)
- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)

## Proof depends on

- [Quasi-finite algebras over Henselian local rings](quasi-finite-algebra-decomposition.md)
- [Finite flat modules over local rings are finite free](finite-flat-local-free.md)
- [The finite algebra criterion for a Henselian local ring](finite-algebra-criterion.md)
- [Sections of étale algebras over Henselian local rings](../henselian-rings-and-hensel-s-lemma/exists-alg-hom-lift-of-etale.md)
- [Étale neighborhoods splitting quasi-finite algebras](../../algebras-and-differentials/etale-unramified-and-quasi-finite-algebras/exists-etale-is-idempotent-elem-finite-a.md)
- [Uniqueness of a lift of a simple root over a local ring](uniqueness-of-a-simple-root-lift.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Kaplansky's theorem on projective modules over local rings](../../modules/kaplansky-projective-local-free.md)
- [Nakayama's lemma for maps onto a finite module](../../local-rings/nakayama-surjectivity-criterion.md)
- [Chinese remainder theorem as an algebra isomorphism](../../ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)
- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md)
- [Double root criterion in divisibility form](../../../Algebra/zeros-of-polynomials/taylor-expansion-and-double-roots/sq-dvd-iff-eval-and-derivative-eval-eq-z.md)
- Stacks Lemma 10.128.5, for the flatness step in Lemma 10.153.3, implication $1\Rightarrow6$.
- The étaleness and prime-construction steps in Stacks Lemma 10.153.3, implication $8\Rightarrow2$.

## Expansion

The proof in Stacks 10.153.3 uses the decomposition of a quasi-finite algebra into its finite part and a part with empty closed fibre, and freeness of finite flat modules over a local ring.
The supporting results are [quasi-finite algebra decomposition](quasi-finite-algebra-decomposition.md), Stacks Lemma 10.153.3, condition (13), and [finite flat modules are finite free](finite-flat-local-free.md), Stacks Lemma 10.78.5.

The remaining proof obligations follow the routes $2\Rightarrow1$, $1\Rightarrow8\Rightarrow2$, $3\Rightarrow1$, and $1\Rightarrow6\Rightarrow4\Rightarrow3$ in Stacks Lemma 10.153.3; the numbers refer to that lemma's conditions.

- For $8\Rightarrow2$, record the étaleness of $R[T]_{f'}/(f)$ and the prime with residue field $k$ constructed from a simple residue root.
- For $3\Rightarrow1$, record the source's use of Nakayama and the Chinese remainder theorem on $R[T]/(f)$, freeness of its finite projective summand, and the identification of the resulting rank-one algebra with $R$.
- For $1\Rightarrow6$, record the applicability of Stacks Lemma 10.128.5 to flatness of $R[T]/(f)$, including its local-ring-map hypotheses and the steps whose details are omitted. Also record the finite-fibre and quasi-finiteness assertions, the grouping of local factors according to the residue factorization, and the rank, reduction of the characteristic polynomial, and Nakayama-isomorphism steps.
- In the same implication, treat $f=0$ and factorizations with a zero residue factor before using the source's assertion that the coefficients of $f$ generate the unit ideal. These cases are included in the arbitrary-polynomial condition (6).

The supporting pages retain their own obligations concerning cited results and definitions. These obligations, together with flatness and the steps whose details are omitted, keep this page open.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.153.3, Tag 04GG](https://stacks.math.columbia.edu/tag/04GG), conditions (1)–(3), with Definition 10.153.1 for the monic simple-root test.
