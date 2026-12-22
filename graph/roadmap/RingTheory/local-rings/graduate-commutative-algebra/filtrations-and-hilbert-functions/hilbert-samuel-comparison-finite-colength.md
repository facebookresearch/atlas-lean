# Hilbert–Samuel bounds for a submodule of finite colength

Over a Noetherian local ring $(R,\mathfrak m)$, let $I$ be an ideal with radical $\mathfrak m$. Let $M'\subseteq M$ be finitely generated $R$-modules and suppose $M/M'$ has finite length. For an $R$-module $L$ put $\chi_{I,L}(n)=\ell_R(L/I^{n+1}L)$ for $n\geq0$. There exist nonnegative integers $b,c$ such that for every $n\geq c$,

$$
b+\chi_{I,M'}(n-c)\ \leq\ \chi_{I,M}(n)\ \leq\ b+\chi_{I,M'}(n).
$$

## Depends on

- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Quotient module](../../../../Algebra/modules/quotient-module.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Radical of an ideal](../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)
- [Hilbert–Samuel function of a module over a Noetherian local ring](hilbert-samuel-function.md)
- [Length of a module](module-length.md)

## Proof depends on

- [A maximal-ideal power kills a finite-length module](finite-length-annihilation.md), applied to $M/M'$: since $I\subseteq\mathfrak m$, this gives $I^cM\subseteq M'$ for some $c$.
- [Length quotient eq add of le](../../length-of-modules/quotient-lengths-and-submodules-of-finite-coleng/length-quotient-eq-add-of-le.md)

## Sources

- The Stacks Project, *Commutative Algebra*, [Lemma 10.59.2 and its proof (choice of nonnegative constants)](https://stacks.math.columbia.edu/tag/00K5), revision 58aa52616ac4dd2abbe09658e4f090f126371076.
