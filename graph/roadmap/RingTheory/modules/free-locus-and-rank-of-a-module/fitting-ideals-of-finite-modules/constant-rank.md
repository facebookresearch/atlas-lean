# Fitting ideal criterion for local freeness of constant rank

Let $M$ be a finitely generated module over a commutative ring $R$ with identity,
and fix a nonnegative integer $r$. The following tests are equivalent:

1. There is a cover of $\operatorname{Spec} R$ by basic opens $D(f)$ on which $M_f\cong R_f^r$ as $R_f$-modules. Here $D(f)$ consists of the primes not containing $f$.
2. The adjacent ideals satisfy $\operatorname{Fit}_{r-1}(M)=0$ and $\operatorname{Fit}_r(M)=R$.
3. For all $k\geq0$, the ideal $\operatorname{Fit}_k(M)$ is zero when $k<r$ and is $R$ when $k\geq r$.

The first condition is finite local freeness of rank $r$. For $r=0$, the preceding
index in the second condition is $-1$, where the Fitting ideal is defined to be zero.

## Depends on

- [Fitting ideals of a finitely generated module](fitting-ideal.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Finitely generated module](../../finitely-generated-module.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)

## Proof depends on

- [Fitting ideals form an increasing chain](increasing-chain.md)
- [Fitting ideals commute with extension of scalars](base-change.md)
- [Fitting ideals of a finite free module](free-module.md)
- [Fitting ideals detect local generator counts](local-generators.md)
- [An ideal is the intersection of its contracted localizations at prime ideals](../../../ideals-and-constructions/localization-of-ideals-and-submodules/eq-i-inf-comap-map-localization-prime.md)

## Sources

- The Stacks Project Authors, [Tag 07ZD](https://stacks.math.columbia.edu/tag/07ZD), criterion for constant local rank; [source at 58aa52616ac4](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/more-algebra.tex#L1549-L1577).
- The Stacks Project Authors, [Tag 00NW](https://stacks.math.columbia.edu/tag/00NW), part (3), finite local freeness of a specified rank; [source at 58aa52616ac4](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L19003-L19018).
- The Stacks Project Authors, [Tag 07Z9](https://stacks.math.columbia.edu/tag/07Z9), definition, including index $-1$; [source at 58aa52616ac4](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/more-algebra.tex#L1413-L1418).
