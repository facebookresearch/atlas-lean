# Contact determinacy from a Jacobian containment

**Theorem (Greuel and Pham, Theorem 1.4(ii), p. 3).** Let $K$ be an algebraically closed field of any characteristic, let $R=K[[x_1,\ldots,x_n]]$, and write $\mathfrak m=(x_1,\ldots,x_n)$. Take $0\ne f\in\mathfrak m^2$. Let $s=\operatorname{ord}(f)$ be the largest integer with $f\in\mathfrak m^s$, and let $j(f)$ be the ideal of formal partial derivatives of $f$. Suppose a nonnegative integer $r$ satisfies

$$
\mathfrak m^{r+2}\subseteq \mathfrak m(f)+\mathfrak m^2j(f).
$$

Then $f$ is contact $(2r-s+2)$-determined: for every $h\in R$ with $h-f\in\mathfrak m^{2r-s+3}$, there are a $K$-algebra automorphism $\varphi$ of $R$ and a unit $u\in R$ such that $h=u\varphi(f)$.

## Depends on

- [The variables span the kernel of the constant coefficient map](../../formal-power-series/ideals-of-multivariate-power-series-rings/span-range-x-eq-ker-constant-coeff.md)
- [Power series vanishing to order k lie in the k-th power of the variable ideal](../../formal-power-series/power-series-quotients-and-subrings/mem-pow-span-x-of-coeff-eq-zero.md)
- [Sum, intersection and product of two ideals](../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md)

## Sources

- Gert-Martin Greuel and Thuy Huong Pham, [*Mather-Yau theorem in positive characteristic*](https://arxiv.org/abs/1308.5153v2), *Journal of Algebraic Geometry* **26** (2017), no. 2, 347–355. DOI: 10.1090/jag/669. Locators in arXiv:1308.5153v2: Jacobian ideal, p. 1; contact equivalence, p. 2; order, contact determinacy, and Theorem 1.4(ii), p. 3.
