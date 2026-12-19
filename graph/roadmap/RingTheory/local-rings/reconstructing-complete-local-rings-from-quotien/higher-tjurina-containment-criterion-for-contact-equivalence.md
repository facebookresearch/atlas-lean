# The higher Tjurina containment criterion for contact equivalence

**Theorem (Greuel and Pham, Theorem 2.2, ii) implies i), p. 6).** Let $K$ be an algebraically closed field of any characteristic, let $R=K[[x_1,\ldots,x_n]]$, and write $\mathfrak m=(x_1,\ldots,x_n)$. For $h\in R$, let $j(h)$ be the ideal of formal partial derivatives of $h$ and let $T_k(h)=R/((h)+\mathfrak m^k j(h))$. Take $f,g\in R$ with $s=\operatorname{ord}(f)\ge 2$ and $\dim_K T_0(f)<\infty$, where the order of $f$ is the largest integer $d$ with $f\in\mathfrak m^d$. If a nonnegative integer $k$ satisfies

$$
\mathfrak m^{\lfloor(k+2s)/2\rfloor}\subseteq \mathfrak m(f)+\mathfrak m^2j(f)
$$

and $T_k(f)$ and $T_k(g)$ are isomorphic as $K$-algebras, then $g=u\varphi(f)$ for a unit $u\in R$ and a $K$-algebra automorphism $\varphi$ of $R$.

**Proof outline (pp. 7–8).** Lift the quotient isomorphism to an automorphism, and replace $f$ by its image so that the defining ideals agree. The containment forces $k\ge 2$ (Remark 2.6(3), p. 6). The common ideal lies in $\mathfrak m^s$, so $g\in\mathfrak m^s$. The ideal equality therefore gives $f=ag+H$ and $g=bf+G$ for $a,b\in R$ and $H,G\in\mathfrak m^{k+s-1}$. If $a$ is not a unit, then $1-ab$ is a unit and $(1-ab)f=aG+H$ forces $f\in\mathfrak m^{k+s-1}$, contrary to its order. Thus $a$ is a unit. Writing $q=\lfloor(k+2s)/2\rfloor$, the containment makes $f$ contact $(2q-s-2)$-determined. Since $k+s-1>2q-s-2$, the difference $H=f-ag$ shows that $f$ is contact equivalent to $ag$, and hence to $g$.

## Depends on

- [Power series vanishing to order k lie in the k-th power of the variable ideal](../../formal-power-series/power-series-quotients-and-subrings/mem-pow-span-x-of-coeff-eq-zero.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [Contact determinacy from a Jacobian containment](contact-determinacy-from-a-jacobian-containment.md)
- The lifting lemma cited in the proof of Theorem 2.2, p. 7, lifts the quotient isomorphism to an automorphism carrying one defining ideal to the other.

## Sources

- Gert-Martin Greuel and Thuy Huong Pham, [*Mather-Yau theorem in positive characteristic*](https://arxiv.org/abs/1308.5153v2), *Journal of Algebraic Geometry* **26** (2017), no. 2, 347–355. DOI: 10.1090/jag/669. Locators in arXiv:1308.5153v2: higher Tjurina algebra and contact equivalence, p. 2; order, p. 3; Theorem 2.2 and Remark 2.6(3), p. 6; proof of Theorem 2.2, ii) implies i), pp. 7–8.
