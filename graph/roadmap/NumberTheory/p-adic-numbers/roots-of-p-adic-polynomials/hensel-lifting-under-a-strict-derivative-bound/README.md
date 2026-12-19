# Hensel lifting under a strict derivative bound

Fix a prime $p$ and let $\mathbb Z_p$ be its ring of p-adic integers with p-adic norm $\lVert\cdot\rVert_p$. Take a commutative semiring $R$ with a specified $R$-algebra structure on $\mathbb Z_p$, a polynomial $F\in R[X]$ and $a\in\mathbb Z_p$. Evaluate the coefficients via that map. Write $F^{\prime}$ for the formal derivative and $r=\lVert F^{\prime}(a)\rVert_p$. If $\lVert F(a)\rVert_p<r^2$, there is a root $z\in\mathbb Z_p$ with $\lVert z-a\rVert_p<r$ and $\lVert F^{\prime}(z)\rVert_p=r$. Every root in that open ball equals $z$.

## Idea

The smaller the derivative, the better the starting approximation has to be. The square on the threshold makes the first Newton correction smaller than the radius used to distinguish this root from others.

## Statements

- [A unique nearby root in the p-adic integers](a-unique-nearby-root-in-the-p-adic-integers.md) — `hensels_lemma`.
