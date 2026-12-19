# The abelian part of a bounded-degree compositum has the Northcott property

**Theorem (Bombieri–Zannier, as stated in Springer, Theorem 2.5).** Let $F$ be a number field and let $d\ge 2$ be an integer. In a fixed algebraic closure of $F$, take the compositum $F^{(d)}$ of all extensions of $F$ of degree at most $d$. Let $F^{(d)}_{\mathrm{ab}}$ be the largest subfield of $F^{(d)}$ that is abelian over $F$. Then $F^{(d)}_{\mathrm{ab}}$ has the Northcott property: for every real $t>0$, there are only finitely many $\alpha\in F^{(d)}_{\mathrm{ab}}$ with $\widehat h(\alpha)<t$, where $\widehat h$ is the absolute logarithmic Weil height.

For an algebraic number $\alpha$, let $a_n\prod_{i=1}^n(x-\alpha_i)\in\mathbb Z[x]$ be its primitive minimal polynomial, with positive leading coefficient $a_n$, degree $n=[\mathbb Q(\alpha):\mathbb Q]$, and conjugates $\alpha_1,\ldots,\alpha_n$ over $\mathbb Q$. The absolute logarithmic Weil height is

$$
\widehat h(\alpha)=\frac{1}{n}\log\left(a_n\prod_{i=1}^n\max(1,|\alpha_i|)\right).
$$

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)

## Sources

- Caleb Springer, *Undecidability, unit groups, and some totally imaginary infinite extensions of $\mathbb Q$*, Proc. Amer. Math. Soc. 148 (2020), 4705–4715, https://doi.org/10.1090/proc/15153; [arXiv:1910.01239v2](https://arxiv.org/pdf/1910.01239v2), §1, p. 2 (compositum notation), and §2.1, p. 4 (Northcott property and Theorem 2.5, citing Bombieri and Zannier [1, Theorem 1]).
