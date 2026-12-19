# The Northcott property implies an infinite Julia Robinson number

**Proposition (Vidaux–Videla, as stated in Springer, Proposition 2.4).** Let $K$ be a totally real algebraic extension of $\mathbb Q$, so every element of $K$ has only real conjugates over $\mathbb Q$. Assume that $K$ has the Northcott property: for every real $t>0$, there are only finitely many $\alpha\in K$ with $\widehat h(\alpha)<t$, where $\widehat h$ is the absolute logarithmic Weil height. Then the Julia Robinson number of the ring of integers $\mathcal O_K$ is $+\infty$.

For an algebraic number $\alpha$, let $a_n\prod_{i=1}^n(x-\alpha_i)\in\mathbb Z[x]$ be its primitive minimal polynomial, with positive leading coefficient $a_n$, degree $n=[\mathbb Q(\alpha):\mathbb Q]$, and conjugates $\alpha_1,\ldots,\alpha_n$ over $\mathbb Q$. The absolute logarithmic Weil height is

$$
\widehat h(\alpha)=\frac{1}{n}\log\left(a_n\prod_{i=1}^n\max(1,|\alpha_i|)\right).
$$

For each real $t$, let $X_t$ consist of the elements of $\mathcal O_K$ whose conjugates over $\mathbb Q$ all lie in $(0,t)$. The Julia Robinson number is

$$
\mathrm{JR}(\mathcal O_K)=\inf\{t\in\mathbb R : X_t\text{ is infinite}\},
$$

with $\inf\varnothing=+\infty$. Thus the conclusion says that every $X_t$ is finite.

## Depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../number-fields-embeddings/ring-of-integers.md)

## Sources

- Caleb Springer, *Undecidability, unit groups, and some totally imaginary infinite extensions of $\mathbb Q$*, Proc. Amer. Math. Soc. 148 (2020), 4705–4715, https://doi.org/10.1090/proc/15153; [arXiv:1910.01239v2](https://arxiv.org/pdf/1910.01239v2), §2.1, pp. 3–4 (Julia Robinson number and Northcott property), and Proposition 2.4, p. 4, citing Vidaux and Videla [26, Theorem 2].
