# Solving a monic linear differential equation in Hurwitz coefficients

Let $A$ be a commutative ring with identity and $n\geq1$. Choose coefficients $h_0,\ldots,h_{n-1}\in H(A)$ and initial values $c_0,\ldots,c_{n-1}\in A$. With $D$ the left shift, there is a unique $y\in H(A)$ satisfying

$$
D^n y+\sum_{i=0}^{n-1}h_i\star D^i y=0,\qquad y_i=c_i\quad(0\leq i<n).
$$

Its subsequent entries are prescribed, for $m\geq0$, by

$$
y_{n+m}=-\sum_{i=0}^{n-1}\sum_{j=0}^{m}\binom mj (h_i)_j\,y_{m-j+i}.
$$

Here $(h_i)_j$ is the $j$th entry of $h_i$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [The Hurwitz series algebra on sequences](the-sequence-algebra.md)
- [The left shift is a derivation for Hurwitz multiplication](the-shift-derivation.md)
- [Coefficients of the binomial product](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/coeff-binomial-product.md)

## Proof depends on

- [Coefficients of the binomial product](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/coeff-binomial-product.md)
- [The left shift is a derivation for Hurwitz multiplication](the-shift-derivation.md)

## Expansion

- Prove that the initial values $y_i=c_i$ for $i<n$ and the displayed formula for $y_{n+m}$ determine exactly one sequence $y\in H(A)$ (stated without proof in Keigher and Srinivasan, 2011, proof of Proposition 2.2, arXiv p. 3).
- Prove that, for every $r\geq0$, the entry of index $r$ of $D^ny+\sum_{i<n}h_i\star D^iy$ is $y_{r+n}+\sum_{i=0}^{n-1}\sum_{j=0}^{r}\binom rj(h_i)_j\,y_{r-j+i}$ (Keigher and Srinivasan, 2011, proof of Proposition 2.2, arXiv p. 4).
- Prove that this entry is $0$ for every $r\geq0$ when $y$ satisfies the displayed formula (Keigher and Srinivasan, 2011, proof of Proposition 2.2, arXiv p. 4).
- Prove that every $y\in H(A)$ satisfying the equation satisfies the displayed formula for $y_{n+m}$ (used without proof in Keigher and Srinivasan, 2011, §2, arXiv p. 3, citing W. F. Keigher and F. L. Pritchard, *Hurwitz series as formal functions*, J. Pure Appl. Algebra 146 (2000), 291–304, Corollary 4.3).

## Sources

- W. F. Keigher and V. R. Srinivasan, [*Linear Differential Equations and Hurwitz Series*](https://arxiv.org/pdf/1103.0170v1), *Banach Center Publications* **94** (2011), 205–213, DOI `10.4064/bc94-0-13`, §2, Proposition 2.2 and its proof, pp. 207–208.
