# Moderate deviation principle for i.i.d. sums

Partial sums rescaled between the CLT and LLN scales satisfy a large deviation principle with the Gaussian rate given by the inverse covariance, independently of higher cumulants.

**Theorem (moderate deviation principle).** Let $X_1,X_2,\dots$ be independent identically distributed random vectors in $\mathbb{R}^d$ with $EX_1=0$, invertible covariance matrix $C$, and $\Lambda(\lambda)=\log Ee^{\langle\lambda,X_1\rangle}<\infty$ for all $\lambda$ in a neighbourhood of $0$. Let $(a_n)$ be positive numbers with $a_n\to0$ and $na_n\to\infty$, and set $Z_n=\sqrt{a_n/n}\,\sum_{i=1}^nX_i$. Then the laws of $Z_n$ satisfy a large deviation principle with speed $1/a_n$ and good rate function

$$
I(x)=\tfrac12\langle x,C^{-1}x\rangle,\qquad x\in\mathbb{R}^d ,
$$

that is, $-\inf_{G^\circ}I\le\liminf_na_n\log P(Z_n\in G)\le\limsup_na_n\log P(Z_n\in G)\le-\inf_{\bar G}I$ for every Borel set $G$.

## Expansion

The scaled cumulant generating function is $a_n\log Ee^{\langle\lambda,Z_n\rangle/a_n}=na_n\Lambda(\lambda/\sqrt{na_n})$, which tends to $\frac12\langle\lambda,C\lambda\rangle$ by a second-order Taylor expansion of $\Lambda$ at $0$ (valid since $\lambda/\sqrt{na_n}\to0$). The Gärtner-Ellis theorem with this differentiable limit gives the principle, and the Legendre transform of $\frac12\langle\lambda,C\lambda\rangle$ is $\frac12\langle x,C^{-1}x\rangle$. Pages needed: the second-order expansion of $\Lambda$ near the origin.

## Depends on

- [Large deviation principle for a sequence of measures](../large-deviation-principle/satisfies-ldp.md)
- [Gärtner–Ellis theorem (differentiable case)](../satisfies-ldp-of-tendsto-scaled-cgf.md)

## Proof depends on

- [Large deviation principle for a sequence of measures](../large-deviation-principle/satisfies-ldp.md)
- [Gärtner–Ellis theorem (differentiable case)](../satisfies-ldp-of-tendsto-scaled-cgf.md)
- [The half squared norm is its own Legendre transform](../legendre-transform/legendre-transform-norm-sq-div-two.md)

## Sources

- A. Dembo and O. Zeitouni, Large Deviations Techniques and Applications, 2nd ed., Applications of Mathematics 38, Springer (1998), Chapter 3 (Applications - The Finite Dimensional Case), Theorem 3.7.1, <https://doi.org/10.1007/978-1-4612-5320-4>
- A. de Acosta, Moderate deviations and associated Laplace approximations for sums of independent random vectors, Transactions of the American Mathematical Society 329(1) (1992), 357-375, main theorem, <https://doi.org/10.1090/S0002-9947-1992-1046015-4>
