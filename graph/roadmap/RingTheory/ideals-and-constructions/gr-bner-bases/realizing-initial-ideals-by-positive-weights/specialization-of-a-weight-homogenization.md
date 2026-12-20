# Specializing a weight homogenization at a scalar

Let $K$ be a field, $R=K[x_1,\ldots,x_n]$ and $S=R[t]$. Fix positive integer weights $a=(a_1,\ldots,a_n)$ and write $w(x^u)=\sum_i a_i u_i$. Let $f\in R$ be nonzero with largest monomial weight $d$. Denote its weight homogenization by $f^{\mathrm h}$ and its part of weight $d$ by $\operatorname{in}_a(f)$, retaining every term of that weight. For $\lambda\in K$, evaluation in the parameter gives

$$
f^{\mathrm h}\big|_{t=\lambda}=
\begin{cases}
\operatorname{in}_a(f),&\lambda=0,\\
\lambda^d\,\psi_\lambda(f),&\lambda\ne0,
\end{cases}
$$

where for nonzero $\lambda$ the $K$-algebra automorphism $\psi_\lambda$ of $R$ acts by $x_i\mapsto\lambda^{-a_i}x_i$.

## Depends on

- [Weight homogenization of a polynomial](weight-homogenization-of-a-polynomial.md)
- [Projection onto a single weighted component](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/component-projection.md)
- Polynomial evaluation $R[t]\to R$ fixing $R$ and sending $t$ to the scalar $\lambda$.

## Proof depends on

- Evaluation of powers of $t$, and the action of the diagonal change of variables on a monomial (proof of Proposition 3.11, p. 30).

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals: An introduction*](https://www.home.uni-osnabrueck.de/wbruns/brunsw/pdf-article/BrunsConca_2003.pdf), in *Commutative Algebra, Singularities and Computer Algebra* (Kluwer, 2003), 9–66, §3, formula for homogenization on p. 27 and the congruences modulo $t$ and $t-\lambda$ in the proof of Proposition 3.11 on p. 30.
