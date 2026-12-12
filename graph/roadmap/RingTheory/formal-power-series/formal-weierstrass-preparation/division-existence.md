# Formal Weierstrass division over a complete local ring

Let $(A,\mathfrak m)$ be a commutative local ring with identity, complete and separated
for the powers of $\mathfrak m$. Take $g\in A[[X]]$ whose coefficientwise image
$\bar g$ in $(A/\mathfrak m)[[X]]$ is nonzero, and let $d$ be its least nonzero
coefficient index. For every $f\in A[[X]]$, including $f=0$, there are a series
$q\in A[[X]]$ and a polynomial $r\in A[X]$ satisfying

$$ f=gq+r, \qquad \deg r<d. $$

Here $r=0$ is allowed and is required if $d=0$. No Noetherian or domain hypothesis
is imposed on $A$.

## Sources

- Marcel Mohyla, [*The Iwasawa Algebra*](https://math.uni.lu/~wiese/teaching/Iwasawa-files/IwasawaAlgebra.pdf), seminar notes of May 14, 2008, Theorem 4.2 and proof, pp. 1–2, for $A=\mathbb Z_p$ with maximal ideal $(p)$; the argument there constructs a polynomial with $p$-adic coefficients. It is not stated there for arbitrary complete local rings.
- N. Sankaran, [*Rings of formal power series*](https://doi.org/10.4153/CMB-1971-036-x), Canadian Mathematical Bulletin 14 (1971), §2, p. 209, formal division in several variables viewed as division in the last variable, in the positive-order case.
- Pinned formal statement: [PowerSeries.exists_isWeierstrassDivision](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L501 "PowerSeries.exists_isWeierstrassDivision").
