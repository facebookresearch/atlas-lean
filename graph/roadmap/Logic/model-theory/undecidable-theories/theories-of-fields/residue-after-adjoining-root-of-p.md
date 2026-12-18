# Adjoining a square root of p gives the prescribed quadratic residue extension

Let $p$ be a prime and $F$ a field of characteristic zero with an additive valuation $v$ mapping the nonzero elements of $F$ onto $\mathbb Z$. Thus $v(xy)=v(x)+v(y)$, $v(x+y)\ge\min(v(x),v(y))$, and $v(0)=+\infty$. Assume that $v(p)=1$ and that $F$ is complete for $d(x,y)=2^{-v(x-y)}$. For $F$ and its valued extensions $H$, write $\mathcal O_H=\{x\in H:v(x)\ge0\}$, $\mathfrak m_H=\{x\in H:v(x)>0\}$, and $Hv=\mathcal O_H/\mathfrak m_H$ for the valuation ring, its maximal ideal, and the residue field, respectively. Set $K=Fv$. Take $b\in\mathcal O_F$ with residue $a\in K$ such that $X^2-X-a$ is irreducible in $K[X]$. In a fixed algebraic closure of $F$, choose $\beta$ and $\gamma$ with $\beta^2=p(1+4b)$ and $\gamma^2=p$. Put $E=F(\beta)$ and $M=E(\gamma)$, with $v$ on $M$ the unique extension of the valuation on $F$. Then $M$ is complete for the extended metric and the values of its nonzero elements form $\tfrac12\mathbb Z$. The element $(1+\beta/\gamma)/2$ lies in $\mathcal O_M$, and sending the class of $X$ to its residue gives a $K$-isomorphism $K[X]/(X^2-X-a)\cong Mv$. Here two polynomials have the same class if their difference is a multiple of $X^2-X-a$, and the map $K\to Mv$ is induced by $F\subseteq M$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [A quadratic lift that preserves the residue field](totally-ramified-quadratic-lift.md)

## Sources

- Philip Dittmann, "Two examples concerning existential undecidability in fields", The Journal of Symbolic Logic 90(2):552–563 (2025), doi:10.1017/jsl.2023.87; arXiv:2211.01775v1, §5, proof of Theorem 5.1, p. 8, residue calculation after adjoining a square root of p.
