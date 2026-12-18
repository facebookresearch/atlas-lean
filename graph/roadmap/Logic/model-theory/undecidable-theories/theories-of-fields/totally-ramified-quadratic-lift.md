# A quadratic lift that preserves the residue field

Let $p$ be a prime and let $F$ be a field of characteristic zero with a normalized discrete valuation $v$. Thus $v$ maps the nonzero elements of $F$ onto $\mathbb Z$, satisfies $v(xy)=v(x)+v(y)$ and $v(x+y)\ge\min(v(x),v(y))$, and is extended by $v(0)=+\infty$. Assume that $v(p)=1$ and that $F$ is complete for the metric $d(x,y)=2^{-v(x-y)}$. For a valued extension $H$ of $F$, write $\mathcal O_H=\{x\in H:v(x)\ge0\}$ for its valuation ring, $\mathfrak m_H=\{x\in H:v(x)>0\}$ for its maximal ideal, and $Hv=\mathcal O_H/\mathfrak m_H$ for its residue field. Put $K=Fv$. Choose $b\in\mathcal O_F$ whose residue $a\in K$ makes $X^2-X-a$ irreducible in $K[X]$. In an algebraic closure of $F$, choose $\beta$ with $\beta^2=p(1+4b)$ and set $E=F(\beta)$. With the unique extension of $v$ that agrees with the given normalization on $F$, $E/F$ is totally ramified of degree two: $[E:F]=2$, the values of nonzero elements of $E$ form $\tfrac12\mathbb Z$, and the residue map induced by $F\subseteq E$ identifies $K$ with $Ev$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

None.

## Sources

- Philip Dittmann, "Two examples concerning existential undecidability in fields", The Journal of Symbolic Logic 90(2):552–563 (2025), doi:10.1017/jsl.2023.87; arXiv:2211.01775v1, §5, proof of Theorem 5.1, p. 8, total ramification calculation.
