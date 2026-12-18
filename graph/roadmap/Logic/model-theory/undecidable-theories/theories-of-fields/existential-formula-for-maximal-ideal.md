# An existential ring formula for the maximal ideal in Dittmann’s construction

Let $p$ be a prime and $M$ a field of characteristic zero with an additive valuation $v$ taking the nonzero elements of $M$ onto $\tfrac12\mathbb Z$, with $v(p)=1$. Thus $v(xy)=v(x)+v(y)$, $v(x+y)\ge\min(v(x),v(y))$, and $v(0)=+\infty$. Assume that $M$ is complete for $d(x,y)=2^{-v(x-y)}$. Write $\mathfrak m_M=\{x\in M:v(x)>0\}$ for the maximal ideal of the valuation ring $\{x\in M:v(x)\ge0\}$. For each integer $n>2$ with $p\nmid n$ and each $x\in M$, one has

$$
x\in\mathfrak m_M\quad\Longleftrightarrow\quad\exists y\in M\;\bigl(py^n=p+x^n\bigr).
$$

For each such $n$ the right-hand side is a parameter-free formula in the ring language $\{+,-,\cdot,0,1\}$: $p$ is the sum of $p$ copies of $1$, and the powers are repeated products.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

None.

## Sources

- Philip Dittmann, "Two examples concerning existential undecidability in fields", The Journal of Symbolic Logic 90(2):552–563 (2025), doi:10.1017/jsl.2023.87; arXiv:2211.01775v1, §5, proof of Theorem 5.1, p. 8, Hensel formula for the maximal ideal.
