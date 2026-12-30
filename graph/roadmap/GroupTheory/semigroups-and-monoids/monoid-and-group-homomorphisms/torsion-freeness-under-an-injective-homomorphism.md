# Torsion-freeness under an injective monoid homomorphism

Let $M$ and $N$ be monoids and let $f:M\to N$ be an injective monoid homomorphism, so $f(1)=1$ and $f(xy)=f(x)f(y)$ for all $x,y\in M$. If $N$ is torsion-free, then $M$ is torsion-free.

Here a monoid $P$ is **torsion-free** if for every positive integer $n$ and all $a,b\in P$,

$$
ab=ba\quad\text{and}\quad a^n=b^n\quad\Longrightarrow\quad a=b.
$$

The commutation condition is on the pair $a,b$. Neither monoid is assumed commutative or cancellative.

## Sources

- Mathlib, [`Function.Injective.isMulTorsionFree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Hom/Defs.lean#L515 "Function.Injective.isMulTorsionFree").
- Torsion-free convention: [`IsMulTorsionFree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L552 "IsMulTorsionFree").
