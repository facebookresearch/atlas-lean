# A prime-power criterion for multiplicativity on every pair

Let $A$ be a commutative monoid with zero and unique factorization. Let $B$ be a commutative monoid with zero and let $f:A\to B$ be a function. Assume all four conditions:

- $f(0)=0$;
- for every $x\in A$ and every unit $u\in A$, $f(xu)=f(x)f(u)$;
- for every prime $p\in A$ and natural number $i$, $f(p^i)=f(p)^i$;
- whenever every common divisor of $x,y\in A$ is a unit, $f(xy)=f(x)f(y)$.

Then $f(ab)=f(a)f(b)$ for **all** $a,b\in A$, with no relative-primality condition on the pair. The conclusion is the product identity; no separate hypothesis $f(1)=1$ is imposed.

## Sources

- NIST, *Digital Library of Mathematical Functions*, release 1.2.8 (15 September 2026), [Eqs. (27.3.2), (27.3.9)–(27.3.10)](https://dlmf.nist.gov/27.3), for the distinction between multiplicativity on coprime positive integers and complete multiplicativity, and for their prime-factor formulas. The four-hypothesis criterion for maps of underlying sets of monoids is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [UniqueFactorizationMonoid.multiplicative_of_coprime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/UniqueFactorizationDomain/Multiplicative.lean#L114 "UniqueFactorizationMonoid.multiplicative_of_coprime").
