# Extending the product rule to arbitrary elements

Let $M$ be a commutative monoid with zero and unique factorization, $N$ a commutative monoid with zero, and $f:M\to N$. Assume $f(0)=0$; $f(xu)=f(x)f(u)$ for every unit $u$ and every $x$; $f(p^n)=f(p)^n$ for each prime $p$ and every natural $n$; and $f(xy)=f(x)f(y)$ whenever every common divisor of $x,y$ is a unit. Then $f(ab)=f(a)f(b)$ for all $a,b\in M$.

## Sources

Source: Mathlib, [`UniqueFactorizationMonoid.multiplicative_of_coprime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/UniqueFactorizationDomain/Multiplicative.lean#L114 "UniqueFactorizationMonoid.multiplicative_of_coprime").
