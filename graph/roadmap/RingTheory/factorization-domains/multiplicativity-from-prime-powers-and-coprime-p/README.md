# Multiplicativity from prime powers and coprime pairs

Let $M$ be a commutative monoid with zero and unique factorization, $N$ a commutative monoid with zero, and $f:M\to N$. Assume $f(0)=0$; $f(xu)=f(x)f(u)$ for every unit $u$ and every $x$; $f(p^n)=f(p)^n$ for each prime $p$ and every natural $n$; and $f(xy)=f(x)f(y)$ whenever every common divisor of $x,y$ is a unit. Then $f(ab)=f(a)f(b)$ for all $a,b\in M$.

## Idea

Split the elements into prime-power parts. The coprime rule combines distinct primes, while the prime-power hypothesis handles the overlap when the same prime occurs in both elements.

## Statements

- [Extending the product rule to arbitrary elements (`UniqueFactorizationMonoid.multiplicative_of_coprime`)](extending-the-product-rule-to-arbitrary-elements.md)
