# Rationalization embeds a binomial ring with its binomial operations

Let $A$ be a commutative binomial ring with identity and put $A_{\mathbb Q}=\mathbb Q\otimes_{\mathbb Z}A$. The unital ring map $\iota:A\to A_{\mathbb Q}$ given by $a\mapsto 1\otimes a$ is injective. For every $a\in A$ and every nonnegative integer $n$, it satisfies

$$\iota\left(\binom{a}{n}\right)=\frac{\prod_{j=0}^{n-1}(\iota(a)-j\cdot 1)}{n!}.$$

Here the product at $n=0$ is $1$, and division by $n!$ is scalar multiplication by $1/n!$ in $A_{\mathbb Q}$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Binomial structure from rising factorials](binomial-structure.md)
- [The binomial coefficient operation on a binomial structure](binomial-coefficient-operation.md)

## Proof depends on

None.

## Sources

- Q. Xantcha, *Polynomiality*, Stockholm University, Research Reports in Mathematics 2009:2 (2009), https://www2.math.su.se/reports/2009/2/2009-2.pdf, Chapter 1, §5, Theorem 4, p. 17.
