# Products of coordinate binomial polynomials form an integral basis

Let $S$ be a set and let $X_s$ for $s\in S$ be distinct indeterminates. For each function $\alpha:S\to\mathbb Z_{\ge 0}$ whose support $\{s\in S:\alpha(s)>0\}$ is finite, set

$$P_\alpha=\prod_{s:\alpha(s)>0}\binom{X_s}{\alpha(s)},\qquad \binom{X_s}{k}=\frac{\prod_{j=0}^{k-1}(X_s-j)}{k!}.$$

The empty product is $1$. The family $(P_\alpha)_\alpha$ is a $\mathbb Z$-basis of $\operatorname{Int}(\mathbb Z^S)$: every rational polynomial that takes integer values at every tuple in $\mathbb Z^S$ has a unique finite integral linear combination of these products.

## Depends on

- [Integer-valued rational polynomials in a set of variables](integer-valued-polynomials-on-integer-tuples.md)
- [The binomial coefficient operation on a binomial structure](binomial-coefficient-operation.md)

## Proof depends on

- [Binomial polynomials form an integral basis in one variable](binomial-polynomial-basis.md)

## Sources

- Q. Xantcha, *Polynomiality*, Stockholm University, Research Reports in Mathematics 2009:2 (2009), https://www2.math.su.se/reports/2009/2/2009-2.pdf, Chapter 1, §8, the description of numerical polynomials on p. 18 and Theorem 7 on p. 19.
