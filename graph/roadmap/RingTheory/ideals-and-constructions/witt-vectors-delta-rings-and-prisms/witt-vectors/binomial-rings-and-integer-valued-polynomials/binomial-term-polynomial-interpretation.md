# Binomial terms give integer-valued rational polynomials

Let $k$ be a nonnegative integer, and let $t$ be a finite term in $X_1,\ldots,X_k$ built from the variables and $0,1$ by addition, negation, multiplication, and unary operations $u\mapsto\binom{u}{n}$ with fixed nonnegative integer indices $n$. For each such $n$, define the polynomial in one indeterminate $U$ by

$$
B_n(U)=\frac{1}{n!}\prod_{j=0}^{n-1}(U-j)\in\mathbb Q[U],
$$

where $B_0(U)=1$ by the empty-product convention. Define $P_t\in\mathbb Q[X_1,\ldots,X_k]$ recursively: use the corresponding indeterminates and constant polynomials for the variables and constants, use the polynomial ring operations for addition, negation, and multiplication, and set $P_{\binom{u}{n}}=B_n(P_u)$ for each binomial subterm with argument $u$.

Then $P_t$ is integer-valued on $\mathbb Z^k$. For each $\mathbf z\in\mathbb Z^k$, its value $P_t(\mathbf z)$ equals the value of $t$ at $\mathbf z$ computed in $\mathbb Z$, where the binomial operation on an integer $a$ is $\binom{a}{n}=B_n(a)$, also for $a<0$. For $k=0$, the rational polynomial ring is $\mathbb Q$, and the assertion says that the resulting constant is the integer value of the term at the empty tuple.

## Depends on

- [The binomial coefficient operation on a binomial structure](binomial-coefficient-operation.md)
- [Integer-valued rational polynomials in a set of variables](integer-valued-polynomials-on-integer-tuples.md)

## Proof depends on

- [Binomial polynomials form an integral basis in one variable](binomial-polynomial-basis.md)

## Proof

Induct on the term. Variables and constants give integer values and agree with term evaluation, and the three ring operations preserve both properties. Each $B_n$ belongs to the one-variable integer-valued polynomial ring, so if $P_u(\mathbf z)$ is the integer value of $u$ at $\mathbf z$, then $B_n(P_u(\mathbf z))$ is the integer value of $\binom{u}{n}$ there. This handles the binomial step, including nested occurrences.

## Remarks

The citation is to the arXiv preprint version.

## Sources

- Q. R. Xantcha, [*Binomial Rings: Axiomatisation, Transfer and Classification*](https://arxiv.org/pdf/1104.1931v4), arXiv:1104.1931v4 (2017), §1, Definition 1 (p. 4); §2, Lemma 1(a) (p. 6); §3, term algebra and Definition 3 (p. 9), Theorem 4 (p. 10).
