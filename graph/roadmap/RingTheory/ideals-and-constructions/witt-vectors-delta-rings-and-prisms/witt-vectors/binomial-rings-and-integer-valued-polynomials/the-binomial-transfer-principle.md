# Integer identities transfer to commutative binomial rings

Let $k$ be a nonnegative integer, and let $s$ and $t$ be finite terms in the variables $X_1,\ldots,X_k$. Terms are built from the variables and the constants $0$ and $1$ using binary addition and multiplication, unary negation, and the unary operations $u\mapsto\binom{u}{n}$, with a fixed nonnegative integer $n$ at each occurrence. These operations may be nested.

Let $R$ be a commutative ring with identity whose additive group is torsion-free. Identify $R$ with its image in $\mathbb Q\otimes_{\mathbb Z}R$, and suppose $R$ is closed under the operations

$$
\binom{r}{n}=\frac{1}{n!}\prod_{j=0}^{n-1}(r-j\cdot 1_R)
\qquad(r\in R,\ n\geq 0).
$$

The empty product gives $\binom{r}{0}=1_R$. Use the same falling-factorial formula over $\mathbb Z$, including for negative integer inputs. If $s(\mathbf z)=t(\mathbf z)$ for every tuple $\mathbf z\in\mathbb Z^k$, then $s(\mathbf a)=t(\mathbf a)$ for every tuple $\mathbf a\in R^k$. When $k=0$, each assertion concerns evaluation at the single empty tuple.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Binomial structure from rising factorials](binomial-structure.md)
- [The binomial coefficient operation on a binomial structure](binomial-coefficient-operation.md)

## Proof depends on

- [Binomial terms give integer-valued rational polynomials](binomial-term-polynomial-interpretation.md)
- [Integer tuples detect equality of integer-valued polynomials](integer-tuples-detect-polynomial-equality.md)
- [The free binomial ring on a set is its integer-valued polynomial ring](free-binomial-ring-on-a-set.md)
- [Unital homomorphisms preserve binomial coefficients](homomorphisms-preserve-binomial-operations.md)

## Proof

Interpret $s$ and $t$ as integer-valued rational polynomials $P_s$ and $P_t$ in $X_1,\ldots,X_k$. Their agreement on every integer tuple gives $P_s=P_t$ as polynomials. The ring of these integer-valued polynomials is the free binomial ring on $X_1,\ldots,X_k$, so for any $\mathbf a=(a_1,\ldots,a_k)\in R^k$ there is a unital evaluation homomorphism sending $X_i$ to $a_i$ for each $i$. It preserves the binomial operations, so it sends $P_s$ and $P_t$ to $s(\mathbf a)$ and $t(\mathbf a)$, respectively. Their equality follows.

## Remarks

The citation is to the arXiv preprint version.

## Sources

- Q. R. Xantcha, [*Binomial Rings: Axiomatisation, Transfer and Classification*](https://arxiv.org/pdf/1104.1931v4), arXiv:1104.1931v4 (2017), §1, Definition 1 (p. 4); §3, term algebra and Definition 3 (p. 9), Theorems 4–5 and the proof of Theorem 5 (p. 10).
