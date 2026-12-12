# Exponentiating a sum of commuting matrices

Let $A$ and $B$ be square matrices on the same finite index set over a complete normed ring that is a normed algebra over $\mathbb Q$. If $AB=BA$, then $\exp(A+B)=\exp(A)\exp(B)$. The entries of the two matrices need not belong to a commutative ring.

## Idea

Commutation lets us collect all words with $j$ copies of $A$ and $k$ copies of $B$ into a single binomial term. Dividing by $(j+k)!$ leaves the coefficient $1/(j!k!)$. Thus grouping the product of the two exponential series by total degree gives the series for $\exp(A+B)$.

The condition is on the matrices, not just their entries. For example, take the real $2\times2$ matrix units $A=E_{12}$ and $B=E_{21}$. Both square to zero, while $(A+B)^2=I$. Every power of $A+B$ has equal diagonal entries, but $(I+A)(I+B)=\exp(A)\exp(B)$ has diagonal entries $2$ and $1$.

## Statements

- [The exponential product law](exponential-product-law.md)
- [Negating the input inverts the exponential](inverse-by-negation.md): applying the product law to $A$ and $-A$ identifies the inverse; over a commutative coefficient ring this gives the usual matrix inverse formula.

## Sources

- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, vol. I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf#page=38), 9 October 2025, §2.1, Proposition 2.5 and its consequence on pp. 38–39 (complex matrices).
