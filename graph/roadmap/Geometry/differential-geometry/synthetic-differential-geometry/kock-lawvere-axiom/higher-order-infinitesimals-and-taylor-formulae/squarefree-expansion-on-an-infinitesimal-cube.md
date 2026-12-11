# Squarefree polynomial expansion on a first-order infinitesimal cube

Let $R$ be a commutative ring object in a cartesian closed category with finite limits.
Assume the Kock–Lawvere axiom for the disk $D=\{d\in R\mid d^2=0\}$. For a positive
integer $n$, take the cartesian product $D^n$: each coordinate is square-zero, with no
condition imposed on products of distinct coordinates.

For every parameter object $T$ and map $F:T\times D^n\to R$, there is a unique family
of coefficients $a_S:T\to R$, one for each subset $S$ of $\{1,\ldots,n\}$, such that

$$
F(t,d_1,\ldots,d_n)=\sum_{S\subseteq\{1,\ldots,n\}}a_S(t)\prod_{i\in S}d_i.
$$

The empty product is $1$, so $a_{\varnothing}$ is the constant term in the disk coordinates.
The equality is one of maps on $T\times D^n$.

Source: Anders Kock, [*Synthetic Differential Geometry*, 2nd ed.](https://users-math.au.dk/kock/sdg99.pdf#page=24),
§I.4, equation (4.2) and Proposition 4.1, p. 12.

## Depends on

- [The object of first-order infinitesimals](../the-kock-lawvere-axiom/first-order-infinitesimals.md)
- [The Kock–Lawvere axiom](../the-kock-lawvere-axiom/kock-lawvere-axiom.md)

## Proof depends on
