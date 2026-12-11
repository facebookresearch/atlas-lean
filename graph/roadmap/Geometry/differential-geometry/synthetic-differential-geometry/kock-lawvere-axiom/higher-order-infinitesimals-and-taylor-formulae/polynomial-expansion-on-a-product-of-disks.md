# Polynomial expansion on a product of higher-order infinitesimal disks

Let $R$ be a commutative $\mathbb Q$-algebra object in a cartesian closed category with finite
limits. Assume the higher-order Kock–Lawvere axiom $1'$ for the one-variable disks
$D_j=\{d\in R\mid d^{j+1}=0\}$. Fix $n\geq 1$ and nonnegative integers
$k_1,\ldots,k_n$, and put $P=D_{k_1}\times\cdots\times D_{k_n}$.

For every parameter object $T$ and map $F:T\times P\to R$, there is exactly one family of
coefficient maps $c_\alpha:T\to R$, indexed by integer tuples $0\leq\alpha_i\leq k_i$,
for which the following identity holds on $T\times P$:

$$
F(t,d_1,\ldots,d_n)=\sum_{\alpha}c_\alpha(t)\,d_1^{\alpha_1}\cdots d_n^{\alpha_n}.
$$

The degree bound is separate for each variable. If $k_i=0$, that disk is $\{0\}$ and
only exponent zero occurs in that variable.

Source: Anders Kock, [*Synthetic Differential Geometry*, 2nd ed.](https://users-math.au.dk/kock/sdg99.pdf#page=28),
§I.5, standing assumptions and Proposition 5.1, pp. 15–16.

## Depends on

- [Higher-order infinitesimal objects](higher-order-infinitesimals.md)
- [The Kock–Lawvere axiom for a higher-order disk](kock-lawvere-axiom-for-d-k.md)

## Proof depends on
