# A positive definite valuation matrix for a complete residue system

Let $R$ be a discrete valuation domain with maximal ideal $M=\pi R$, finite residue field of size $q$ and additive valuation $v$ with $v(\pi)=1$ and $v(0)=\infty$. Let $a_1,\ldots,a_k$ be a complete system of representatives modulo $M^t$, where $t\ge1$ and $k=q^t$. Set $x_i=a_i+\pi^t$ and $f(X)=\prod_{j=1}^k(X-a_j)$.

Each $x_i$ attains the minimum of $v(f(x))$ on $R$, namely $N=\sum_{h=1}^t q^{t-h}$. The matrix $V_{ij}=v(x_i-a_j)$ has finite entries, row sums $N$ and is positive definite over $\mathbb Q$. More precisely, for $z\in\mathbb Q^k$,

$$
z^{\mathsf T}Vz=\sum_{h=1}^t\ \sum_{C\in R/M^h}\left(\sum_{j:\ a_j\bmod M^h=C}z_j\right)^2.
$$

## Depends on

- [Discrete valuation rings](../../../valuation-rings/discrete-valuation-rings/discrete-valuation-ring.md)
- [Rank-one discrete valuations and normalization](../../../valuation-rings/discrete-valuation-rings/discrete-valuations.md) in additive notation.
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Uniformizers for a discrete valuation](../../../valuation-rings/discrete-valuation-rings/uniformizer.md)
- [Positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md) over the rationals with the identity involution.

## Proof depends on

- Each class modulo $M^h$ splits into $q$ classes modulo $M^{h+1}$: multiplication by a uniformizer to the power $h$ identifies $R/M$ with $M^h/M^{h+1}$ as additive groups.
- For $x,a\in R$, the valuation of $x-a$ counts the positive integers $h$ with $x\equiv a\pmod{M^h}$, including the infinite case $x=a$.
- Rearranging a finite double sum groups the pairs of indices by their common residue class.

## Expansion

Check the normalization in the source. Count congruences up to depth $t$ for the lower bound and exclude every deeper coincidence at the proposed test points.

## Sources

- Sophie Frisch, Sarah Nakato and Roswitha Rissner, *Split absolutely irreducible integer-valued polynomials over discrete valuation domains*, DOI 10.1016/j.jalgebra.2022.03.006, for the setting of ordering products.
