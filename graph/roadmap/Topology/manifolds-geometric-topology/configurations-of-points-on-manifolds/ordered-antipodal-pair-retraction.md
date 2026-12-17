# Equivariant retraction onto ordered antipodal pairs

Let $n\geq 1$ be an integer, let $S^n$ be the unit sphere in $\mathbb R^{n+1}$ with Euclidean norm $\lVert\cdot\rVert$, and give $F=\{(x,y)\in S^n\times S^n:x\ne y\}$ the subspace topology. The following formula defines a continuous homotopy $H:[0,1]\times F\to F$:

$$
H_s(x,y)=\left(\frac{x-sy}{\lVert x-sy\rVert},\frac{y-sx}{\lVert y-sx\rVert}\right).
$$

It starts at the identity, ends at $(u,-u)$ with $u=(x-y)/\lVert x-y\rVert$, and fixes each pair $(u,-u)$ with $u\in S^n$ throughout. Moreover, $H_s(y,x)=\tau(H_s(x,y))$ for every $s\in[0,1]$, where $\tau(a,b)=(b,a)$. Thus it is a strong deformation retraction onto the antipodal pairs that commutes with exchange.

## Depends on

- [Unit sphere in Euclidean space](../annulus-theorem/sph.md)

## Proof depends on

None.

## Sources

- Sadok Kallel, "Symmetric products, duality and homological dimension of configuration spaces", Geometry & Topology Monographs 13 (2008), doi:10.2140/gtm.2008.13.499, §2, Example 2.2, p. 507.
