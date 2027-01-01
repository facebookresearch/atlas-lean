# Signed vertex reversal is chain homotopic to the identity

Let $X$ be a topological space and $A$ an object of a preadditive category with coproducts indexed by sets in the universe of $X$. Write $T_X$ for [signed reversal](chain-map.md) on the singular chains $C_*(X;A)$, with boundary $\partial$.

There is a chain homotopy $P_X$ from $T_X$ to the identity. Its components $P_{X,n}:C_n(X;A)\to C_{n+1}(X;A)$ satisfy

$$
T_{X,n}-\mathrm{id}=\partial P_{X,n}+P_{X,n-1}\partial
$$

for $n\ge 0$, with the second term zero in degree zero.

## Sources

- A. Hatcher, *Algebraic Topology*, online edition, proof of Theorem 3.11, pp. 210–212, for integral singular chains. The construction for preadditive coefficients by filling cycles on simplices is derived here.
