# The signed reversal chain map

Let $A$ be an object of a preadditive category with coproducts indexed by sets in the universe of the spaces. For a space $X$ and $n\ge 0$, write $\iota_s:A\to C_n(X;A)$ for the inclusion of the summand indexed by a singular simplex $s:\Delta^n\to X$. Write $\bar s$ for its composite with the affine map taking vertex $i$ to vertex $n-i$.

The maps $T_{X,n}$ given by

$$
T_{X,n}\circ\iota_s=(-1)^{n(n+1)/2}\,\iota_{\bar s}
$$

form a chain map on the singular chains of $X$, natural in $X$.

## Sources

- A. Hatcher, *Algebraic Topology*, online edition, proof of Theorem 3.11, pp. 210–211, for integral chains. The construction in a preadditive coefficient category admitting the required coproducts is derived here.
