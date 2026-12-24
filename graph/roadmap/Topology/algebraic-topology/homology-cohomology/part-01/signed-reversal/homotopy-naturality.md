# Naturality of the reversal homotopy in the space

Fix a coefficient object $A$ in a preadditive category with coproducts indexed by sets in the universe of the spaces. For each topological space $X$, let $P_X$ be the [chosen homotopy from signed reversal to the identity](homotopy.md) on $C_*(X;A)$.

For every continuous map $f:X\to Y$, the induced map $C_*(f)$ on singular chains commutes with these homotopies. In every degree $n\ge 0$,

$$
P_{Y,n}\circ C_n(f)=C_{n+1}(f)\circ P_{X,n}.
$$

## Sources

- A. Hatcher, *Algebraic Topology*, online edition, proof of Theorem 3.11, pp. 211–212, for an integral chain homotopy on singular simplices. Naturality of the chosen model-simplex fillings is derived here.
