# Circuit size from coordinate generators

Let $m\ge 1$ and $f:\{0,1\}^m\to\{0,1\}$. In the cube $V=\{0,1\}^m$, take exactly the coordinate sets $X_j=\{w\in V:w_j=1\}$ for $1\le j\le m$. Then

$$
D(f^{-1}(1)\mid\{X_1,\ldots,X_m\})
=\min\{|C|: C\text{ is a Boolean circuit computing }f\}.
$$

The circuit inputs are the $m$ variables. Only binary AND, binary OR and unary NOT are gates, and $|C|$ counts those gates, not input wires. In particular a coordinate projection has size zero.

## Depends on

- [Discrete complexity of a set](discrete-complexity-of-a-set.md)
- [Boolean gates](../../boolean-circuits/boolean-gate.md)

## Proof depends on

None.

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, [“NP-Hardness of Circuit Minimization for Multi-Output Functions”](https://doi.org/10.4230/LIPIcs.CCC.2020.22), CCC 2020, §1.1.1, pp. 22:3–4 (gate basis and the coordinate-set example).
