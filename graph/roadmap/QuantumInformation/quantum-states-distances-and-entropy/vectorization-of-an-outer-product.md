# Vectorization of an outer product

Let $\Sigma$ and $\Gamma$ be finite sets, and equip $X=\mathbb{C}^{\Sigma}$ and $Y=\mathbb{C}^{\Gamma}$ with their standard bases. Let $\operatorname{vec}:\mathrm{L}(Y,X)\to X\otimes Y$ be the [operator-vector correspondence](operator-vector-correspondence.md) in these bases.

For $u\in X$ and $v\in Y$, write $uv^{\mathsf T}$ for the [linear map](../../Algebra/modules/linear-map.md) from $Y$ to $X$ with matrix entries $u_a v_b$ for $a\in\Sigma$ and $b\in\Gamma$. The transpose does not conjugate $v$. Then

$$
\operatorname{vec}(uv^{\mathsf T})=u\otimes v.
$$

## Depends on

- [Operator-vector correspondence](operator-vector-correspondence.md)
- [Linear map](../../Algebra/modules/linear-map.md)

## Proof depends on

None.

## Sources

- [J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy of 21 March 2019), Chapter 1, equation (1.129) with $\bar v$ as the second vector, p. 23][watrous2018theory] (not read; unverified).

[watrous2018theory]: https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf
