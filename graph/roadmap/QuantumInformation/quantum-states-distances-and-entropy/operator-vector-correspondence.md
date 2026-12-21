# Operator-vector correspondence

Let $X=\mathbb{C}^{\Sigma}$ and $Y=\mathbb{C}^{\Gamma}$ be complex Euclidean spaces with standard bases indexed by the sets $\Sigma$ and $\Gamma$, respectively, denoted by $(e_a)_{a\in\Sigma}$ and $(e_b)_{b\in\Gamma}$. Write $\mathrm{L}(Y,X)$ for the space of [linear operators](../../Algebra/modules/linear-map.md) from $Y$ to $X$. For $a\in\Sigma$ and $b\in\Gamma$, let $E_{a,b}\in\mathrm{L}(Y,X)$ be the matrix unit whose entry in row $a$ and column $b$ is $1$ and whose other entries are $0$.

Assigning to each matrix unit the corresponding elementary tensor,

$$
\operatorname{vec}(E_{a,b})=e_a\otimes e_b
\qquad(a\in\Sigma,\ b\in\Gamma),
$$

and extending linearly gives the *operator-vector correspondence* $\operatorname{vec}:\mathrm{L}(Y,X)\to X\otimes Y$.

## Depends on

- [Linear map](../../Algebra/modules/linear-map.md)

## Proof depends on

None.

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Chapter 1, equations (1.127)–(1.128), p. 23. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- Version read: the author's online copy at the link above (PDF of 21 March 2019), SHA-256 c8f30116586435fc265273b09ca2d63f4912a5d4b8901db1ada84b03373c6325.
