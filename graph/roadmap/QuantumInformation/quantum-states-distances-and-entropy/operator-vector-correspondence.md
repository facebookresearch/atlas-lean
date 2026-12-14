# Operator-vector correspondence

Let $X=\mathbb{C}^{\Sigma}$ and $Y=\mathbb{C}^{\Gamma}$ be complex Euclidean spaces with standard bases indexed by the sets $\Sigma$ and $\Gamma$, respectively, denoted by $(e_a)_{a\in\Sigma}$ and $(e_b)_{b\in\Gamma}$. Write $\mathrm{L}(Y,X)$ for the space of linear operators from $Y$ to $X$. For $a\in\Sigma$ and $b\in\Gamma$, let $E_{a,b}\in\mathrm{L}(Y,X)$ be the matrix unit whose entry in row $a$ and column $b$ is $1$ and whose other entries are $0$.

The *operator-vector correspondence* is the linear mapping

$$
\operatorname{vec}:\mathrm{L}(Y,X)\longrightarrow X\otimes Y
$$

defined on the matrix units by

$$
\operatorname{vec}(E_{a,b})=e_a\otimes e_b
\qquad(a\in\Sigma,\ b\in\Gamma).
$$

## Depends on

None.

## Proof depends on

None; this is a definition.

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Chapter 1, equations (1.127)–(1.128), p. 24. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
