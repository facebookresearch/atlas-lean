# Strict total curvature bound for a closed polygon in a ball

Let $n\ge 1$ and $m\ge 2$ be integers, $o\in\mathbb R^n$, and $R>0$. Let $p_0,\ldots,p_{m-1}$ be a cyclic list of vertices with $\|p_i-o\|\le R$ and $p_i\ne p_{i+1}$ for $0\le i<m$, with indices taken modulo $m$. Other repetitions are allowed. Using the Euclidean norm and inner product, put $u_i=(p_{i+1}-p_i)/\|p_{i+1}-p_i\|$. The length is $L=\sum_{i=0}^{m-1}\|p_{i+1}-p_i\|$, and the total unsigned turn is $\Phi=\sum_{i=0}^{m-1}\arccos\langle u_{i-1},u_i\rangle$, with each angle in $[0,\pi]$. Then $L<R\Phi$.

## Depends on

- [Bending along arcs and across joints](joints.md)

## Proof depends on

None.

## Sources

- Anton Petrunin and Sergio Zamora Barrera, *What is differential geometry? Curves and surfaces*, arXiv:2012.11814v7 (2025), §4E, Theorem 4.9 and its proof, p. 45. The triangle comparison is strict at a positive turn; a nonconstant closed polygon has at least one such turn.
