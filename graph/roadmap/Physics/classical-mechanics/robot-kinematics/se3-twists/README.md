# Lie algebra se(3), spatial twists, and the twist Lie bracket

The real matrix Lie algebra $\mathfrak{se}(3)$ consists of the $4\times4$ matrices
$[\mathcal V]=\begin{bmatrix}[\omega]&v\\0&0\end{bmatrix}$ for $\omega,v\in\mathbb R^3$.
Here $[\omega]$ is the skew-symmetric matrix that sends $x$ to $\omega\times x$ under matrix multiplication, and the bracket is the matrix commutator.

## Idea

A twist records angular and linear velocities in that order. The $4\times4$
matrix represents a single twist, whereas the $6\times6$ adjoint-algebra matrix
of a twist represents its bracket with a second twist.

## Statements

- [The matrix Lie algebra se(3)](se3.md)
- [The vee map for se(3)](se3-vee.md)
- [The dimension of se(3)](se3-dimension.md)
- [The space twist of a rigid motion](space-twist.md)
- [The body twist of a rigid motion](body-twist.md)
- [The twist bracket is the matrix commutator](twist-bracket-commutator.md)
- [The adjoint-algebra matrix gives the twist bracket](adjoint-algebra-matrix.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 3.3.2 (twists, pp. 97–101) and Section 8.2.2 (adjoint-algebra matrix, pp. 288–290) (not read; unverified).
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 2, Section 2.3.2 (twists, pp. 39–42) and Section 2.4.2 (spatial and body velocities, pp. 53–56) (not read; unverified).
