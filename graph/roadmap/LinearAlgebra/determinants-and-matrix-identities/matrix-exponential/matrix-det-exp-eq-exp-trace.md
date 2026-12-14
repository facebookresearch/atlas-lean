# Determinant of the matrix exponential

For every complex square matrix $A$ indexed by a
finite set, $\det(e^A) = e^{\operatorname{tr} A}$, where $e^A$ is the matrix exponential. This
identity is sometimes called Jacobi's formula.

Proof: the three cases of B. C. Hall, An Elementary Introduction to Groups and Representations,
https://arxiv.org/abs/math-ph/0005032, Theorem 3.10. The Jordan-Chevalley decomposition writes
$A = N + S$ with $N$ nilpotent, $S$ semisimple and $NS = SN$, so $e^A = e^N e^S$. Diagonalizing
$S$ gives $\det(e^S) = e^{\operatorname{tr} S}$. For the nilpotent part, where Hall uses a
strictly upper-triangular form, $e^N - I$ is nilpotent, so $\det(e^N) = 1$, while
$\operatorname{tr} N = 0$.

## When does a real matrix have a real logarithm?

The determinant gives a necessary condition: for real $X$, $\det(e^X)=e^{\operatorname{tr}X}>0$. It cannot distinguish $-I_2$ from $J=\left(\begin{smallmatrix}-1&1\\0&-1\end{smallmatrix}\right)$: both have determinant one and the same eigenvalues. Yet $-I_2$ is the exponential of $\left(\begin{smallmatrix}0&-\pi\\\pi&0\end{smallmatrix}\right)$. A logarithm of $J$ would commute with $J$, so over the reals it would have the form $\left(\begin{smallmatrix}a&b\\0&a\end{smallmatrix}\right)$. Its exponential has positive diagonal $e^a$, not $-1$.

The distinction is the **size** of the Jordan blocks. An invertible real matrix has a real logarithm exactly when, for each negative real eigenvalue and each size, its Jordan blocks of that size occur an even number of times. Indeed, on a block $\mu I+N$, exponentiation preserves the chain length: $e^N-I$ is $N$ times an invertible polynomial in $N$ with constant term one. Branches above a negative eigenvalue are nonreal and occur in conjugate pairs for a real logarithm. Conversely, write a block as $\lambda(I+N/\lambda)$. The nilpotent part has the finite logarithm $\log(I+N/\lambda)$. For $\lambda>0$ add the real scalar $\log\lambda$; for a nonreal pair take conjugate scalar logarithms. Two identical negative blocks are the realification of one complex block: a scalar logarithm $\log|\lambda|+i\pi$ on it gives a real logarithm on the pair. Thus even total algebraic multiplicity alone does not suffice.

## Sources

- B. C. Hall, Lie Groups, Lie Algebras, and Representations, 2nd ed., Springer (2015), Proposition 2.23.
- Frédéric Paulin, [*Cours d’agrégation : algèbre et géométrie euclidienne et hermitienne*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=134), 2025–2026, exercise E.47(2–3) and its solution, pp. 134, 148–149 (real logarithms and negative Jordan blocks).
