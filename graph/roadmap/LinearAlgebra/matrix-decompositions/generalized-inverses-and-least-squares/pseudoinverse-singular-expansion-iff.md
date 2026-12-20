# Pseudoinverse from a singular value expansion

Suppose $T:E\to F$ admits the finite
expansion $Tv=\sum_i s_i\langle e_i,v\rangle f_i$ using orthonormal families $(e_i)$ and $(f_i)$
and positive real coefficients $s_i$. The inner product is linear in the second argument.
For $w\in F$, a vector $x\in E$ lies in $(\ker T)^\perp$ and has residual $w-Tx$ orthogonal
to the range of $T$ if and only if $x=\sum_i s_i^{-1}\langle f_i,w\rangle e_i$.

## Sources

- S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, §7E, 7.75, equations 7.76 and 7.78, p. 275 (https://linear.axler.net/LADR4e.pdf), for nonzero finite-dimensional real or complex spaces (chapter assumptions, p. 227). Arbitrary ambient dimensions, including zero, with a given finite expansion are derived here.
- S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, §6C, definition 6.68, p. 221 (https://linear.axler.net/LADR4e.pdf), for the pseudoinverse $T^\dagger$. This is the expansion that underlies the Moore–Penrose pseudoinverse.
