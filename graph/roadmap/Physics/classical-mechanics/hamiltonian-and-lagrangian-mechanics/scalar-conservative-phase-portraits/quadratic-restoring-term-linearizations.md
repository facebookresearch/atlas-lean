# Linearizations for $f(x)=x-x^2$

The system $x'=y$, $y'=-x+x^2$ has exactly two equilibria, $(0,0)$ and $(1,0)$. For either equilibrium $(a,0)$ put $u=x-a$, $v=y$. The linearized equations for $(u,v)$ are

$$\begin{array}{c|cc}
a & u' & v'\\\hline
0 & v & -u\\
1 & v & u
\end{array}$$

## Depends on

- [Scalar conservative equation in the position–velocity plane](scalar-conservative-equation.md)
- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md): the linearized equations use the derivative of the vector field at the indicated equilibrium.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12 (December 11, 2026), §8.1.1, Example 8.1.1 and the equilibrium solutions, pp. 352–353; §8.1.2, Example 8.1.2, p. 354, and Figure 8.2, p. 355.
