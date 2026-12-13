# The matrix-exponential problem with constraints

Fix a class $\mathcal E$ of periodic, linear or multiplication constraints. An instance of $\mathrm{MEP}(\mathcal E)$ consists of square matrices $A_1,\ldots,A_k,C$ of a common dimension with real algebraic entries, and a finite set $E\subseteq\mathcal E$ of constraints on $t_1,\ldots,t_k$. It is a yes-instance if there are nonnegative real values of these times satisfying every constraint in $E$ and the ordered equation

$$
\exp(A_1t_1)\cdots\exp(A_kt_k)=C.
$$

An auxiliary time can be introduced with coefficient matrix zero: its exponential is the identity, so the new time may serve as an existential variable in the constraints without changing the matrix product.

## Depends on

- [The matrix-exponential problem](the-matrix-exponential-problem.md)
- [Arithmetic constraints on exponential times](arithmetic-constraints-on-times.md)

## Proof depends on

None.

## Sources

- Joël Ouaknine, Amaury Pouly, João Sousa-Pinto and James Worrell, [*Solvability of Matrix-Exponential Equations*](https://doi.org/10.1145/2933575.2934538), LICS 2016, pp. 798–806; [arXiv:1601.05002v2](https://arxiv.org/abs/1601.05002v2), §5.1, Definition 9 and the following paragraph.
