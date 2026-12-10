# Order of the special linear group over a finite field

Let $F$ be a finite field with $q$ elements and $n$ a positive integer. The number of $n\times n$ matrices over $F$ of determinant $1$ is

$$
\bigl|\mathrm{SL}_n(F)\bigr|=\frac{\displaystyle\prod_{i=0}^{n-1}(q^n-q^i)}{q-1}.
$$

## Sources

- Peter J. Cameron, [*Classical Groups*, Chapter 2](https://webspace.maths.qmul.ac.uk/p.j.cameron/class_gps/ch2.pdf), University of London course A31 (2000), §2.1, Theorems 2.2(a) and 2.3(a), pp. 15–16 (the latter divides the former count by $q-1$).
- The Mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Matrix.card_SL_field`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Card.lean#L129 "Matrix.card_SL_field").
