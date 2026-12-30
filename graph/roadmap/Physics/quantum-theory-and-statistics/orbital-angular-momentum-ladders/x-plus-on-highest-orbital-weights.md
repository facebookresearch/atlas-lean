# Multiplication by $x_+$ raises the highest orbital weight

For $x\in\mathbb R^3$ put $x_+=x_1+i x_2$. In units $\hbar=1$ write $L=-i x\times\nabla$, $L^2=L_1^2+L_2^2+L_3^2$ and $L_+=L_1+iL_2$.

Let $\ell$ be a nonnegative integer and $\psi(x)=P(x)e^{-|x|^2/2}$ for a complex polynomial $P$. Suppose $\psi\in\mathcal H_{\ell,\ell}$, meaning $L_3\psi=\ell\psi$ and $L^2\psi=\ell(\ell+1)\psi$. No normalization of $\psi$ is required. Then $\phi=x_+\psi$ belongs to $\mathcal H_{\ell+1,\ell+1}$ and is annihilated by $L_+$:

$$
L_3\phi=(\ell+1)\phi,\qquad
L^2\phi=(\ell+1)(\ell+2)\phi,\qquad
L_+\phi=0.
$$

## Depends on

- [Orbital weights on polynomial Gaussians](orbital-weights-on-polynomial-gaussians.md)

## Proof depends on

- [Shifts and norms on a joint orbital weight](shifts-and-norms-on-a-joint-orbital-weight.md): the raising operator at the top weight of a unit vector.
- [Commutators of $x_+ = x_1 + i x_2$ with orbital angular momentum](x-plus-orbital-angular-momentum-commutators.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=224), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §8.1, p. 208, momentum after (8.4); §8.2, pp. 210–212, (8.18), (8.22), (8.25)–(8.26), (8.29) at unit norm, and the $x_+$ case of (8.31) and the implication immediately following it.
