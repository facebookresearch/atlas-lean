# Characters of direct sums and tensor products for $\mathfrak{sl}_2$

Let $V,W$ be finite-dimensional complex $\mathfrak{sl}_2$-modules. Use the componentwise action on $V\oplus W$ and the tensor action $X(v\otimes w)=(Xv)\otimes w+v\otimes(Xw)$ for $X\in\mathfrak{sl}_2(\mathbb C)$. Their characters satisfy

$$
\chi_{V\oplus W}=\chi_V+\chi_W,\qquad \chi_{V\otimes W}=\chi_V\chi_W.
$$

## Depends on

- [The weight character of a finite-dimensional $\mathfrak{sl}_2$-module](weight-character.md)
- [A representation of the complex Lie algebra $\mathfrak{sl}_2$ in three operators](the-three-operators.md)

## Proof depends on

- [Complete reducibility of finite-dimensional complex $\mathfrak{sl}_2$-modules](complete-reducibility.md)

## Remarks

The action on pure tensors is [`TensorProduct.LieModule.lie_tmul_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/TensorProduct.lean#L81 "TensorProduct.LieModule.lie_tmul_right") for general Lie modules; it is not the character identity.

## Sources

- Pavel Etingof, [*Lie groups and Lie algebras*](https://arxiv.org/pdf/2201.09397v6), arXiv:2201.09397v6, §11.4, displays before Theorem 11.18, p. 65, with the actions in §11.1, pp. 59–60.
- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, AMS (2011), §2.14, Definition 2.14.1, p. 37; §2.15, Problem 2.15.1(m), p. 39.
