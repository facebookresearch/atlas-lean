# Composition of diffeomorphisms

Let $\mathbb{k}$ be a nontrivially normed field and $n\in\mathbb{N}\cup\{\infty,\omega\}$. Let $M$, $M'$ and $N$ be topological spaces charted on topological spaces $H$, $H'$ and $G$, with models with corners $I$, $I'$ and $J$ on normed $\mathbb{k}$-vector spaces $E$, $E'$ and $F$ with these model spaces. Let $h_1$ be a $C^n$ diffeomorphism from $M$ to $M'$ with respect to $I$ and $I'$, and $h_2$ a $C^n$ diffeomorphism from $M'$ to $N$ with respect to $I'$ and $J$.

Their composite is the $C^n$ diffeomorphism from $M$ to $N$, with respect to $I$ and $J$, whose underlying bijection is $h_2\circ h_1$, with inverse $h_1^{-1}\circ h_2^{-1}$.

## Sources

- Mathlib, [`Diffeomorph.trans`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Diffeomorph.lean#L190 "Diffeomorph.trans").
