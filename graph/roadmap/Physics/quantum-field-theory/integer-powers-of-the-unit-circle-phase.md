# Integer powers of the unit-circle phase

Let $u(t)=\exp(it)$ be the point of the complex unit circle at angle $t\in\mathbb R$. For every $n\in\mathbb Z$,

$$
u(nt)=u(t)^n.
$$

Here $nt$ is integer scalar multiplication on the real line. The power on the right is taken in the circle group, with zeroth power $1$ and negative powers defined using inversion.

## Sources

- Mathlib, [`Circle.exp_zsmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Circle.lean#L151), with the complex value of the circle exponential given by [`Circle.coe_exp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Circle.lean#L128-L129).
