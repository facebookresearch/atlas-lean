# Strict positivity of a matrix is positive definiteness

Let $I$ be a finite index set with decidable equality, possibly empty, and let $M$ be an $I \times I$ matrix over
$\mathbb K=\mathbb R$ or $\mathbb C$. Order matrices by $A \le B$ when $B-A$ is positive semidefinite, meaning that
it is Hermitian and $x^*(B-A)x \ge 0$ for every $x \in \mathbb K^I$. Here $x^*$ is the conjugate transpose of $x$.

Then $M$ is strictly positive in this order (that is, $0 \le M$ and $M$ is invertible) if and only if $M$ is
[positive definite](pos-def.md): $M$ is Hermitian and $x^*Mx > 0$ for every nonzero $x \in \mathbb K^I$.

## Sources

- The Mathlib Community, *Mathlib*, [`Matrix.isStrictlyPositive_iff_posDef`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/Order.lean#L171).
