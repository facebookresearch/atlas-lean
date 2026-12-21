# Resolvent transform of a measure

Let $K$ be a normed field with a measurable structure, let $A$ be a normed ring with normed algebra structures over both $K$ and $\mathbb R$, and let $\mu$ be a measure on $K$. Its resolvent transform sends $a\in A$ to the Bochner integral over $x\in K$ of the ring inverse of $x1_A-a$, where $x1_A$ denotes the scalar image of $x$. The ring inverse is zero at a nonunit. Mathlib’s integral is zero if the integrand is not integrable or the target is not complete; for the zero measure the transform is zero.

## Idea

For $K=A=\mathbb R$ with the usual Borel sets, take the unit point mass at $t\in\mathbb R$. Its transform at $a\in\mathbb R$ is $(t-a)^{-1}$, with value zero at $a=t$. The point mass fixes the integration variable, leaving the algebra argument free to vary.

## Statements

- [Integrating the algebra resolvent against a scalar measure](integrating-the-algebra-resolvent-against-a-scal.md)
