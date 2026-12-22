# Lipschitz group and twisted adjoint action

The Clifford (or Lipschitz) group consists of the invertible elements of a Clifford algebra whose grade-twisted conjugation stabilizes the vector subspace, defining the twisted adjoint action on vectors.

Let $K$ be a field with $\operatorname{char}(K) \ne 2$, let $(V, Q)$ be a finite-dimensional quadratic space over $K$, and let $\alpha$ denote the grade involution on $C\ell(V, Q)$ ($\alpha(v) = -v$ for $v \in V$).

1. **Lipschitz (Clifford) group:** The **Lipschitz group** (also called the **Clifford group**) of $(V, Q)$ is the subgroup of units

$$
\Gamma(V, Q) = \bigl\{x \in C\ell(V, Q)^\times : \alpha(x)\, v\, x^{-1} \in V \text{ for all } v \in V\bigr\}.
$$

Its **even Lipschitz subgroup** is $\Gamma^+(V, Q) = \Gamma(V, Q) \cap C\ell^+(V, Q)$.

2. **Twisted adjoint representation:** For each $x \in \Gamma(V, Q)$, the linear endomorphism $\widetilde{\operatorname{Ad}}_x : V \to V$ is defined by

$$
\widetilde{\operatorname{Ad}}_x(v) = \alpha(x)\, v\, x^{-1} \qquad (v \in V).
$$

Because $\alpha$ is an algebra automorphism, $\widetilde{\operatorname{Ad}}_{xy} = \widetilde{\operatorname{Ad}}_x \circ \widetilde{\operatorname{Ad}}_y$, making $\widetilde{\operatorname{Ad}} : \Gamma(V, Q) \to \mathrm{GL}(V)$ a group homomorphism.

## Depends on

- [Grade Involution even Odd](../../../multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/graded-tensor-algebras/grade-involution-even-odd.md)

## Proof depends on

- [Grade Involution even Odd](../../../multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/graded-tensor-algebras/grade-involution-even-odd.md)

## Sources

- T. Y. Lam, [*Introduction to Quadratic Forms over Fields*](https://doi.org/10.1090/gsm/067), Graduate Studies in Mathematics 67, AMS, 2005, Ch. 5 (Clifford algebras).
- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. I (pp. 7–76).
- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 17 (pp. 219–230).
