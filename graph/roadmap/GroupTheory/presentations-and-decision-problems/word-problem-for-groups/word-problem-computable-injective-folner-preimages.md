# Word problem and computable one-to-one Følner preimages

Let $\Gamma$ be a [group](../../group-basics/group.md) with a finite generating set $X$, and let $\pi_\Gamma\colon F_X\to\Gamma$ be the canonical map from the [free group](../../free-groups/free-group.md) on $X$. Write $\mathfrak{Føl}_{\Gamma,X}(n)$ for the family of $n$-Følner sets with respect to $X$.

The following are equivalent:

1. $\Gamma$ is [amenable](../../../Geometry/geometric-group-theory/amenable-groups/is-amenable.md) and has [solvable word problem](word-problem-solvable.md).
2. $\Gamma$ is [recursively presentable](../../orderable-groups/word-problem-for-orderable-groups/is-recursively-presented.md), and there is an [algorithm](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) which, on every input $n\in\mathbb N$, returns a finite subset $F\subseteq F_X$ satisfying

$$
\pi_\Gamma(F)\in\mathfrak{Føl}_{\Gamma,X}(n)
\qquad\text{and}\qquad
|F|=|\pi_\Gamma(F)|.
$$

## Depends on

- [Free group](../../free-groups/free-group.md)
- [Group](../../group-basics/group.md)
- [Amenable group](../../../Geometry/geometric-group-theory/amenable-groups/is-amenable.md)
- [Solvable word problem](word-problem-solvable.md)
- [Recursively presented group](../../orderable-groups/word-problem-for-orderable-groups/is-recursively-presented.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Expansion

- Prove that if $\Omega\in\mathfrak{Føl}_{\Gamma,X}(n)$ then $|\Omega\setminus x^{-1}\Omega|/|\Omega|\le 1/n$ for every $x\in X$ (used without proof in Cavaleri, arXiv:1703.04133v2, Section 2, Remark 2.2).
- Prove that $\Omega\in\mathfrak{Føl}_{\Gamma,X}(n)$ if and only if $|\Omega\cap x\Omega|/|\Omega|\ge 1-1/n$ for every $x\in X$ (used without proof in Cavaleri, arXiv:1703.04133v2, Section 2, Remark 2.2).
- Define the family $\mathfrak{Føl}_{\Gamma,X}(n)$ of $n$-Følner sets of $\Gamma$ with respect to $X$ (Cavaleri, arXiv:1703.04133v2, Section 1, display (1)).

## Sources

- M. Cavaleri, "Følner functions and the generic word problem for finitely generated amenable groups", Journal of Algebra 511 (2018), 388–404, https://doi.org/10.1016/j.jalgebra.2018.06.017; arXiv:1703.04133v2, Section 4, Theorem 4.1.
