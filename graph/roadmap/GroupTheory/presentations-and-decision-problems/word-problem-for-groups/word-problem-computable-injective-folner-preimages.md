# Word problem and computable one-to-one Følner preimages

Let $\Gamma$ be a [group](../../group-basics/group.md) with a finite generating set $X$, and let $\pi_\Gamma\colon F_X\to\Gamma$ be the canonical map from the [free group](../../free-groups/free-group.md) on $X$. For an integer $n\ge 1$, a nonempty finite set $\Omega\subseteq\Gamma$ is an $n$-Følner set with respect to $X$ if $|\Omega\setminus x\Omega|/|\Omega|\le 1/n$ for every $x\in X$; write $\mathfrak{Føl}_{\Gamma,X}(n)$ for the family of these sets.

The following are equivalent:

1. $\Gamma$ is [amenable](../../../Geometry/geometric-group-theory/amenable-groups/is-amenable.md) and has [solvable word problem](word-problem-solvable.md).
2. $\Gamma$ is recursively presentable (it has a presentation with finitely many generators and a recursively enumerable set of relators), and there is an [algorithm](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) which, on every integer input $n\ge 1$, returns a finite subset $F\subseteq F_X$ satisfying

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
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

- Prove that if $\Omega\in\mathfrak{Føl}_{\Gamma,X}(n)$ then $|\Omega\setminus x^{-1}\Omega|/|\Omega|\le 1/n$ for every $x\in X$ (used without proof in Cavaleri, 2018, arXiv:1703.04133v2, Section 2, Remark 2.2, citing T. Ceccherini-Silberstein and M. Coornaert, *Cellular automata and groups*, Springer, 2010, and M. Coornaert, *Topological dimension and dynamical systems*, Springer, 2015).
- Prove that $\Omega\in\mathfrak{Føl}_{\Gamma,X}(n)$ if and only if $|\Omega\cap x\Omega|/|\Omega|\ge 1-1/n$ for every $x\in X$ (used without proof in Cavaleri, 2018, arXiv:1703.04133v2, Section 2, Remark 2.2, citing T. Ceccherini-Silberstein and M. Coornaert, *Cellular automata and groups*, Springer, 2010, and M. Coornaert, *Topological dimension and dynamical systems*, Springer, 2015).

## Sources

- M. Cavaleri, "Følner functions and the generic word problem for finitely generated amenable groups", Journal of Algebra 511 (2018), 388–404, https://doi.org/10.1016/j.jalgebra.2018.06.017; arXiv:1703.04133v2, Section 4, Theorem 4.1.
- arXiv:1703.04133v2 (2018), read; published as M. Cavaleri, "Følner functions and the generic word problem for finitely generated amenable groups", Journal of Algebra 511 (2018), 388–404.
