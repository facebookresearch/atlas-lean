# A representation of the complex Lie algebra $\mathfrak{sl}_2$ in three operators

The complex Lie algebra $\mathfrak{sl}_2(\mathbb C)$ consists of the traceless $2\times 2$ complex matrices with bracket $[a,b]=ab-ba$. Write $e$ and $f$ for the matrix units in positions $(1,2)$ and $(2,1)$, respectively, and $h=\operatorname{diag}(1,-1)$. A representation on a complex vector space $V$ is specified by the three endomorphisms $E,F,H$ representing $e,f,h$, subject to

$$
[H,E]=2E,\qquad [H,F]=-2F,\qquad [E,F]=H.
$$

## Depends on

- [Lie Module Cat](../../the-linear-category-of-lie-modules/lie-module-cat.md)

## Remarks

For the matrix Lie algebra in arbitrary degree over a commutative ring see [`LieAlgebra.SpecialLinear.sl`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Classical.lean#L92 "LieAlgebra.SpecialLinear.sl"). The three operators of a representation need not form a nonzero triple: they all vanish on the trivial representation.

## Sources

- Pavel Etingof, [*Lie groups and Lie algebras*](https://arxiv.org/pdf/2201.09397v6), arXiv:2201.09397v6, §11.1, Definition 11.1, p. 59, and §11.4, opening display, p. 63.
- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, AMS (2011), §2.15, opening of Problem 2.15.1, p. 37.
- P. Etingof et al., [*Introduction to representation theory*](https://arxiv.org/pdf/0901.0827v5), arXiv:0901.0827v5, §1.14, opening of Problem 1.55, p. 20.
