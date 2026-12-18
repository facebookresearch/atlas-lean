# Two-power equations reduce along a computable embedding

Let $G$ have a fixed presentation with generators $x_i$ indexed by the positive integers, and let $H$ have a fixed finite presentation on a generating set $Y$. Suppose $\phi:G\to H$ is an injective homomorphism and an algorithm, on input $i$, produces a word in $Y$ and its formal inverses representing $\phi(x_i)$. Given three words representing $g_0,g_1,g_2$ in $G$, substituting the image words for the generators and their inverses computes three words in $H$ for which the equation $\phi(g_0)=\phi(g_1)^x\phi(g_2)^y$ has exactly the same solution pairs $(x,y)\in\mathbb{Z}^2$ as $g_0=g_1^x g_2^y$. Thus an algorithm deciding whether such equations have a solution in $H$ would also decide whether they have a solution in $G$.

## Depends on

- [Group](../../../group-basics/group.md)
- [Finitely presented group](../../finite-generation-and-presentation/finitely-presented-group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- O. Bogopolski and A. Ivanov, "Decidability problem for exponential equations in finitely presented groups", Canadian Mathematical Bulletin 66 (2023), 731–748, doi:10.4153/s0008439522000698; arXiv:2105.06842v1, Section 3, proof of Theorem A, pp. 6–7.
