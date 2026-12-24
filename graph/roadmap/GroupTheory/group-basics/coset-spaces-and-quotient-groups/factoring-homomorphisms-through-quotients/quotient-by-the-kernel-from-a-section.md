# Quotient by the kernel from a choice of lifts

Let $G$ and $H$ be groups and let $\varphi\colon G\to H$ be a group homomorphism. Suppose a function $s\colon H\to G$ satisfies $\varphi(s(h))=h$ for every $h\in H$. The function $s$ need not be a homomorphism.

Write $[g]$ for the coset of $g\in G$ modulo $\ker\varphi$. The group isomorphism

$$
G/\ker\varphi\longrightarrow H,\qquad [g]\longmapsto\varphi(g)
$$

has inverse $h\mapsto[s(h)]$.

## Sources

- The Mathlib Community, *mathlib4*, [`QuotientGroup.quotientKerEquivOfRightInverse`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/QuotientGroup/Basic.lean#L141-L146), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with the induced map on lines 98–103.
