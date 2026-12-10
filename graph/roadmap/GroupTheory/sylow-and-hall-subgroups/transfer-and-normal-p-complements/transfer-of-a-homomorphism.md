# Transfer of a homomorphism to an abelian group

Let $H$ be a subgroup of finite index in a group $G$, and let $\theta:H\to A$ be a homomorphism to an abelian group. The *transfer* of $\theta$ is the homomorphism $V_\theta:G\to A$ given as follows. For each left coset $C$ of $H$, write $t_C\in C$ for its distinguished representative in the fixed transversal used to define $V_\theta$. For $g\in G$, let $gC$ denote the left coset obtained by multiplying $C$ by $g$. Then

$$
V_\theta(g)=\prod_{C\in G/H}\theta\!\left(t_{gC}^{-1}g\,t_C\right).
$$

## Remarks

The source's claims beyond the statement above. In Craven's right-coset convention the transfer “does not depend on the choice of right transversal” (*Finite Group Theory*, §1.3, Theorem 1.19, p. 14). The formula with a specified transversal is [`MonoidHom.transfer_def`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Transfer.lean#L155 "MonoidHom.transfer_def").

## Sources

- David A. Craven, [*Finite Group Theory*](https://web.mat.bham.ac.uk/D.A.Craven/docs/lectures/finitegroups2012.pdf), Hilary Term 2012, §1.3, construction and Theorem 1.19, pp. 13–14 (right cosets, identified with left cosets by inversion).
- Keith Conrad, [*Semidirect Products*](https://kconrad.math.uconn.edu/blurbs/grouptheory/semidirect-product.pdf), Appendix A, April 2026 PDF, Definition A.1, p. 27, for the left-coset convention when the subgroup is abelian in a finite group.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`MonoidHom.transfer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Transfer.lean#L146 "MonoidHom.transfer").
