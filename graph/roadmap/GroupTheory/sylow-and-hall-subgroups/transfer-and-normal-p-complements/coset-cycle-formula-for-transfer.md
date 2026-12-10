# Computing transfer by coset cycles

Let $H\le G$ have finite index and let $\theta:H\to A$ be a homomorphism to an abelian group, with transfer $V_\theta$. Fix $g\in G$. Left multiplication by $g$ permutes the left cosets of $H$. For each cycle $O$, let $C_O$ be its distinguished coset in the orbit quotient, $t_O$ the distinguished group representative of $C_O$ in $G/H$, and $m_O$ the period of $C_O$ under left multiplication by $g$. Then

$$
V_\theta(g)=\prod_O\theta\!\left(t_O^{-1}g^{m_O}t_O\right).
$$

## Sources

- David A. Craven, [*Finite Group Theory*](https://web.mat.bham.ac.uk/D.A.Craven/docs/lectures/finitegroups2012.pdf), Hilary Term 2012, §1.3, the cycle calculation immediately before Proposition 1.20 and its formula (iii), p. 15 (in right-coset coordinates).
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Transfer.lean#L159 "MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot").
