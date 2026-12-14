# Thérien–Wilke theorem: two-variable logic on words equals DA

A regular language is definable in first-order logic with two variables over finite words exactly when its syntactic monoid lies in the variety DA, exactly when it is definable at the level Sigma two intersect Pi two.

**Theorem (Thérien and Wilke, 1998).** For a language $L \subseteq \Sigma^{\ast}$ over a finite alphabet, view words as finite linear orders with unary letter predicates. Let $\mathrm{FO}^2[<]$ be first-order logic with $<$ using only two variable names (reused arbitrarily), and $\Sigma_2$ (resp. $\Pi_2$) the sentences in prenex form with quantifier prefix $\exists^{\ast}\forall^{\ast}$ (resp. $\forall^{\ast}\exists^{\ast}$). A finite monoid $M$ belongs to $\mathbf{DA}$ if every regular $\mathcal{D}$-class of $M$ (one containing an idempotent) is an aperiodic subsemigroup. The following are equivalent: (i) $L$ is definable by an $\mathrm{FO}^2[<]$ sentence; (ii) $L$ is regular and its syntactic monoid is in $\mathbf{DA}$; (iii) $L$ is definable both by a $\Sigma_2$ sentence and by a $\Pi_2$ sentence.

## Expansion

(i) implies (ii): an Ehrenfeucht–Fraïssé game for two pebbles shows that $\mathrm{FO}^2$-definable languages are closed under the operations characterizing $\mathbf{DA}$, and that the syntactic monoid satisfies the identities of $\mathbf{DA}$. (ii) implies (i): every language recognized by a monoid in $\mathbf{DA}$ is a finite Boolean combination of unambiguous products $\Sigma_0^{\ast} a_1 \Sigma_1^{\ast} \cdots a_k \Sigma_k^{\ast}$ (Schützenberger), which can be expressed with two variables by successively locating the first or last occurrence of each marker letter. The equivalence with $\Sigma_2 \cap \Pi_2$ uses the Pin–Weil characterization of $\Sigma_2$ by polynomial closure and the identities of $\mathbf{DA}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Green's relations and the variety DA of finite monoids
- Ehrenfeucht–Fraïssé games for two-variable logic
- Unambiguous products and Schützenberger's characterization of DA

## Depends on

- [First-order definable word languages are exactly the star-free languages](../varieties-and-algebraic-characterizations/first-order-definable-languages-are-star-free.md)
- [Eilenberg's variety theorem](../varieties-and-algebraic-characterizations/eilenberg-s-variety-theorem.md)
- [Aperiodic finite monoids](../varieties-and-algebraic-characterizations/aperiodic-finite-monoids.md)

## Proof depends on

- [First-order definable word languages are exactly the star-free languages](../varieties-and-algebraic-characterizations/first-order-definable-languages-are-star-free.md)
- [Eilenberg's variety theorem](../varieties-and-algebraic-characterizations/eilenberg-s-variety-theorem.md)
- [Aperiodic finite monoids](../varieties-and-algebraic-characterizations/aperiodic-finite-monoids.md)

## Sources

- D. Thérien and T. Wilke, "Over words, two variables are as powerful as one quantifier alternation", in *Proceedings of the 30th Annual ACM Symposium on Theory of Computing* (STOC 1998), 234–240, [https://doi.org/10.1145/276698.276749](https://doi.org/10.1145/276698.276749) (main theorem).
