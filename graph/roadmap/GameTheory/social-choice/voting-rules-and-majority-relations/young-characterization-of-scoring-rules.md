# Young: characterization of scoring rules

A social choice correspondence on variable electorates is a composition of positional scoring rules if and only if it is anonymous, neutral and consistent, and a single scoring rule exactly when it is moreover continuous.

**Theorem (Young, 1975).** Let $A$ be a finite set of $m \ge 2$ alternatives and let $f$ map each finite profile of strict rankings of $A$ (any finite number of voters) to a nonempty subset of $A$. $f$ is anonymous if it depends only on the number of voters with each ranking, neutral if it commutes with permutations of $A$, consistent if for profiles $\pi_1, \pi_2$ on disjoint electorates with $f(\pi_1) \cap f(\pi_2) \ne \emptyset$ one has $f(\pi_1 + \pi_2) = f(\pi_1) \cap f(\pi_2)$, and continuous if, whenever $f(\pi_1) = \{a\}$ is a single alternative, for every profile $\pi_2$ there is an integer $k_0$ with $f(k \pi_1 + \pi_2) = \{a\}$ for all $k \ge k_0$, where $k\pi_1$ is $k$ disjoint copies of the electorate of $\pi_1$. This is Young's continuity (Archimedean) axiom; it constrains only profiles $\pi_1$ with a unique winner, and every scoring rule satisfies it because the scores of $k\pi_1 + \pi_2$ are $k$ times those of $\pi_1$ plus those of $\pi_2$. Then $f$ is anonymous, neutral, consistent and continuous if and only if there is a scoring vector $s \in \mathbb R^m$ such that $f(\pi)$ is the set of alternatives maximizing $\sum_{\text{voters}} s_{\mathrm{rank}(a)}$. Without continuity, anonymous, neutral and consistent correspondences are exactly the composite scoring rules, which break ties among the maximizers of one scoring vector by a sequence of further scoring vectors.

## Expansion

Anonymity and neutrality allow representing $f$ through the vector of counts of rankings, and consistency implies that the set of count vectors for which a given alternative is selected is a convex cone intersected with the integer lattice. A separating-hyperplane argument, using neutrality to make the separating functionals depend only on positions, yields scoring vectors; continuity ensures a single vector suffices, and otherwise lexicographic sequences of vectors arise.

Key unstated prerequisites needed before this node is ready for formalization:

- Positional scoring rules and their composition by lexicographic tie-breaking
- Separating hyperplane arguments for consistent choice correspondences on count vectors
- The exact statement of Young's continuity axiom for correspondences, including its treatment of tied winners, as given in the source

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Peyton Young, "Social choice scoring functions", SIAM Journal on Applied Mathematics 28(4) (1975), 824–838, [https://doi.org/10.1137/0128067](https://doi.org/10.1137/0128067) (main theorem).
