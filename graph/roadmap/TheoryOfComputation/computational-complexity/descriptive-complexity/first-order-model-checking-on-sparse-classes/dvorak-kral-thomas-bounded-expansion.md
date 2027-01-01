# Dvořák–Kráľ–Thomas FO model checking on bounded expansion

On every class of graphs of bounded expansion, each fixed first-order property can be decided in linear time, extending linear-time first-order model checking from bounded degree and excluded minors to sparse classes defined by shallow minors.

**Theorem (Dvořák, Kráľ and Thomas, 2013).** A class $\mathcal C$ of finite graphs has bounded expansion if there is a function $f$ such that for every $r \ge 0$, every graph $H$ that is an $r$-shallow minor of a member of $\mathcal C$ (obtained by contracting disjoint connected subgraphs of radius at most $r$ and deleting vertices and edges) satisfies $|E(H)| \le f(r) \, |V(H)|$. For every class $\mathcal C$ of bounded expansion and every first-order sentence $\varphi$ in the language of graphs, there is an algorithm deciding, for $G \in \mathcal C$, whether $G \models \varphi$ in time $O(|V(G)|)$, where the constant depends on $\varphi$ and $\mathcal C$.

## Expansion

The proof orients the input graph with bounded out-degree, which is possible in linear time on classes of bounded expansion, and repeatedly augments the orientation with transitive and fraternal edges, each new edge typed by colours recording how it arose; bounded expansion guarantees that the augmented orientations still have bounded out-degree. The original graph need not have bounded degree (stars have bounded expansion), and the augmentation does not make it so; instead quantifiers are eliminated one by one over the typed structures with bounded out-degree orientations, by expressing each quantified formula through local constraints along short directed paths, so that each elimination step is linear.

Key unstated prerequisites needed before this node is ready for formalization:

- Low out-degree orientations of graphs in classes of bounded expansion
- Transitive and fraternal augmentations with typed edges
- Quantifier elimination over bounded out-degree typed structures

## Depends on

- [Bounded expansion via shallow topological minors](../../../../GraphTheory/graph-families-and-operations/logical-structure-of-graph-classes/flip-width-containments/shallow-topological-density.md)

## Proof depends on

- [Bounded expansion via shallow topological minors](../../../../GraphTheory/graph-families-and-operations/logical-structure-of-graph-classes/flip-width-containments/shallow-topological-density.md)

## Sources

- Z. Dvořák, D. Kráľ and R. Thomas, "Testing first-order properties for subclasses of sparse graphs", Journal of the ACM 60(5) (2013), Article 36, [doi:10.1145/2499483](https://doi.org/10.1145/2499483) (main theorem).
