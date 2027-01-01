# Forest exploration

Whole-forest breadth-first search puts all roots in the same queue before examining their descendants. The offspring code records steps only while vertices are examined. Its stopped law is distinct from the choice of a particular continuation using independent padding after the queue empties.

- [Breadth-first forest queue and offspring code](offspring-law-under-forest-exploration.md)
- [Queue conservation along successful removals](queue-conservation-along-successful-removals.md)
- [First empty time of a queue with finite batches](first-empty-time-of-a-queue-with-finite-batches.md)
- [Stopped active-queue law for one Galton–Watson tree](single-tree-stopped-active-queue-law.md)
- [Stopped breadth-first code of an ordered Galton–Watson forest](whole-forest-stopped-breadth-first-code.md)
- [Concatenated breadth-first forest codes have independent increments](concatenated-forest-code-increments.md)
- [First-passage levels of a finite forest explored tree by tree](tree-by-tree-forest-first-passage.md)
- [Total size is the first zero in joint breadth-first forest exploration](joint-breadth-first-forest-first-zero.md)
- [Galton–Watson total progeny has the law of the first zero of the offspring walk](galton-watson-total-progeny-first-zero-law.md)
- [Each generation is a finite block of the joint breadth-first order](joint-breadth-first-generation-blocks.md)
- [Single-tree first-passage coding in preorder and breadth-first order](single-tree-first-passage-coding.md)
- [First passage down successive levels of the offspring walk](offspring-walk-passage-time-decomposition.md)

## Sources

- R. van der Hofstad, [*Random Graphs and Complex Networks*, Vol. I](https://doi.org/10.1017/9781316779422), §3.3, pp. 90–92 and §3.5, pp. 97–98. The latter gives the total-progeny hitting-time law for a walk started at $k$.
- J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics 1875, Springer, 2006, [§6.2, Lemma 6.3 and (6.15)–(6.17), pp. 127–128](https://www.cmat.edu.uy/~mordecki/digital-library/Pitman.Volume%201875_2006%20Ecole%20Saint-Flour%20XXXII%20-%202002%20Pitman/08_random_walks_and_random_forests_121-141.pdf#page=7); [March 2005 draft, §6.2, Lemma 3 and (15)–(17), pp. 7–8](https://bibserver.berkeley.edu/csp/march05/006.pdf#page=7). Pitman’s breadth-first variant is tree by tree; his displayed stopped-code law uses depth-first order on the finite-progeny event.
- L. Chaumont, [“Breadth First Search Coding of Multitype Forests with Application to Lamperti Representation”](https://doi.org/10.1007/978-3-319-18585-9_24), Springer, 2015, [author’s chapter](https://chaumont.pages.math.cnrs.fr/rpdfiles/ch7.pdf), §3.1 and §3.4, Theorem 5(2), for the whole-forest order and the stopped-code law.
