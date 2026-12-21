# Poncelet–Steiner theorem

Let $S$ be a finite set of at least two distinct points in the Euclidean plane. Every point in its straightedge-and-compass closure $C(S)$ is obtainable using an unmarked straightedge alone, provided that one circle of positive radius and its center are supplied in addition to $S$.

For a supplied circle $\Gamma$ with center $o$, take $P=S\cup\{o\}$ as the initial marks in the straightedge stages. For each point of $C(S)$ and every admissible choice of the four auxiliary points, the target must occur among the marks at a finite stage. This does not require recognizing it there.

Only the supplied circle may be intersected by constructed lines. A simulated circle is represented by its center and a point on it, not drawn. The assertion does not concern a bare straightedge or a circle whose center is unknown.

## Depends on

- [Straightedge-and-compass point constructions](../straightedge-and-compass-constructions/straightedge-and-compass-closure.md)
- [Straightedge stages with a supplied circle](straightedge-stages-with-a-supplied-circle.md)

## Proof depends on

- [Straightedge constructibility and dense obstructions](straightedge-construction-and-dense-obstructions.md)
- [Constructible points as the least closed set](../straightedge-and-compass-constructions/mem-constructible-points-iff-and-inducti.md)

## Expansion

- Work in an arbitrary dense set containing $S$ and $o$ that is closed under the straightedge rules for $\Gamma$. Specify how to choose auxiliary points in nonempty open regions and verify that each geometric case has admissible choices. Do not replace these choices by a deterministic construction from the center and one point on a diameter.
- Separate the simulations of a line meeting an encoded circle and of two encoded circles meeting. In each, obtain every required intersection and handle tangencies, exceptional alignments and coincident curves under the finite-intersection convention of $C(S)$.
- Use the least-closed-set characterization to pass from the marking rules to all of $C(S)$. Apply the dense obstruction criterion to conclude finite occurrence for each admissible quadruple.

## Sources

- Arseniy Akopyan and Roman Fedorov, [*Two circles and only a straightedge*](https://arxiv.org/abs/1709.02562v2), *Proceedings of the American Mathematical Society* 147 (2019), 91–102, arXiv v2 of December 25, 2017, §1, p. 1, for the theorem and the representation of circles, §2, pp. 2–3, and §5, pp. 9–10, for the construction model.
- Vladimir Uspenskiy and Alexander Shen, [*Algorithms and Geometric Constructions*](https://arxiv.org/abs/1805.12579v1), arXiv v1, May 31, 2018, §§4–5, pp. 8–17, for comparison with requests for points in open sets in a full-information game. This preprint is not used to establish the theorem.
- Anton Petrunin, [*Euclidean plane and its relatives: a minimalist introduction*](https://arxiv.org/abs/1302.1630v25), arXiv v25, July 7, 2025, Chapter 19, §F, pp. 163–164, for the comparison of construction tools.
