# Error probability of the matching lattice on random perfect matchings

Let $m \ge 1$, $r \ge 2$ and $1 \le s < m$, and let $\mathfrak M_m$ be the [matching lattice](perfect-matching-function-and-the-matching-lattice.md) with these parameters. For any $\mathcal M_1, \mathcal M_2 \in \mathfrak M_m$, the [error family](monotone-families-legitimate-lattices-and-the-distance-of-a-function.md) $\delta_+(\mathcal M_1, \mathcal M_2)$ satisfies

$$\Pr[\mathrm{E}_+ \in \delta_+(\mathcal M_1, \mathcal M_2)] \le (s!\,r^s)^2 \cdot \frac{(m - s - 1)!}{m!},$$

for the uniformly random perfect matching $\mathrm{E}_+$.

## Depends on

- [Legitimate lattices and the distance of a monotone function](monotone-families-legitimate-lattices-and-the-distance-of-a-function.md)
- [The perfect matching function, the matching lattice and the random test graphs](perfect-matching-function-and-the-matching-lattice.md)

## Proof depends on

- [Closed families of small sets have few minimal members](closed-families-have-few-minimal-members.md)

## Sources

- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Algorithms and Combinatorics 27, Springer (2012), doi:10.1007/978-3-642-24508-4; read in the author copy of Chapter 9, <https://web.vu.lt/mif/s.jukna/boolean/Chapter9.pdf>: Section 9.11.1, Lemma 9.34 and its proof, p. 278: $\delta_+(\mathcal M_1, \mathcal M_2)$ is the union of the sets $\ulcorner E_1 \cup E_2 \urcorner \setminus \ulcorner \mathcal A_1 \cap \mathcal A_2 \urcorner$ over $E_1 \in \min(\mathcal A_1)$ and $E_2 \in \min(\mathcal A_2)$, each of probability $0$ or at most $(m - s - 1)!/m!$, and Lemma 9.32 bounds their number. The lemma's displayed bound prints $(m - s - 1)$ for $(m - s - 1)!$; the factorial is the one of the proof's Case 3 and of its use in Theorem 9.38.
