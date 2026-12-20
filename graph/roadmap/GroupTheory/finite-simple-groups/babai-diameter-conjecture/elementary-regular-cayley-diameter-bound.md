# Elementary regular-graph diameter upper bound and cyclic-group sharpness

Every connected $d$-regular finite Cayley graph $\mathrm{Cay}(G, S)$ ($d \ge 1$) satisfies $\mathrm{diam}(\mathrm{Cay}(G, S)) \le \frac{3|G|}{d + 1} - 1$, while cyclic groups $\mathbb{Z}/n\mathbb{Z}$ attain $\mathrm{diam}(\mathbb{Z}/n\mathbb{Z}) = \lfloor n/2 \rfloor = \Theta(|G|)$.

Let $G$ be a finite group of order $|G| \ge 2$ and let $S \subseteq G \setminus \{1\}$ be a symmetric generating set of cardinality $d = |S| \ge 1$. Then the diameter of the $d$-regular connected Cayley graph $\mathrm{Cay}(G, S)$ satisfies

$$\mathrm{diam}\bigl(\mathrm{Cay}(G, S)\bigr) \le \frac{3|G|}{d + 1} - 1.$$

Along a shortest path $v_0, v_1, \dots, v_D$ of length $D = \mathrm{diam}(\mathrm{Cay}(G, S))$, the vertices $v_0, v_3, v_6, \dots, v_{3\lfloor D/3 \rfloor}$ lie at pairwise distance at least $3$, so their closed $1$-balls of size $d + 1$ are pairwise disjoint in $G$, yielding $(\lfloor D/3 \rfloor + 1)(d + 1) \le |G|$ and hence $D \le 3\lfloor D/3 \rfloor + 2 \le 3|G|/(d + 1) - 1$.

Up to the constant factor, linear dependence on $|G|$ is unavoidable without non-abelian simplicity: for $G = \mathbb{Z}/n\mathbb{Z}$ ($n \ge 3$) with $S = \{\pm 1\}$ ($d = 2$), $\mathrm{diam}(\mathrm{Cay}(\mathbb{Z}/n\mathbb{Z}, \{\pm 1\})) = \lfloor n/2 \rfloor$.

## Depends on

- [Worst-case Cayley diameter of a finite group](worst-case-diameter-of-a-finite-group.md)
- [Regular Cayley graph](../../../Probability/random-walks/recurrence-and-walks-on-graphs-and-groups/return-probabilities-of-random-walks-on-cayley-g/regular-cayley-graph.md)

## Proof depends on

- [Worst-case Cayley diameter of a finite group](worst-case-diameter-of-a-finite-group.md)
- [Regular Cayley graph](../../../Probability/random-walks/recurrence-and-walks-on-graphs-and-groups/return-probabilities-of-random-walks-on-cayley-g/regular-cayley-graph.md)

## Sources

- P. Erdős, J. Pach, R. Pollack, and Z. Tuza, *Radius, diameter, and minimum degree*, J. Combin. Theory Ser. B 47(1) (1989), 73–79, Theorem 1, [DOI: 10.1016/0095-8956(89)90066-x](https://doi.org/10.1016/0095-8956(89)90066-x).
- L. Babai and Á. Seress, *On the diameter of permutation groups*, European J. Combin. 13(4) (1992), 231–243, Section 1, [DOI: 10.1016/s0195-6698(05)80029-0](https://doi.org/10.1016/s0195-6698(05)80029-0).
