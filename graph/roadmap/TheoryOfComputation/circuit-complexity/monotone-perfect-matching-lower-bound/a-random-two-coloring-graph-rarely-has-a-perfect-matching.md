# A random two-colouring graph rarely has a perfect matching

For every $m \ge 1$, the [random two-colouring graph](perfect-matching-function-and-the-matching-lattice.md) $\mathrm{E}_-$ of $K_{m,m}$ satisfies

$$\Pr[f_m(\mathrm{E}_-) = 0] \ge 1 - \frac{2}{\sqrt m}.$$

## Depends on

- [The perfect matching function, the matching lattice and the random test graphs](perfect-matching-function-and-the-matching-lattice.md)

## Sources

- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Algorithms and Combinatorics 27, Springer (2012), doi:10.1007/978-3-642-24508-4; read in the author copy of Chapter 9, <https://web.vu.lt/mif/s.jukna/boolean/Chapter9.pdf>: Section 9.11, Lemma 9.33 and its proof, pp. 277–278: $\mathrm{E}_-$ has a perfect matching iff $\sum_{u \in U} h(u) = \sum_{v \in V} h(v)$, which has probability at most $\binom{m}{\lfloor m/2 \rfloor} 2^{-m} \le 2/\sqrt m$.
