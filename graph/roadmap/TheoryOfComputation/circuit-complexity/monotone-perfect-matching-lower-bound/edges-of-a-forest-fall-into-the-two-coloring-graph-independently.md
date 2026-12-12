# Edges of a forest fall into the two-colouring graph independently

Let $m \ge 1$ and let $E = \{(u_1, v_1), \dots, (u_p, v_p)\} \subseteq K_{m,m}$ be a forest, a set of $p$ edges containing no cycle. Then the events $(u_i, v_i) \in \mathrm{E}_-$, $i = 1, \dots, p$, for the [random two-colouring graph](perfect-matching-function-and-the-matching-lattice.md) $\mathrm{E}_-$, are independent, and each has probability $\tfrac12$. In particular $\Pr[E \subseteq \mathrm{E}_-] = 2^{-|E|}$.

## Depends on

- [The perfect matching function, the matching lattice and the random test graphs](perfect-matching-function-and-the-matching-lattice.md)

## Sources

- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Algorithms and Combinatorics 27, Springer (2012), doi:10.1007/978-3-642-24508-4; read in the author copy of Chapter 9, <https://web.vu.lt/mif/s.jukna/boolean/Chapter9.pdf>: Section 9.11.2, Lemma 9.35 and its proof, p. 279: the event that exactly the edges with index in $K$ lie in $\mathrm{E}_-$ is a system of $p$ linear equations $h(u_i) + h(v_i) = \chi_K(i) + 1$ over $\mathrm{GF}(2)$ in the $2m$ values of $h$, with linearly independent left-hand sides for a forest, so it has exactly $2^{2m - p}$ solutions.
