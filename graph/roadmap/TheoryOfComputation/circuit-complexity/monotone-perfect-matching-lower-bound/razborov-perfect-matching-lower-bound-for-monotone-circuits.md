# Razborov's lower bound for monotone circuits computing perfect matching

There is a constant $c > 0$ such that for all sufficiently large $m$, every monotone circuit computing the [perfect matching function](perfect-matching-function-and-the-matching-lattice.md) $f_m$ of $K_{m,m}$ has at least $m^{c \log m}$ gates; that is, every such circuit has $m^{\Omega(\log m)}$ gates. Here a *monotone circuit* is a circuit whose gates are fan-in-two AND and OR gates and whose inputs are the variables and the constants $0$ and $1$; its size is the number of its AND and OR gates.

## Remarks

The source's claims beyond the statement above. Jukna writes: "Hopcroft and Karp (1973) showed that this sequence of functions $(f_m \mid m = 1, 2, \dots)$ can be computed by a deterministic Turing machine in time $\mathcal O(m^{5/2})$. Hence, $f_m$ can be computed by a non-monotone circuit using only $\mathcal O(m^5)$ gates." and "Fu (1998) showed that, after an appropriate modification, Razborov's proof works also for monotone real circuits." (Section 9.11, p. 277), and asks: "Can the lower bound $m^{\Omega(\log m)}$ for perfect matching be improved to $2^{\Omega(m^\epsilon)}$ for a constant $\epsilon > 0$?" (Research Problem 9.39, p. 281). Of the general lower-bounds criterion of Section 9.3 he writes: "Still, there are functions—like the perfect matching function—for which the criterion seems to fail." (Section 9.3, p. 257).

## Depends on

- [The perfect matching function, the matching lattice and the random test graphs](perfect-matching-function-and-the-matching-lattice.md)

## Proof depends on

- [Razborov's method of approximations: monotone circuits need at least the distance from a legitimate lattice](method-of-approximations-lower-bound.md)
- [Closed families form a legitimate lattice](r-closed-families-form-a-legitimate-lattice.md)
- [A random two-colouring graph rarely has a perfect matching](a-random-two-coloring-graph-rarely-has-a-perfect-matching.md)
- [Error probability of the matching lattice on random perfect matchings](error-probability-on-random-perfect-matchings.md)
- [Edges of a forest fall into the two-colouring graph independently](edges-of-a-forest-fall-into-the-two-coloring-graph-independently.md)
- [Error probability of the matching lattice on random two-colouring graphs](error-probability-on-random-two-coloring-graphs.md)

## Sources

- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Algorithms and Combinatorics 27, Springer (2012), doi:10.1007/978-3-642-24508-4; read in the author copy of Chapter 9, <https://web.vu.lt/mif/s.jukna/boolean/Chapter9.pdf>: Section 9.11, Theorem 9.38 and its proof, pp. 280–281, with $s = \lfloor (\log m)/8 \rfloor$ and $r = \lfloor m^{1/4} (\log m)^8 \rfloor$: by Theorem 9.30 it suffices to show $\rho(f_m, \mathfrak M_m) = m^{\Omega(\log m)}$, the case $\mathcal M = \emptyset$ uses Lemma 9.34 and the case $\mathcal M \ne \emptyset$ Lemmas 9.33, 9.35 and 9.37.
- A. A. Razborov, "Lower bounds on monotone complexity of the logical permanent", *Mathematical Notes of the Academy of Sciences of the USSR* 37(6) (1985), 485–493, doi:10.1007/BF01157687; Russian original *Matematicheskie Zametki* 37(6) (1985), 887–900. The original proof, cited by Jukna; not read.
