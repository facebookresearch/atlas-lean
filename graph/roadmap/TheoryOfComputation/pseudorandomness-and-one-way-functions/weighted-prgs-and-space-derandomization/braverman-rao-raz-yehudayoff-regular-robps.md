# Braverman–Rao–Raz–Yehudayoff: pseudorandom generators for regular branching programs

Braverman, Rao, Raz and Yehudayoff constructed pseudorandom generators fooling regular read-once branching programs of length $n$ and width $w$ with seed length $O(\log n \cdot (\log w + \log\log n + \log(1/\varepsilon)))$, nearly removing the second $\log n$ factor of Nisan's generator.

**Theorem (Braverman–Rao–Raz–Yehudayoff, 2014).** A read-once branching program $B$ of length $n$ and width $w$ (in the standard order) has layers $V_0, \ldots, V_n$ of at most $w$ vertices each, a start vertex in $V_0$, a set of accepting vertices in $V_n$, and from every vertex of $V_{i-1}$ two edges into $V_i$, labelled $0$ and $1$; on input $x \in \{0,1\}^n$ it follows the edges labelled $x_1, \ldots, x_n$ and accepts if it ends in an accepting vertex. It is regular if every vertex of $V_1, \ldots, V_n$ has in-degree $0$ or $2$. For all integers $n, w \ge 2$ and every $\varepsilon \in (0, 1/2]$ there is a function $G : \{0,1\}^s \to \{0,1\}^n$ with

$$
s = O\bigl(\log n \cdot (\log w + \log\log n + \log(1/\varepsilon))\bigr),
$$

computable in space $O(s)$, such that for every regular read-once branching program $B$ of length $n$ and width $w$,

$$
\bigl| \Pr_{y \sim U_s}[B(G(y)) = 1] - \Pr_{x \sim U_n}[B(x) = 1] \bigr| \le \varepsilon .
$$

## Expansion

Model conversion: pad the length to a power of two with identity layers (both edges of each vertex go to its copy in the next layer), and pad every layer to exactly $w$ vertices, using the out-edges of added unreachable vertices to fill the in-degree-zero vertices, so that every vertex has in-degree exactly $2$; acceptance probabilities are unchanged. A program with several accepting vertices is the union of programs with one accepting vertex each, so fooling each of them within $\varepsilon/w$ suffices (alternatively, the analysis applies to real terminal values in $[0, 1]$).

For a program and a vertex $v$, let $q(v)$ be the probability of acceptance from $v$ on uniformly random remaining input. The weight of the program is $\sum_{(u, v)}|q(v) - q(u)|$ over all edges $(u, v)$; since $q(u) = \frac{1}{2}(q(v_0) + q(v_1))$ for the two successors of $u$, this equals the sum over vertices $u$ of $|q(v_0) - q(v_1)|$. Lemma 5 of the source shows that a regular program has weight at most $2\sum_{a < b}|q(a) - q(b)|$, the sum over pairs of vertices of the terminal layer, hence at most $2(w - 1)$ for a single accepting vertex; regularity is what prevents the weight from accumulating along the layers.

The generator is the Impagliazzo–Nisan–Wigderson recursion with one-bit blocks and $\log_2 n$ levels, in which each level reuses the seed of the first half, conditioned on reaching a middle vertex, by applying a seeded extractor (the Goldreich–Wigderson expander-based extractor) with $O(\log(1/\beta))$ fresh seed bits. Theorem 6 of the source proves, by induction on both halves, that after $i$ levels the error on a program $P$ is at most $i(w + 1)\beta\cdot\mathrm{weight}(P)$: for middle vertices reached with probability at least $\beta$ the extractor gives a close-to-uniform seed for the second half, and the contribution of rarer middle vertices is bounded separately. Theorem 7 chooses $\beta = \Theta(\varepsilon/(w^2\log n))$ (with an extra factor $1/w$ for the union over accepting vertices), which gives total error at most $\varepsilon$ and seed length $O(\log n\cdot\log(1/\beta)) = O(\log n\cdot(\log w + \log\log n + \log(1/\varepsilon)))$. A requested output bit is computed in space $O(s)$ by following one path of the recursion, keeping only the current $O(s)$-bit seed and reusing space at each level.

Key unstated prerequisites needed before this node is ready for formalization:

- Read-once branching programs in the standard order, regularity, and acceptance probabilities from vertices.
- The Impagliazzo–Nisan–Wigderson recursion and the Goldreich–Wigderson extractor guaranteeing near-uniform seeds conditioned on events of probability at least $\beta$.
- The weight of a branching program, its bound $2(w - 1)$ for regular programs with one accepting vertex (Lemma 5), and the error bound $i(w + 1)\beta\cdot\mathrm{weight}$ (Theorem 6).
- Padding to regular programs of exact width and power-of-two length, and the union over accepting vertices.

## Depends on

- [Regular and permutation ROBPs with one accept vertex, and hitting set generators](regular-permutation-robps-and-hitting-set-generators.md)

## Proof depends on

- [Impagliazzo–Nisan–Wigderson expander-based space-bounded PRG](../expander-derandomization-and-trevisan-extractors/inw-space-bounded-generator.md)
- [Regular and permutation ROBPs with one accept vertex, and hitting set generators](regular-permutation-robps-and-hitting-set-generators.md)

## Sources

- M. Braverman, A. Rao, R. Raz and A. Yehudayoff, "Pseudorandom generators for regular branching programs", SIAM Journal on Computing 43(3) (2014), 973–986, [doi:10.1137/120875673](https://doi.org/10.1137/120875673) (main theorem: seed length $O((\log w + \log\log n + \log(1/\varepsilon))\log n)$ for regular programs of width $w$ and length $n$; Sections 3–4, Lemma 5 and Theorems 6–7 for the weight-based analysis; conference version in FOCS 2010, [doi:10.1109/focs.2010.11](https://doi.org/10.1109/focs.2010.11)).
