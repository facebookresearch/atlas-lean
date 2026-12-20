# Valid tilings by an NW-deterministic tile set are space–time diagrams of a cellular automaton

Read along its south-west to north-east diagonals, every valid tiling by an NW-deterministic tile set is an orbit of a
one-dimensional cellular automaton whose states are the tiles.

Let $T$ be a tile set, a finite set of [Wang tiles](wang-tiles-and-valid-tilings.md), each tile $u$ carrying colors
$u_N$, $u_E$, $u_S$ and $u_W$ on its north, east, south and west edge, and let $T$ be *NW-deterministic*: any two
tiles $u, v \in T$ with $u_N = v_N$ and $u_W = v_W$ are equal. Fix a state $q \notin T$ and let $G$ be the global
transition function of the one-dimensional
[cellular automaton](../../equivalence-of-models/cellular-automata/cellular-automata-on-z-d.md) with state set
$S = T \cup \{q\}$, neighborhood vector $(0, 1)$ and local rule $f : S^2 \to S$ defined as follows: for $a, b \in T$
such that some tile of $T$ has west color $a_E$ and north color $b_S$, $f(a, b)$ is that tile, and $f(a, b) = q$ in
every other case, that is when $a \notin T$, when $b \notin T$, or when no tile of $T$ has west color $a_E$ and north
color $b_S$. Because $T$ is NW-deterministic, at most one tile has both these colors, so $f$ is well defined. The
global transition function sends a configuration $c : \mathbb{Z} \to S$ to the configuration
$x \mapsto f(c(x), c(x + 1))$.

**Theorem (Kari).** Let $t : \mathbb{Z}^2 \to T$ be a valid tiling by $T$, so that every tile matches the colors of
its four neighbors on their common edges. For $k \in \mathbb{Z}$ let $c_k : \mathbb{Z} \to S$ be the configuration
read along the diagonal $\{(x + k, x) : x \in \mathbb{Z}\}$,

$$
c_k(x) = t(x + k, x).
$$

Then $G(c_k) = c_{k+1}$ for every $k \in \mathbb{Z}$; in particular the local rule never produces $q$ along the
orbit. The diagonals of the tiling, each one step to the east of the one before it, are thus a two-way infinite
orbit of $G$ in which the state $q$ never occurs. The statement reads valid tilings as orbits, and says nothing about which orbits of $G$ arise this way.

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)
- [Cellular automata on $\mathbb{Z}^d$](../../equivalence-of-models/cellular-automata/cellular-automata-on-z-d.md)

## Proof depends on

None.

## Sources

- J. Kari, "Theory of cellular automata: a survey", *Theoretical Computer Science* 334(1–3):3–33, 2005, doi:[10.1016/j.tcs.2004.11.021](https://doi.org/10.1016/j.tcs.2004.11.021): Section 2.8, the definition of NW-deterministic tile sets and the remark after it that a valid tiling can be viewed as a space–time diagram of a cellular automaton with state set $T$ whose configurations are read along the infinite south-west to north-east diagonals; and Section 7, the one-dimensional automaton with state set $T \cup \{q\}$, neighborhood $(0, 1)$ and the local rule above, the observation that at most one tile matches a given pair, and the sentence that a valid tiling by $T$ is then a valid space–time diagram whose configurations are the diagonals.
- J. Kari, *Cellular automata* lecture notes, University of Turku, Spring 2026, Section 2.7, the paragraph after Figure 23 on each diagonal determining the next diagonal below it, with Example 18 and Figure 24, and Section 3.4, the construction in the proof of Proposition 43; read 2026-12-12 at <https://users.utu.fi/jkari/wp-content/uploads/sites/1251/2026/02/fullnotes.pdf>.
