# Translation unique games give arbitrary fixed gaps for directed feedback vertex set

Use the unique-game instances, their serialization and the binary gap reductions of [Binary 3SAT gap reduction to simple translation unique games, as a statement](pcp-constructions/translation-unique-games-binary-sat-gap.md): for reals $\varepsilon, \delta$, a reduction $S$ maps binary words to simple bipartite translation unique games over an alphabet $[q]$, $q \ge 2$, computed by a finite-alphabet TM2 machine in polynomial time, with completeness $1 - \varepsilon$ on $L_{\mathrm{SAT}}$ and soundness $\delta$ off it. A *gap instance* $(G, k)$ is a finite loopless digraph $G$ on vertices $0, \dots, n-1$, given by a list of distinct arcs (opposite arcs allowed), with a positive integer threshold $k$. Its *serialization* lists $k$, $n$, all vertices, the arc count and the ordered endpoint pairs, each natural $j$ written as $1^j0$. $d(G)$ is the least size of a vertex set meeting every directed cycle, where a directed cycle is a cyclic list of distinct vertices with all successive arcs, including the closing arc.

**Theorem.** For every natural number $D$ there is a rational $\theta$ with $0 < \theta < 1/2$ such that for every binary gap reduction $S$ with $\varepsilon = \delta = \theta$ over the alphabet $[q]$, there are a map $g$ from unique-game instances over $[q]$ to gap instances, and a finite-alphabet TM2 machine computing $g$ in polynomial time from the serialization of a game to the serialization of its gap instance, such that for every binary word $x$, with $(G, k) = g(S(x))$:

1. if $x \in L_{\mathrm{SAT}}$, then $d(G) \le k$;
2. if $x \notin L_{\mathrm{SAT}}$, then $A k < d(G)$ for every real $A$ with $4A \le D$.

## Expansion

This packages the formal development's construction of a digraph from a translation unique game. A good expansion states its parts as pages:
- the parameter choice (`Parameters D`, with $\theta$, and `exists_parameters`);
- the rank parameters and spreading law (`exists_rankParameters`);
- the rational seed weights with a common denominator (`PacketSeeds.denominator`);
- the completeness and soundness of the rank-graph family for a game read from its serialization (`completeness`, `soundness`, `encoded_model`);
- the printer machine (`gameComputation`, `gameComputation_finite`).

The theorem as stated is their combination with the quantifiers in the order of the source's `main`.

## Depends on

- [Binary 3SAT gap reduction to simple translation unique games, as a statement](pcp-constructions/translation-unique-games-binary-sat-gap.md)
- [Finite-alphabet TM2 with binary input and output](../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md)

## Sources

- Formal development in the openai/math repository at commit 3344da59:
  - `Parameters` and `exists_parameters`, with `theta_pos` and `theta_half`, [RankGraph/LastBias.lean, lines 856–921](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/DirectedFeedback/RankGraph/LastBias.lean#L856-L921);
  - `exists_rankParameters`, [lines 951–989](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/DirectedFeedback/RankGraph/LastBias.lean#L951-L989);
  - `PacketSeeds.denominator`, [RankGraph/PacketLocality.lean, lines 260–262](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/DirectedFeedback/RankGraph/PacketLocality.lean#L260-L262);
  - `RawFamily.encoded_yes` and `RawFamily.encoded_no`, [lines 701–721](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/DirectedFeedback/RankGraph/PacketLocality.lean#L701-L721);
  - `RawFamily.gameComputation` and `gameComputation_finite`, [Main.lean, lines 1093–1104](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/DirectedFeedback/Main.lean#L1093-L1104);
  - their combination in `main`, [lines 1132–1144](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/DirectedFeedback/Main.lean#L1132-L1144).

  This library's maintainers checked the formal development containing them independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.
