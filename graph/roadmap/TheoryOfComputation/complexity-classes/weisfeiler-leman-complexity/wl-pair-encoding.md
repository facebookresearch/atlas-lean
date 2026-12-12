# Binary codes of graph pairs and dimensions

Bits are Booleans, written $0$ for false and $1$ for true, and a code is a finite bit word. For a
natural number $n$, let $b_0 b_1 \cdots b_{\ell-1}$ be its binary digits, least significant first:
the empty word for $n = 0$, and otherwise the bits with $n = \sum_{i<\ell} b_i 2^i$ and
$b_{\ell-1} = 1$. The code of $n$ is

$$
\langle n\rangle = \underbrace{1 \cdots 1}_{\ell}\; 0\; b_0 b_1 \cdots b_{\ell-1},
$$

that is, $\ell$ ones, then a zero, then the digits. For example, $\langle 0\rangle = 0$ and
$\langle 6\rangle = 1110011$.

For a [finite simple graph](graph.md) $G$ on the vertices $0, 1, \ldots, n-1$, the code of $G$ is
the code $\langle n\rangle$ of its order followed by its [adjacency word](matrix-word.md), the rows of
its adjacency matrix concatenated in order. Writing $a_{ij}$ for $1$ when $i$ and $j$ are adjacent and
$0$ otherwise,

$$
\langle G\rangle = \langle n\rangle\; a_{0,0}\, a_{0,1} \cdots a_{0,n-1}\; a_{1,0} \cdots a_{n-1,n-1},
$$

the diagonal and both symmetric entries included; a graph with no vertices has code $\langle 0\rangle$. For graphs $G$
and $H$ and a natural number $k$, the code of the triple is the concatenation

$$
\langle G, H, k\rangle = \langle G\rangle\, \langle H\rangle\, \langle k\rangle .
$$

## Depends on

- [Finite simple graphs on `Fin n`](graph.md)
- [Adjacency word](matrix-word.md)

## Sources

- [The codes of numbers, graphs and inputs, `integerCode`, `graphCode` and `pairCode`, with the binary digits of `Nat.bits`, least significant first](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VariableWL.lean#L101-L111).
