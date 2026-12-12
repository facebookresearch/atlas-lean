# Weak ETH implies a size lower bound for block relation networks of the low product bits

The hypothesis here is **power-saving Weak ETH**: there do not exist a real $0<\nu<1$, naturals $C,d$, and one finite deterministic multitape machine that correctly decides width-at-most-three CNFs on every $v$ variables, with a halting-time bound $2^{C v^{1-\nu}}(1+v+L)^d$ on each formula of encoded bit length $L$. Clauses and formulas are finite sets and the bit encoding uses unary variable count, sorted literal codes and sorted clauses with nested list framing. A literal at index $i$ with sign bit $b$ is encoded via $2i+b$. The decision machine has finite tape, alphabet and state sets, the input word on one tape and other tapes blank, and simultaneous local writes and unit head moves.

**Theorem.** Assume power-saving Weak ETH. For every natural $D$ there are a real $c>0$ and a natural $m_0$ such that for every natural $n$ and positive integer $b$ with $m=\lceil n/b\rceil\ge m_0$, every $D$-bounded [block relation network](low-product-block-relation-networks.md) $G$ for $(n,b)$ that carries a family of relations $R_y$ of good density at least $2^{-11n/1000}$ has

$$
|V|\ge c\,m\sqrt{\log_2 m}.
$$

The constants $c$ and $m_0$ depend only on $D$, uniformly over the widths, the networks and the relations.

## Depends on

- [Block relation networks for the low product bits](low-product-block-relation-networks.md)
- The power-saving Weak ETH hypothesis above.

## Proof depends on

- A deterministic multitape machine for width-three CNF satisfiability within the forbidden power-saving time bound, built from a characteristic-zero port (a family of strongly connected regular graphs with a quadratic distance inequality for configurations realizable over the algebraic closure of $\mathbb Q$); so under power-saving Weak ETH no such port exists.
- The size lower bound, from the absence of a characteristic-zero port, for block relation networks whose vertex tables take values in the algebraic closure of $\mathbb Q$ and contract, on a good pair, to a single nonzero output within $n/100$ errors of the low product word.
- The realization of every relation on a fixed network by field-valued vertex tables over an infinite field whose contraction is nonzero exactly at the attained outputs.

## Expansion

Break out the port definition and the deterministic power-saving decision procedure it yields, the resulting alternative under power-saving Weak ETH, the field-valued table lower bound with its density threshold $2^{-11n/1000}$ and error threshold $n/100$, and the passage from relations to field tables with a single nonzero output. State the definitions these steps use, the port inequality, realizable configurations and the contraction of vertex tables, on their own pages.

## Sources

- OpenAI, [the relation-network bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/Tables.lean#L72-L78), proved by the complete Lean proofs [`price_of_variable_weakETH`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/MiddleDecision.lean#L18-L29) (power-saving Weak ETH rules out a characteristic-zero port, [port definition and Weak ETH](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/Price.lean#L14-L53)), [`fieldTableBound_of_price`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/FieldLower.lean#L13-L16) and [`partialTableBound_of_field`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/FieldTables.lean#L50-L79), composed in [`main_of_price` and `main_of_weakETH`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/Main.lean#L25-L32). The repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1599-L1601) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.json) check `main_of_weakETH` with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
- OpenAI, [finite multitape SAT and Weak ETH](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.lean#L19-L173).
