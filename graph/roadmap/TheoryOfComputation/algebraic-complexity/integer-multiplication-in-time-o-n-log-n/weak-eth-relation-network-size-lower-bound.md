# Weak ETH implies a size lower bound for block relation networks of the low product bits

The hypothesis is [power-saving Weak ETH](power-saving-weak-eth-for-multitape-3sat.md): no deterministic multitape machine decides satisfiability of every CNF of width at most three on $v$ variables within time $2^{Cv^{1-\nu}}(1+v+L)^d$ on each such formula of encoded bit length $L$, for any real $0<\nu<1$ and naturals $C,d$.

**Theorem.** Assume power-saving Weak ETH. For every natural $D$ there are a real $c>0$ and a natural $m_0$ such that for every natural $n$ and positive integer $b$ with $m=\lceil n/b\rceil\ge m_0$, every $D$-bounded [block relation network](low-product-block-relation-networks.md) $G$ for $(n,b)$ that carries a family of relations $R_y$ of good density at least $2^{-11n/1000}$ has

$$
|V|\ge c\,m\sqrt{\log_2 m}.
$$

The constants $c$ and $m_0$ depend only on $D$, uniformly over the widths, the networks and the relations.

## Depends on

- [Power-saving Weak ETH for multitape 3SAT deciders](power-saving-weak-eth-for-multitape-3sat.md)
- [Block relation networks for the low product bits](low-product-block-relation-networks.md)

## Proof depends on

None.

## Expansion

Break out the port definition and the deterministic power-saving decision procedure it yields, the resulting alternative under power-saving Weak ETH, the field-valued table lower bound with its density threshold $2^{-11n/1000}$ and error threshold $n/100$, and the passage from relations to field tables with a single nonzero output. State the definitions these steps use, the port inequality, realizable configurations and the contraction of vertex tables, on their own pages.

## Sources

- OpenAI, [the relation-network bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/Tables.lean#L72-L78), proved by the complete Lean proofs [`price_of_variable_weakETH`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/MiddleDecision.lean#L18-L29) (power-saving Weak ETH rules out a characteristic-zero port, [port definition and Weak ETH](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/Price.lean#L14-L53)), [`fieldTableBound_of_price`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/FieldLower.lean#L13-L16) and [`partialTableBound_of_field`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/FieldTables.lean#L50-L79), composed in [`main_of_price` and `main_of_weakETH`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/Main.lean#L25-L32). The repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1599-L1601) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.json) check `main_of_weakETH` with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
- OpenAI, [finite multitape SAT and Weak ETH](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.lean#L19-L173).
