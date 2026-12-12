# Weak ETH implies a sound nondeterministic deadline lower bound for the low product bits

The hypothesis here is **power-saving Weak ETH**: there do not exist a real $0<\nu<1$, naturals $C,d$, and one finite deterministic multitape machine that correctly decides width-at-most-three CNFs on every $v$ variables, with a halting-time bound $2^{C v^{1-\nu}}(1+v+L)^d$ on each formula of encoded bit length $L$. Clauses and formulas are finite sets and the bit encoding uses unary variable count, sorted literal codes and sorted clauses with nested list framing. A literal at index $i$ with sign bit $b$ is encoded via $2i+b$. The decision machine has finite tape, alphabet and state sets, the input word on one tape and other tapes blank, and simultaneous local writes and unit head moves.

For each fixed finite multitape machine whose choice set is finite and nonempty, suppose the choice at a step selects a deterministic local write/move or halt rule based only on scanned symbols and control. Use distinct bit, separator and blank symbols. Its two $n$-bit inputs are most-significant first, either separated on one tape with the standard blank initialization or inserted into two disjoint intervals of an input-independent length-dependent background configuration. The designated output interval on one tape can depend on length. A timely accepting run consumes up to $T$ transitions and uses a choice at the halting test; a schedule specifies $T+1$ choices. Its output is read on the designated interval, not necessarily blank outside it: the run writes the $n$-bit output word $z$ when the $n$ cells of that interval hold the bit symbols of $z$ in order. The target is the lowest $n$ bits of the product in most-significant-first order.

Assume power-saving Weak ETH. Fix one such machine with the following soundness condition: for every $n,T$, schedule, input pair and output word, if that schedule yields a timely accepting run writing that output, the output is the exact low product word. No approximation allowance is made on accepting outputs.

There are a real $c>0$ and natural $n_0$ such that for every $n\ge n_0$ and deadline $T$, if the fraction of the $2^{2n}$ input pairs having **some** timely accepting schedule whose accepting configuration writes an $n$-bit output word on the designated interval is at least $2^{-n/100}$, then $T\ge c n\sqrt{\log_2 n}$. The choice witness may depend on the input. The constants need not equal those in the randomized clause.

## Depends on

None.

## Proof depends on

- [Successful low-product tape runs compress into small block relation networks](low-product-tape-runs-compress-to-relation-networks.md), in its second case: soundness supplies a unique output for each input pair that has such a schedule, which may depend on the pair.
- [Weak ETH implies a size lower bound for block relation networks of the low product bits](weak-eth-relation-network-size-lower-bound.md)

## Proof outline

Take $D$ and $A$ from the compression theorem and, for that $D$, $c$ and $m_0$ from the network bound. If $T>n\sqrt{\log_2 n}$ there is nothing to prove, so let $T\le n\sqrt{\log_2 n}$, $b=\lfloor\sqrt n\rfloor+1$ and $m=\lceil n/b\rceil$, so that $\lfloor\sqrt n\rfloor\le m$, $n\le bm$ and $n\le m^4$. For large $n$ the loss $A(1+T/b)$ is at most $n/1000$, so the network from the compression theorem has good density at least $2^{-11n/1000}$ and at least $c\,m\sqrt{\log_2 m}$ vertices. With $|V|\,b\le A(b+T+n)$, $b\le 2n$ and $\sqrt{\log_2 n}\le 2\sqrt{\log_2 m}$ this gives $c\,n\sqrt{\log_2 n}\le 4AT$ for large $n$, and the theorem holds with the constant $\min(1,c/(4A))$. Soundness is used for every size and deadline; only the conclusion is eventual.

## Sources

- OpenAI, [finite multitape SAT and Weak ETH](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.lean#L19-L173), [machine definitions, soundness and endpoint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.lean#L177-L383).
- OpenAI, complete Lean proofs [`retained_lower_bound` and `main_of_tables`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/Reduction.lean#L69-L133) and [`main_of_weakETH`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/Main.lean#L25-L32), whose second conjunct is this statement; the repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1599-L1601) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.json) check `main_of_weakETH` against the challenge statement with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
