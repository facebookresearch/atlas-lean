# Weak ETH implies a sound nondeterministic deadline lower bound for the low product bits

The hypothesis is [power-saving Weak ETH](power-saving-weak-eth-for-multitape-3sat.md): no deterministic multitape machine decides satisfiability of every CNF of width at most three on $v$ variables within time $2^{Cv^{1-\nu}}(1+v+L)^d$ on each such formula of encoded bit length $L$, for any real $0<\nu<1$ and naturals $C,d$.

The machines are the [scheduled multitape machines for the low product bits](scheduled-multitape-machines-for-low-product-bits.md): a choice at each step selects a local transition rule, the two $n$-bit inputs are loaded most significant bit first, and a schedule of choices $s_0,\dots,s_T$ gives a timely accepting run writing $z\in\{0,1\}^n$ when the run under it halts after some $t\le T$ steps, because the rule chosen by $s_t$ has no transition, in an accepting control state with the bits of $z$ on the designated output interval. The target is the low product word, the lowest $n$ bits of the product in most-significant-first order.

Assume power-saving Weak ETH. Fix one such machine with the following soundness condition: for every $n,T$, schedule, input pair and output word, if that schedule yields a timely accepting run writing that output, the output is the exact low product word. No approximation allowance is made on accepting outputs.

There are a real $c>0$ and natural $n_0$ such that for every $n\ge n_0$ and deadline $T$, if the fraction of the $2^{2n}$ input pairs having **some** timely accepting schedule whose accepting configuration writes an $n$-bit output word on the designated interval, the nondeterministic density at $(n,T)$, is at least $2^{-n/100}$, then $T\ge c n\sqrt{\log_2 n}$. The choice witness may depend on the input.

## Depends on

- [Power-saving Weak ETH for multitape 3SAT deciders](power-saving-weak-eth-for-multitape-3sat.md)
- [Scheduled multitape machines for the low product bits](scheduled-multitape-machines-for-low-product-bits.md)

## Proof depends on

- [Successful low-product tape runs compress into small block relation networks](low-product-tape-runs-compress-to-relation-networks.md), in its second case: soundness supplies a unique output for each input pair that has such a schedule, which may depend on the pair.
- [Weak ETH implies a size lower bound for block relation networks of the low product bits](weak-eth-relation-network-size-lower-bound.md)

## Proof outline

Take $D$, $A$ and the threshold $n_1$ from the compression theorem and, for that $D$, $c$ and $m_0$ from the network bound, and let $n\ge\max(4,n_1,m_0^2)$. If $T>n\sqrt{\log_2 n}$ there is nothing to prove, so let $T\le n\sqrt{\log_2 n}$, $b=\lfloor\sqrt n\rfloor+1$ and $m=\lceil n/b\rceil$. Since $n\ge4$, $\lfloor\sqrt n\rfloor\le m$, $n\le bm$ and $n\le m^4$; since $n\ge m_0^2$, $m\ge\lfloor\sqrt n\rfloor\ge m_0$. For large $n$ the loss $A(1+T/b)$ is at most $n/1000$, so the network from the compression theorem has good density at least $2^{-11n/1000}$, and the network bound, which applies because $m\ge m_0$, gives it at least $c\,m\sqrt{\log_2 m}$ vertices. With $|V|\,b\le A(b+T+n)$, $b\le 2n$ and $\sqrt{\log_2 n}\le 2\sqrt{\log_2 m}$ this gives $c\,n\sqrt{\log_2 n}\le 4AT$ for large $n$, and the theorem holds with the constant $\min(1,c/(4A))$. Soundness is used for every size and deadline; only the conclusion is eventual.

## Sources

- OpenAI, [finite multitape SAT and Weak ETH](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.lean#L19-L173), [machine definitions, soundness and endpoint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.lean#L177-L383).
- OpenAI, complete Lean proofs [`retained_lower_bound` and `main_of_tables`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/Reduction.lean#L69-L133) and [`main_of_weakETH`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/Main.lean#L25-L32), whose second conjunct is this statement; the repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1599-L1601) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.json) check `main_of_weakETH` against the challenge statement with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
