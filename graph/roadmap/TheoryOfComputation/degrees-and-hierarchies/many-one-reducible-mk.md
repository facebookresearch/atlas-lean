# Many-one reduction by precomposition with a computable map

Let $A$ and $B$ be sets with primitive recursive codings. For each set $S$ these consist of an encoding $e_S:S\to\mathbb N$ and a decoder $d_S$ returning an element of $S$ or a failure symbol. Decoding $e_S(s)$ returns $s$. The numerical function that sends $n$ to $0$ on failure and to $1+e_S(s)$ when $d_S(n)$ returns $s$ is primitive recursive.

Let $f:A\to B$ be a total computable function. This means that decoding an input, applying $f$ and encoding the output gives a partial recursive function on natural numbers, undefined when decoding fails. Let $Q$ be any predicate on $B$. Then

$$
Q\circ f\le_m Q.
$$

For a predicate $P$ on $A$, the relation $P\le_m Q$ means that there exists a total computable $g:A\to B$ such that $P(a)\iff Q(g(a))$ for every $a\in A$. No decision procedure for $Q$ or injectivity of $f$ is required. The statement includes empty sets whenever a function $f$ as above exists.

## Sources

- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`ManyOneReducible.mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Reduce.lean#L47-L49) and [many-one reducibility](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Reduce.lean#L41-L42). The conventions are [encoding and decoding](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Encodable/Basic.lean#L47-L56), [coding the decoder output](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Encodable/Basic.lean#L145-L156), [primitive recursive codings](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Primrec/Basic.lean#L121-L132) and [computable functions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Partrec.lean#L229-L243).
