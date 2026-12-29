# Recursively enumerable predicates

Let $X$ have a coding $e:X\to\mathbb N$ with a decoder that returns $x$ on $e(x)$ and can report failure. Assume that the numerical function sending $n$ to $0$ if decoding fails and to $e(x)+1$ if decoding returns $x$ is primitive recursive.

A predicate $P$ on $X$ is **recursively enumerable** if the following partial function from $X$ to the one-element set $\{\ast\}$ is partial recursive: it returns $\ast$ when $P(x)$ holds and is undefined otherwise. On numerical inputs the function first decodes the input and is undefined if decoding fails.

## Sources

- Mathlib, [`REPred`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/RE.lean#L157 "REPred").
- Coding convention: [`Primcodable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Primrec/Basic.lean#L131 "Primcodable"), [`Encodable.encode_none`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Encodable/Basic.lean#L151 "Encodable.encode_none") and [`Encodable.encode_some`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Encodable/Basic.lean#L155 "Encodable.encode_some").
