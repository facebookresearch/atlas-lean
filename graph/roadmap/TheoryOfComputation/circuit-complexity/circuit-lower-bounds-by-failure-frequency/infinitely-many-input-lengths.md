# Infinitely many input lengths

Let $P$ be a property of input lengths $n \in \mathbb{N}$, including zero.
The set $\{n \in \mathbb{N} : P(n)\}$ is infinite if and only if $P$ holds
frequently as $n$ tends to infinity: for every $N \in \mathbb{N}$ there is
an $n \ge N$ with $P(n)$.

## Sources

- The Mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Order/Filter/Cofinite.lean`, lines 212–214 (`Nat.frequently_atTop_iff_infinite`), and `Mathlib/Order/Filter/AtTopBot/Basic.lean`, lines 83–84 (`Filter.frequently_atTop`).
