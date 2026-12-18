# Nisan–Zuckerman: randomness is linear in space

Nisan and Zuckerman showed that a space-bounded randomized algorithm using polynomially many random bits needs only linearly many truly random bits, via an extractor-based generator.

**Theorem (Nisan–Zuckerman, 1996).** Consider randomized Turing machines with a read-only input, a work tape of $s(n) \ge \log n$ cells, and one-way, read-once access to a random tape, which halt on every input and random string. For every constant $c$ and every constant $\varepsilon > 0$ there is a constant $c'$ such that every such machine using space $s(n)$ and reading at most $s(n)^{c}$ random bits can be simulated by such a machine using space $O(s(n))$ and reading at most $c' s(n)$ random bits, in the sense that on every input the acceptance probabilities of the two machines differ by at most $\varepsilon$.

## Expansion

Read-once branching programs of width $2^s$ cannot remember much about random blocks they have already read. Split the random input into blocks of length $\Theta(s^{c})$ and generate each block by applying an extractor to a single fixed long seed $X$ of length $O(s)$ and a fresh short seed. Because the program's state carries at most $s$ bits of information about $X$, the source $X$ conditioned on the state retains high min-entropy, so each extracted block looks uniform to the program; a hybrid argument bounds the total error.

Key unstated prerequisites needed before this node is ready for formalization:

- Seeded extractors for sources of linear min-entropy with short seeds.
- Conditional min-entropy of a random variable given the bounded-width state of a branching program.

## Depends on

- [Leftover hash lemma as a strong extractor](../derandomization/leftover-hash-lemma-as-a-strong-extractor.md)

## Proof depends on

- [Leftover hash lemma as a strong extractor](../derandomization/leftover-hash-lemma-as-a-strong-extractor.md)

## Sources

- N. Nisan and D. Zuckerman, "Randomness is linear in space", Journal of Computer and System Sciences 52(1) (1996), 43–52, [doi:10.1006/jcss.1996.0004](https://doi.org/10.1006/jcss.1996.0004) (main theorem, stated in the abstract and Section 1).
