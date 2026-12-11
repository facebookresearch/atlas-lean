# A finite automaton counts pattern occurrences in a residue class

Let $m,n$ be positive integers, $0\le i<m$, $q$ a prime, $0\le a<q$, and $w$ a nonempty binary word of length $\ell\le m$. There is a deterministic finite automaton with $2mq$ states that accepts a binary word $x$ of length $n$ precisely when the following count is congruent to $a$ modulo $q$: the number of starting positions $j\equiv i\pmod m$ where $w$ occurs as a contiguous factor of $x$. Positions start at $1$, and an occurrence must end within $x$.

## Depends on

- [Separating two words by a finite automaton](separating-two-words-by-a-finite-automaton.md)

## Proof depends on

None.

## Sources

- Z. Chase, [“Separating words and trace reconstruction”](https://doi.org/10.1145/3406325.3451118), STOC 2021, pp. 21–31; [“A new upper bound for separating words”](https://arxiv.org/abs/2007.12097v3), §2 (positions of occurrences) and Lemma 4.1 in §4 of the author version.
