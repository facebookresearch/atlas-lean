# Coven–Hedlund characterization of Sturmian words by complexity

An infinite binary word is aperiodic and balanced exactly when it has exactly n plus one distinct factors of each length n.

**Theorem (Coven and Hedlund, 1973).** Let $x$ be an infinite word over $\{0, 1\}$ and $p_x(n)$ its number of distinct factors of length $n$. Call $x$ *ultimately periodic* if there are $N \ge 0$ and $q \ge 1$ with $x_{i+q} = x_i$ for all $i \ge N$, and *aperiodic* if it is not ultimately periodic (for one-sided infinite words this is the relevant notion: a word such as $1 0^{\omega}$ is not periodic but is ultimately periodic, and it is not aperiodic). Call $x$ *balanced* if for all factors $u, v$ of $x$ with $|u| = |v|$ the numbers of occurrences of $1$ in $u$ and in $v$ differ by at most $1$. Then $x$ is aperiodic and balanced if and only if $p_x(n) = n + 1$ for every $n \ge 0$.

## Expansion

If $p_x(n) = n + 1$ for all $n$, then $x$ is not ultimately periodic by the Morse–Hedlund theorem, and for each $n$ there is exactly one right special factor of length $n$; if $x$ were unbalanced, a minimal unbalanced pair $0w0$, $1w1$ would yield two distinct right special factors of some length, a contradiction. Conversely, a balanced aperiodic word has, for each length, at most $n + 1$ factors (balanced words of length $n$ over a binary alphabet appearing in one word are determined by their number of ones and a cyclic position, which leaves at most $n + 1$ possibilities), and at least $n + 1$ by Morse–Hedlund.

Key unstated prerequisites needed before this node is ready for formalization:

- Balanced words and their counting of ones
- Right special factors and complexity increments
- The Morse–Hedlund theorem

## Depends on

- [Sturmian words](../../../../Combinatorics/combinatorics-on-words/morphic-sturmian-words/sturmian-words/is-sturmian.md)
- [Balanced infinite words](../../../../Combinatorics/combinatorics-on-words/morphic-sturmian-words/sturmian-words/is-balanced.md)
- [Factor complexity of an infinite word](../../../../Combinatorics/combinatorics-on-words/morphic-sturmian-words/factor-complexity-of-infinite-words/word-factor-complexity.md)

## Proof depends on

- [Sturmian words](../../../../Combinatorics/combinatorics-on-words/morphic-sturmian-words/sturmian-words/is-sturmian.md)
- [Balanced infinite words](../../../../Combinatorics/combinatorics-on-words/morphic-sturmian-words/sturmian-words/is-balanced.md)
- [Factor complexity of an infinite word](../../../../Combinatorics/combinatorics-on-words/morphic-sturmian-words/factor-complexity-of-infinite-words/word-factor-complexity.md)

## Sources

- E. M. Coven and G. A. Hedlund, "Sequences with minimal block growth", *Mathematical Systems Theory* 7 (1973), 138–153, [https://doi.org/10.1007/BF01762232](https://doi.org/10.1007/BF01762232) (main theorem).
