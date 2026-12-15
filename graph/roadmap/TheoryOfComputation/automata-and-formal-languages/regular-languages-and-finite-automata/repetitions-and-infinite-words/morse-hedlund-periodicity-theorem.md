# Morse–Hedlund theorem

An infinite word is eventually periodic exactly when, for some length n, it has at most n distinct factors of length n; otherwise its factor complexity grows by at least one at each length.

**Theorem (Morse and Hedlund, 1938).** Let $x = x_0 x_1 x_2 \cdots$ be an infinite word over a finite alphabet and let $p_x(n)$ be the number of distinct factors of $x$ of length $n$. The following are equivalent: (i) $x$ is ultimately periodic (there are $N$ and $q \ge 1$ with $x_{i+q} = x_i$ for all $i \ge N$); (ii) $p_x$ is bounded; (iii) $p_x(n) \le n$ for some $n \ge 1$. Moreover, if $x$ is not ultimately periodic, then $p_x(n + 1) \ge p_x(n) + 1$ for every $n \ge 0$, so $p_x(n) \ge n + 1$ for all $n$.

## Expansion

Since every factor of length $n$ extends to the right, $p_x(n+1) \ge p_x(n)$. If $p_x(n+1) = p_x(n)$ for some $n$, then every factor of length $n$ has a unique right extension, so the factor of length $n$ at position $i$ determines all later letters; by the pigeonhole principle some length-$n$ factor recurs, making $x$ ultimately periodic. Hence for aperiodic $x$ the complexity strictly increases, giving $p_x(n) \ge n + 1$ from $p_x(0) = 1$, while ultimately periodic words have bounded complexity.

Key unstated prerequisites needed before this node is ready for formalization:

- Factor complexity of infinite words
- Right special factors and the unique-extension argument
- Pigeonhole principle for recurring factors

## Depends on

- [Factor complexity of an infinite word](../../../../Combinatorics/combinatorics-on-words/morphic-sturmian-words/factor-complexity-of-infinite-words/word-factor-complexity.md)

## Proof depends on

- [Factor complexity of an infinite word](../../../../Combinatorics/combinatorics-on-words/morphic-sturmian-words/factor-complexity-of-infinite-words/word-factor-complexity.md)

## Sources

- M. Morse and G. A. Hedlund, "Symbolic dynamics", *American Journal of Mathematics* 60 (1938), 815–866, [https://doi.org/10.2307/2371264](https://doi.org/10.2307/2371264) (Theorem 7.4).
