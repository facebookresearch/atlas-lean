# Locally decodable codes and smooth decoders

Let $\Gamma$ be a nonempty finite alphabet, let $k$ and $q$ be natural numbers, $n > 0$, $0 \le \delta \le 1$, $c \ge 0$ and $\varepsilon \le \frac12$, and let $C : \{0,1\}^k \to \Gamma^n$ be a code. A *$(q, \delta, \varepsilon)$-local decoder* is a randomized oracle algorithm $D$ that, on input $i \in [k]$ and oracle access to a word $w \in \Gamma^n$, makes at most $q$ queries on every oracle word and satisfies $\Pr[D^w(i) = x_i] \ge \frac12 + \varepsilon$ for every message $x$, every $i$ and every $w$ within Hamming distance $\delta n$ of $C(x)$. $C$ is a *$(q, \delta, \varepsilon)$-LDC* if such a decoder exists. A decoder is *$(q, c, \varepsilon)$-smooth* if it makes at most $q$ queries on every oracle word, if for every input $i$, every oracle word $w \in \Gamma^n$ and every position $j \in [n]$ the expected number of reads of $j$ (repeated reads counted) is at most $c/n$, and if on the codeword $C(x)$ itself it outputs $x_i$ with probability at least $\frac12 + \varepsilon$ for every $x$ and $i$. For every $0 \le \delta \le 1$, the Hadamard code, with length $n = 2^k$, its positions in a fixed order and its two symbols matched with those of a two-letter $\Gamma$ by any bijection, is a $(2, \delta, \frac12 - 2\delta)$-LDC.

## Sources

- J. Katz and L. Trevisan, "On the Efficiency of Local Decoding Procedures for Error-Correcting Codes", STOC 2000.
- S. Yekhanin, "Locally Decodable Codes", Foundations and Trends in Theoretical Computer Science 6(3), 2012.
