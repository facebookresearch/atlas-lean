# Valid LONELY_q instances

An instance $(d, C, S)$ of LONELY$_q$, with dimension $n = |d|$,
is valid when $n \ge 1$, every entry of $S$ is the bitstring of a vertex of $[q]^n$ (the
concatenation of the $\lceil \log_2 q \rceil$-bit binary expansions of its coordinates, least
significant bit first), and the set $V^*$ of the entries of $S$ has $1 \le |V^*| \le q - 1$
elements.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: Definition 2.2, which asks only $|V^*| \le q - 1$. The conditions $n \ge 1$ and $|V^*| \ge 1$ are added here; in the proof of the source's Theorem 5, in its Appendix A, the reduction (3a) builds instances with $1 \le |V^*| \le q - 1$, and the reduction (3b) assumes $n \ge q - 1$.
