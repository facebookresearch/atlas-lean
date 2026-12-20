# The bitstring of a LONELY_q vertex

Let $q \in \mathbb{N}$, and let
$b = \lceil \log_2 q \rceil$ if $q \ge 1$ and $b = 0$ if $q = 0$. The bitstring of a vertex
$v = (v_0, \dots, v_{n-1})$ of $[q]^n = \{0, \dots, q - 1\}^n$ has length $n b$ and concatenates,
for $i = 0, \dots, n - 1$, the $b$-bit binary expansion of $v_i$, least significant bit first: its
entry $i b + t$, for $t < b$, is the coefficient of $2^t$ in the binary expansion of $v_i$.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §2, p. 10, which writes each coordinate of a vertex of $[q]^n$ with $\lceil \log_2 q \rceil$ bits; the order of the bits is the convention here.
