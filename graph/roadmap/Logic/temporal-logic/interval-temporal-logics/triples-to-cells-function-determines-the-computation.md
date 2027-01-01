# The triples-to-cells function determines the computation

Let $\mathcal A$ be a [Turing machine with a left-end marker](turing-machines-with-a-left-end-marker.md), with blank $\sqcup$, computation $(C_n \mid n < H)$ with empty input and [triples-to-cells function](triples-to-cells-function.md) $\tau_{\mathcal A}$, and write $C_n(m)$ for cell $m$ of $C_n$. Then $C_n(m) = \sqcup$ for all $n < H$ and $m > n$. Moreover, for every $n$ with $0 < n < H$ and every $m \le n$,

$$
C_n(m) =
\begin{cases}
\tau_{\mathcal A}\bigl(\sqcup, C_{n-1}(0), C_{n-1}(1)\bigr) & \text{if } m = 0,\\
\tau_{\mathcal A}\bigl(C_{n-1}(m-1), C_{n-1}(m), C_{n-1}(m+1)\bigr) & \text{if } 0 < m < n,\\
\tau_{\mathcal A}\bigl(C_{n-1}(n-1), \sqcup, C_n(0)\bigr) & \text{if } m = n.
\end{cases}
$$

So for $0 < n < H$ the configuration $C_n$ is determined by $C_{n-1}$ through $\tau_{\mathcal A}$, cell $0$ first. The outer arguments $\sqcup$ and $C_n(0)$ in the first and last cases are the cells next to $C_{n-1}(0)$ and $C_{n-1}(n)$ when the cut configurations $(C_k(0), \dots, C_k(k + 1))$, $k = 0, 1, 2, \dots$, are listed one after another after an initial $\sqcup$, as in the source's placement of the computation on a grid.

## Depends on

- [Turing machines with a left-end marker and their computation from the empty tape](turing-machines-with-a-left-end-marker.md)
- [The triples-to-cells function of a Turing machine](triples-to-cells-function.md)

## Proof depends on

None.

## Expansion

A good expansion adds a page for the fact about the computation that the proof uses: that the active cell of $C_n$ is at most $n$.

## Sources

- D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and M. Zakharyaschev, *Horn fragments of the Halpern–Shoham interval temporal logic*, ACM Transactions on Computational Logic 18(3), Article 22, 2017, doi:10.1145/3105909; read as arXiv:1604.03515v5, <https://arxiv.org/abs/1604.03515v5>, whose page numbers are used. The source supplies the base construction: the computation with configurations cut to length $n + 2$ and Fig. 9 (§4.4, p. 21), and its statement after (26) that $\tau_{\mathcal A}$ determines the computation (p. 22), for the function it defines on the triples of its displayed set; the statement for the function extended to all triples, and its proof, are derived here.
