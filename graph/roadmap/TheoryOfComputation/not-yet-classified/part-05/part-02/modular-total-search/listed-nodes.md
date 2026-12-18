# Nodes listed by a circuit

Let $C$ be a circuit, a list of gates $g_1, \dots, g_m$ as in
circuit satisfiability, let $k \in \mathbb{N}$, and let $v$ be a bitstring of length $n$. Evaluating
$C$ on input $v$ gives the list of the values of its gates; let $w = (w_0, w_1, \dots)$ be the list
of the last $k n$ of these values, or of all of them when $m < k n$. The nodes listed by $C$ at $v$
are the $k$ bitstrings $b_0, \dots, b_{k-1}$, where $b_i$ is the block
$(w_{i n}, \dots, w_{i n + n - 1})$ of $n$ consecutive entries of $w$, cut short where $w$ ends.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: Definition 2.1, where the circuit of an instance outputs $k$ nodes of $\{0,1\}^n$; reading them from the last gate values is the convention here.
