# Sets listed by a circuit

Let $C$ be a circuit, let $q \in \mathbb{N}$, and let $v$ be a
bitstring of length $n$. Let $b_0, \dots, b_{q^2 - 1}$ be the $q^2$ nodes listed by $C$ at $v$: the
consecutive blocks of $n$ entries, cut short where the list ends, of the last $q^2 n$ gate values of
$C$ on input $v$, or of all of them if $C$ has fewer than $q^2 n$ gates. For $i < q$, the $i$-th set
listed by $C$ at $v$ is the set $\{b_{i q}, \dots, b_{i q + q - 1}\}$ of the entries of the $i$-th
group of $q$ consecutive listed nodes.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: Definition 2.3, where the circuit of an instance outputs $q$ sets of $q$ nodes; reading them from the last gate values is the convention here.
