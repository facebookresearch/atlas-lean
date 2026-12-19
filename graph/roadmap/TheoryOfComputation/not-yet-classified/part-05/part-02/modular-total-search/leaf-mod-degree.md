# Degrees in a LEAF_q instance

For $q, n \in \mathbb{N}$ and a circuit $C$, the degree of a
node $v$ of $\{0,1\}^n$ is the number of hyperedges that contain $v$: the sets $e$ of exactly $q$
nodes of $\{0,1\}^n$ such that $e$ is one of the $q$ sets that $C$ lists at each node of $e$, where
the $i$-th of these sets, for $i < q$, is $\{b_{i q}, \dots, b_{i q + q - 1}\}$ for the consecutive
blocks $b_0, \dots, b_{q^2 - 1}$ of $n$ entries, cut short where the list ends, of the last $q^2 n$
gate values of $C$ on input that node, or of all of them if $C$ has fewer than $q^2 n$ gates.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: Definition 2.3.
