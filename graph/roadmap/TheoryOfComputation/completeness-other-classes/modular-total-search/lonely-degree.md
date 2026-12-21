# Degrees in a LONELY_q instance

Let $q, n \in \mathbb{N}$ and let $C$ be a circuit. The
degree of a vertex $v$ of $[q]^n$ is the number of hyperedges that contain $v$: the sets
$\{w_0, \dots, w_{q-1}\}$ of $q$ pairwise distinct vertices with $C(w_i) = w_{i+1}$ for $i < q - 1$
and $C(w_{q-1}) = w_0$, where the circuit $C$ is read as a partial map on $[q]^n$: $C(v) = u$ when
the last $n b$ gate values of $C$ on input the bitstring of $v$ (all of them if $C$ has fewer than
$n b$ gates) form the bitstring of $u$, and the bitstring of a vertex of
$[q]^n = \{0, \dots, q - 1\}^n$ concatenates the $b$-bit binary expansions of its coordinates, least
significant bit first, where $b = \lceil \log_2 q \rceil$ ($b = 0$ if $q = 0$).

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: Definition 2.2.
