# A seed-coverage obstruction for adaptive oracle testers

Let a finite family of deterministic Boolean query trees on $n$ input positions represent
the possible random seeds. Suppose they all accept the same reference word, and each uses
at most $q$ distinct positions on that word. For a finite target class $C$ and an integer
radius $d\ge0$, if $|C|\sum_{j=0}^{d}\binom nj<2^{\max\{n-q|R|,0\}}$, with $R$ the seed
set, some word is accepted by every seed yet differs from every member of $C$ in more than
$d$ positions. The bound needs no query budget on other inputs; repeated probes cost no
additional covered position. The tester need not use its seeds uniformly.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, §6.4, randomness observation before Theorem 6.44, p. 159; §7.1, Definition 7.1, p. 174. The book gives the randomness-versus-address-coverage observation for derandomized BLR; the Hamming-ball criterion here applies to an arbitrary finite class.
