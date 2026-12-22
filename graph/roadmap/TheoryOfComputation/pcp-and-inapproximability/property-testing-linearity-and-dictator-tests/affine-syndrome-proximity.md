# A three-probe proximity proof for affine parity checks

An $n$-bit word with $n>0$ is encoded by the positions carrying a negative sign. A finite
list of $h$ checks prescribes the parity on specified coordinate sets, with either right-hand
side. A proof is a table of $2^n$ signs. Choose equally among BLR linearity, checking a
uniform random subset of equations together, or checking a uniform word position. The last
two tests recover one parity answer from a pair of translated proof probes; the position
test also reads that input bit. A satisfying word has a perfectly accepted proof. For
$0\le\varepsilon\le1$, rejection at most $\varepsilon/24$ implies the word differs from
some satisfying word on at most an $\varepsilon$ fraction of its coordinates.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 7.16, p. 197, asks for a three-query, length-$2^n$ proximity system for affine subspaces with positive constant rejection rate. The explicit parity-check verifier and its $1/24$ guarantee are proved here; no general circuit reduction is asserted.
